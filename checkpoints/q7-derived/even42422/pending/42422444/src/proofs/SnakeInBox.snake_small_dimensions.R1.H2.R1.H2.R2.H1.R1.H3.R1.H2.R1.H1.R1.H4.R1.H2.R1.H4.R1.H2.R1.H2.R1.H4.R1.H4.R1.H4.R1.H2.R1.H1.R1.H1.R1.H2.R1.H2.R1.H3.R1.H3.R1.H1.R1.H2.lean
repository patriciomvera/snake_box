import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s35487 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3539279) (lf 8781388846397831544844) (lf 548869)) (node (lf 101716973740197) (lf 6198817661073102192664) (lf 127550597431334) (lf 101716973740197)) (node (lf 14564368595) (lf 8043744278822639026216) (lf 14564368595) (lf 14564368595)) (node (lf 2007157) (lf 127554154201110) (lf 2007157) (lf 2007157))) (node (node (lf 14228357272) (lf 3506553) (lf 111055640772622) (lf 14228357272)) (node (lf 3959840795) (lf 9371864807339775852568) (lf 9076870068527682142312) (lf 3959840795)) (node (lf 121510733439131) (lf 8855337970971087274030) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360920) (lf 127552006717478) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 999903581619609754) (lf 918828887084392492) (lf 135247849373718) (lf 999903581619609754)) (node (lf 499745) (lf 9298140883638609985564) (lf 499745) (lf 499745)) (node (lf 1056861) (lf 8855364999165921312826) (lf 1056861) (lf 1056861)) (node (lf 1056895) (lf 1157562559160598638) (lf 1056895) (lf 1056895))) (node (node (lf 97318390243469) (lf 6862873421732043227152) (lf 1098962979259252762) (lf 97318390243469)) (node (lf 128657491869899) (lf 9150512888952648220702) (lf 128657491869899) (lf 128657491869899)) (node (lf 68727060930637) (lf 84671052595208) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195173) (lf 130849265991688) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152083657170948) (lf 3375457) (lf 9076599801972504543244) (lf 9740205152083657170948)) (node (lf 34638307680279) (lf 6346436649659320827928) (lf 9224281861844227407922) (lf 34638307680279)) (node (lf 65426781003799) (lf 9150395803058917769260) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641074869) (lf 84671052693530) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118759605141657) (lf 3441023) (lf 945866977925742606) (lf 118759605141657)) (node (lf 1126004372998078618) (lf 6862900449926877265948) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224362949183415074970) (lf 9298140893534214635566) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204578791643) (lf 1044932980890206258) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 29140078338053) (lf 1144009971319988270) (lf 1071972167417741334) (lf 29140078338053)) (node (lf 2105521) (lf 9371702681051725103134) (lf 2105521) (lf 2105521)) (node (lf 2105553) (lf 8855401035659521736776) (lf 2105553) (lf 2105553)) (node (lf 3293443) (lf 1071933684510195720) (lf 3293443) (lf 3293443))) (node (node (lf 7449468943) (lf 9371648630159615164432) (lf 7453286336677250744356) (lf 7449468943)) (node (lf 61028197556239) (lf 7379472340983537303592) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584177088541343790) (lf 141304022384648) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3244331) (lf 1107996566926999560) (lf 3244331) (lf 3244331)))) (node (node (node (lf 112711552966797) (lf 3342697) (lf 84664140349454) (lf 112711552966797)) (node (lf 135252682408119) (lf 7600833261072361553944) (lf 8781596046065551425610) (lf 135252682408119)) (node (lf 8120901717) (lf 9298086849239174463532) (lf 8120901717) (lf 8120901717)) (node (lf 1684415537923153974) (lf 1098966830100152346) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 119859250970779) (lf 1134986279256612880) (lf 130849266565134) (lf 119859250970779)) (node (lf 12685058221) (lf 6862963500321660567580) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 9150666023434607001652) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 1157559258209747018) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 161631833538599) (lf 1117002666804314179) (lf 9224110711864247484442) (lf 161631833538599)) (node (lf 1695945) (lf 6862999530218191224862) (lf 1695945) (lf 1695945)) (node (lf 1876133) (lf 9150666037728258162766) (lf 1876133) (lf 1876133)) (node (lf 3211535) (lf 84664140349448) (lf 3211535) (lf 3211535))) (node (node (lf 7583703057) (lf 6715389541134645952528) (lf 8781596025174830497828) (lf 7583703057)) (node (lf 5436448785) (lf 7822230227550390878248) (lf 5436448785) (lf 5436448785)) (node (lf 9372026984762365821102) (lf 1157560353560641548) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3391797) (lf 1126035154961088520) (lf 3391797) (lf 3391797)))) (node (node (node (lf 44531361898505) (lf 3506545) (lf 1044919782924828686) (lf 44531361898505)) (node (lf 12416622761) (lf 7896026202248525037592) (lf 9224480033421971603530) (lf 12416622761)) (node (lf 51133398278219) (lf 7896026214343152943150) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 1157552658589745188) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1302559) (lf 1116979577060089886) (lf 90162503909398) (lf 1302559)) (node (lf 8523341855) (lf 7600896313666168111132) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 8855401025763917086774) (lf 8523603999) (lf 8523603999)) (node (lf 69826975227999) (lf 1157555961688080488) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 127555698294953) (lf 1144031961552699459) (lf 9076599809669085937690) (lf 127555698294953)) (node (lf 15638077641) (lf 8043618172535514284062) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 9372063014101892137072) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522841) (lf 1107970178647539720) (lf 3522841) (lf 3522841))) (node (node (lf 133602945179827) (lf 8855419019271705673744) (lf 1098976173398310950) (lf 133602945179827)) (node (lf 12470404365078758056002) (lf 9297996775047603634216) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1153054011731804368) (lf 141303216979982) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3547567) (lf 76973061881868) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 2483134469) (lf 3293523) (lf 801717702841647116) (lf 2483134469)) (node (lf 12148170917) (lf 6715326495137909162008) (lf 134148204101670) (lf 12148170917)) (node (lf 1745107) (lf 9298140890235679752232) (lf 1745107) (lf 1745107)) (node (lf 68727329169461) (lf 130852689133590) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650343447) (lf 3244411) (lf 130849265991694) (lf 30238650343447)) (node (lf 94905178124558541550665754) (lf 8855401009271242670104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066907) (lf 9371864819434403758126) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056315) (lf 130852689133606) (lf 2056315) (lf 2056315))) (node (node (lf 270367) (lf 1116987273641484332) (lf 1044932977064558614) (lf 270367)) (node (lf 1564857) (lf 6420223629252828135454) (lf 1564857) (lf 1564857)) (node (lf 1827037) (lf 8043744288718243676218) (lf 1827037) (lf 1827037)) (node (lf 2105599) (lf 1126035157578367094) (lf 2105599) (lf 2105599))) (node (node (lf 96768634421388) (lf 9297843639466133225488) (lf 9076897047244492931098) (lf 96768634421388)) (node (lf 59928551710733) (lf 8855401012569777553438) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441600868428) (lf 17247289352) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3162407) (lf 909824986230177800) (lf 3162407) (lf 3162407)))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 909804097791148044) (lf 24740957921293)) (node (lf 65424633258007) (lf 6862945483724127797272) (lf 9076743938051301589042) (lf 65424633258007)) (node (lf 14564384979) (lf 7379535393577343860780) (lf 14564384979) (lf 14564384979)) (node (lf 9298276040563618513108) (lf 801725404724740122) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 50031738724379) (lf 684626312694005776) (lf 1098989367538040846) (lf 50031738724379)) (node (lf 4094124061) (lf 7822131141761518780444) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 9298276001523035996206) (lf 6241869901) (lf 6241869901)) (node (lf 138004481663163) (lf 1157555958064201778) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1315079681447600132) (lf 1080963973643788342) (lf 1108016358136594454) (lf 1315079681447600132)) (node (lf 680003) (lf 8043555122140730982430) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 9298276015816687157320) (lf 1892581) (lf 1892581)) (node (lf 3375365) (lf 84664140283912) (lf 3375365) (lf 3375365))) (node (node (lf 130854635831471) (lf 6862900443329807499280) (lf 8781451909986754379812) (lf 130854635831471)) (node (lf 16040730831) (lf 9297933724652820332584) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735783) (lf 1157509776025010188) (lf 140203907735783) (lf 140203907735783)) (node (lf 3440941) (lf 1071972167417741320) (lf 3440941) (lf 3440941)))) (node (node (node (lf 112161730035853) (lf 3342701) (lf 111055640641550) (lf 112161730035853)) (node (lf 3825655833) (lf 6862972505321892069400) (lf 1044946171472969802) (lf 3825655833)) (node (lf 8120901657) (lf 8855419034664868462636) (lf 8120901657) (lf 8120901657)) (node (lf 136905775538391) (lf 1125988427864424474) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10478020867438799962124) (lf 783709902542848024) (lf 1108016358136594446) (lf 10478020867438799962124)) (node (lf 16980091053) (lf 9371720694350722990108) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 8043618185729653817398) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792889672121417788) (lf 1044950573076250706) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727649128487) (lf 1135019264605519939) (lf 1044919782924927002) (lf 57727649128487)) (node (lf 1761487) (lf 8043591150937750011934) (lf 1761487) (lf 1761487)) (node (lf 16577847527) (lf 9372081009808703979598) (lf 16577847527) (lf 16577847527)) (node (lf 3440913) (lf 115454224023560) (lf 3440913) (lf 3440913))) (node (node (lf 11879686313) (lf 8043555114444149587984) (lf 8781695104366632828964) (lf 11879686313)) (node (lf 14027448525) (lf 7600878305864728363048) (lf 14027448525) (lf 14027448525)) (node (lf 62129856946281) (lf 141298250317838) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359035) (lf 76968364195852) (lf 3359035) (lf 3359035)))) (node (node (node (lf 82209907429036952849072136) (lf 3309941) (lf 1125984577425457166) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 7379535382582227583000) (lf 9076843034835289964626) (lf 16711622825)) (node (lf 52232909905947) (lf 9371765740242601426990) (lf 52232909905947) (lf 52232909905947)) (node (lf 66528440393833) (lf 1157560355171254308) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 34636696870927) (lf 783718698635870248) (lf 1044925280483049494) (lf 34636696870927)) (node (lf 17114325179) (lf 8855274910680699322396) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 9372026953419035902006) (lf 14967070879) (lf 14967070879)) (node (lf 115457138711704186097745982) (lf 1126027460996972648) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 163831125229612) (lf 1117024657037197379) (lf 9002920919765170602010) (lf 163831125229612)) (node (lf 12175256455500821782594) (lf 9371783745845017919518) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 132506789159081) (lf 88521021857818) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293467) (lf 909817289648668680) (lf 3293467) (lf 3293467))) (node (node (lf 1089973376620331187) (lf 9298275985030361579536) (lf 1044946171204288550) (lf 1089973376620331187)) (node (lf 120410953392339) (lf 7822320299542938452008) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011328954544) (lf 141303753916430) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3457353) (lf 6567734521552385032204) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 40133315338245) (lf 3539285) (lf 76973062012940) (lf 40133315338245)) (node (lf 16443187381) (lf 7600770210677578252312) (lf 1126030756914511910) (lf 16443187381)) (node (lf 16443482325) (lf 9372026945722454507560) (lf 16443482325) (lf 16443482325)) (node (lf 1675407238955171892) (lf 135250735710230) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1252030385236410391) (lf 3391869) (lf 909824986230177806) (lf 1252030385236410391)) (node (lf 138001528610995) (lf 9372026936926361485336) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003407855819) (lf 9371873826633658515502) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243499579) (lf 141303619682342) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319071) (lf 837765192699297838) (lf 945866977925742614) (lf 1319071)) (node (lf 1548473) (lf 7379454321087469649950) (lf 1548473) (lf 1548473)) (node (lf 1826977) (lf 9371927876426256826426) (lf 1826977) (lf 1826977)) (node (lf 3162371) (lf 693631310173929480) (lf 3162371) (lf 3162371))) (node (node (lf 1433647) (lf 6641530507245635469328) (lf 909817289648685092) (lf 1433647)) (node (lf 114912724082829) (lf 9298140884738121613342) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 127554154201096) (lf 1957999) (lf 1957999)) (node (lf 3309863) (lf 1071954575231434760) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42334217674757) (lf 3195235) (lf 945832894810177548) (lf 42334217674757)) (node (lf 93694038668630720082395158) (lf 7895963151853741735960) (lf 9224416969833048768562) (lf 93694038668630720082395158)) (node (lf 16577650899) (lf 9371783753541599313964) (lf 16577650899) (lf 16577650899)) (node (lf 9298262528114529304756) (lf 945844442769276954) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1270064576834289691) (lf 810727102260609040) (lf 115455969345550) (lf 1270064576834289691)) (node (lf 8389107765) (lf 9150296715071022415900) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 9371765743541136310324) (lf 8389369941) (lf 8389369941)) (node (lf 9372081034554964132026) (lf 945866983227408458) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 98967590600869) (lf 918836583665786938) (lf 6567779565245240213530) (lf 98967590600869)) (node (lf 15369674957) (lf 7379481342685233922078) (lf 15369674957) (lf 15369674957)) (node (lf 1990887) (lf 8855419052257054507084) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 111055640576008) (lf 3514795) (lf 3514795))) (node (node (lf 15973466287) (lf 7895918111459421437968) (lf 8560199067492894195748) (lf 15973466287)) (node (lf 16040845519) (lf 7600842277067709333544) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485263) (lf 801729253753634828) (lf 140203773485263) (lf 140203773485263)) (node (lf 3506479) (lf 127550597431304) (lf 3506479) (lf 3506479)))) (node (node (node (lf 43433863553039) (lf 3285391) (lf 130849265860622) (lf 43433863553039)) (node (lf 8120639541) (lf 8043564126041450856472) (lf 9224416983027188301898) (lf 8120639541)) (node (lf 14564384921) (lf 9298239971626505338924) (lf 14564384921) (lf 14564384921)) (node (lf 136905775308983) (lf 801730896981164065) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478164998020239958028) (lf 711654507528044572) (lf 801725399422943254) (lf 10478164998020239958028)) (node (lf 4228341807) (lf 6862999529118679597084) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 7896107283534492270646) (lf 6376087639) (lf 6376087639)) (node (lf 1153060609606975676) (lf 1071972170840522834) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 89464347826477860678582280) (lf 981897974504865859) (lf 1107970178647638042) (lf 89464347826477860678582280)) (node (lf 57730333745161) (lf 9150404802561591132190) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642313) (lf 9372026971011221946454) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211543) (lf 84664945688584) (lf 3211543) (lf 3211543))) (node (node (lf 16174686377) (lf 8855220860888101011472) (lf 9224443983734231646244) (lf 16174686377)) (node (lf 14027432137) (lf 8855256902879259574312) (lf 14027432137) (lf 14027432137)) (node (lf 62129722695729) (lf 141299189956622) (lf 62129722695729) (lf 62129722695729)) (node (lf 3522875) (lf 76973061816332) (lf 3522875) (lf 3522875)))) (node (node (node (lf 936845490254913676) (lf 3277175) (lf 945846087204503566) (lf 936845490254913676)) (node (lf 33539064487963) (lf 7600959361861928157208) (lf 1108000964973789266) (lf 33539064487963)) (node (lf 50033349713947) (lf 9150422825756193669166) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528440295481) (lf 97859890626593) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 52228882882575) (lf 927833887450095656) (lf 1125990074983677974) (lf 52228882882575)) (node (lf 12819226783) (lf 8043681221830785957916) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 7822320309438543102010) (lf 17114587343) (lf 17114587343)) (node (lf 140204578824415) (lf 141303619682412) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1417261) (lf 1144050653250650179) (lf 8781596019677272358938) (lf 1417261)) (node (lf 120410416455883) (lf 7896107270340352737310) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855486620552901755048) (lf 141303753916449) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440925) (lf 1071946878649925640) (lf 3440925) (lf 3440925))) (node (node (lf 1482805) (lf 6420169582758764707864) (lf 1107996566926999590) (lf 1482805)) (node (lf 133055538430163) (lf 9298059825442386935848) (lf 133055538430163) (lf 133055538430163)) (node (lf 16443662515) (lf 141297579147286) (lf 16443662515) (lf 16443662515)) (node (lf 3244363) (lf 693631315676971020) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 40133852274697) (lf 3359067) (lf 1125976880844161036) (lf 40133852274697)) (node (lf 1499191) (lf 8855148807692109463576) (lf 8560199075189475590194) (lf 1499191)) (node (lf 65426915254355) (lf 8855220876281263800364) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028053) (lf 738678859909857306) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1253401) (lf 3539325) (lf 1071954575231434766) (lf 1253401)) (node (lf 1126004373065261234) (lf 6346391615862070296604) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9224371956933029675210) (lf 8855401021365870575662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204713140467) (lf 141304022384678) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1351717) (lf 963865983540813870) (lf 1098989367538040854) (lf 1351717)) (node (lf 1515697) (lf 8043537107742221467678) (lf 1515697) (lf 1515697)) (node (lf 1810593) (lf 9372062984415078187066) (lf 1810593) (lf 1810593)) (node (lf 3227907) (lf 909804095508938760) (lf 3227907) (lf 3227907))) (node (node (lf 3154436111) (lf 7895909104260166680592) (lf 1071946878649942052) (lf 3154436111)) (node (lf 14027432077) (lf 9372026940224896368670) (lf 14027432077) (lf 14027432077)) (node (lf 69826438094895) (lf 141303619682312) (lf 69826438094895) (lf 69826438094895)) (node (lf 3506473) (lf 1044946171204288520) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9887797121271134789636) (lf 3342691) (lf 1044912086612508684) (lf 9887797121271134789636)) (node (lf 104465954169010) (lf 9297915701458217795608) (lf 9224471013028577312818) (lf 104465954169010)) (node (lf 5973401685) (lf 8043699245025388494892) (lf 5973401685) (lf 5973401685)) (node (lf 69827109511223) (lf 88521021685786) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 102265185861787) (lf 963849490866397200) (lf 1126015363751493646) (lf 102265185861787)) (node (lf 12685107381) (lf 6862945485923151052828) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 7822320306140008218676) (lf 8389369885) (lf 8389369885)) (node (lf 68727732084845) (lf 111061479817290) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30239724216359) (lf 1135009369000796218) (lf 738675008532152346) (lf 30239724216359)) (node (lf 15302557896) (lf 8855220868584682405918) (lf 15302557896) (lf 15302557896)) (node (lf 1908965) (lf 9298276018015710412876) (lf 1908965) (lf 1908965)) (node (lf 3293449) (lf 130849265795080) (lf 3293449) (lf 3293449))) (node (node (lf 3288702993) (lf 9297870661063897497616) (lf 9076707901557701165092) (lf 3288702993)) (node (lf 5436465225) (lf 9371729708147047514152) (lf 5436465225) (lf 5436465225)) (node (lf 140203773255855) (lf 141296640294924) (lf 140203773255855) (lf 140203773255855)) (node (lf 3277107) (lf 130849266565128) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1187857) (lf 3408241) (lf 84664945688590) (lf 1187857)) (node (lf 12416639157) (lf 7600869289869380583448) (lf 9003083075740035301450) (lf 12416639157)) (node (lf 16711885001) (lf 7822230230848925761582) (lf 16711885001) (lf 16711885001)) (node (lf 140204310192311) (lf 1157540563961659428) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 121506572230797) (lf 837756396606275614) (lf 84669643309078) (lf 121506572230797)) (node (lf 4228309023) (lf 8043600157037493141532) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 9371846809433940754486) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 1157560358258262098) (lf 2089087) (lf 2089087))) (node (node (lf 101166882300068) (lf 1144027563506122819) (lf 8560090975604278968346) (lf 101166882300068)) (node (lf 1712329) (lf 7527109338470707314718) (lf 1712329) (lf 1712329)) (node (lf 1621361844068098120) (lf 9372026973210245202010) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3408153) (lf 1044919782924828680) (lf 3408153) (lf 3408153))) (node (node (lf 168228903354419) (lf 8043618164838932889616) (lf 945853783786012710) (lf 168228903354419)) (node (lf 14027399313) (lf 7600896320263237877800) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279994892218925104) (lf 141302814277646) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3440961) (lf 76968364261388) (lf 3440961) (lf 3440961)))) (node (node (node (lf 14295474329) (lf 3408249) (lf 1098968476816801806) (lf 14295474329)) (node (lf 4228341811) (lf 8855337958876459368472) (lf 9224444009022999085138) (lf 4228341811)) (node (lf 104576584825608357357961242) (lf 7600959373956556062766) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955257345633878072) (lf 115459526115366) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86441664369572614550765582) (lf 1144006672785104936) (lf 127550328455190) (lf 86441664369572614550765582)) (node (lf 516153) (lf 8043735265026314502172) (lf 516153) (lf 516153)) (node (lf 778329) (lf 8043699252721969889338) (lf 778329) (lf 778329)) (node (lf 9445881521099733975230) (lf 1157559260625666158) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7315365933) (lf 6198790635077291409424) (lf 8781695098869074690074) (lf 7315365933)) (node (lf 1053962173398221003) (lf 8043699237328807100446) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846282987) (lf 17247092744) (lf 16846282987) (lf 16846282987)) (node (lf 3408159) (lf 111055640772616) (lf 3408159) (lf 3408159))) (node (node (lf 64324987412517) (lf 7600761203478323494936) (lf 1071972167417741350) (lf 64324987412517)) (node (lf 64327672045651) (lf 8855364989270316662824) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 97867339808790) (lf 16846315731) (lf 16846315731)) (node (lf 3375437) (lf 7453223273088327909388) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 17314627588) (lf 3195219) (lf 9002749775282748817420) (lf 17314627588)) (node (lf 12416622771) (lf 6346391613663047041048) (lf 1071984262045827110) (lf 12416622771)) (node (lf 14832804051) (lf 8855401018067335692328) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867093) (lf 141302814277654) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14228553880) (lf 3539321) (lf 115454224154638) (lf 14228553880)) (node (lf 8254873651) (lf 8043708241229526974488) (lf 9224480053213180903534) (lf 8254873651)) (node (lf 138003542139083) (lf 9150485876150976970798) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812229816) (lf 141302814277670) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 999903581619609754) (lf 927836086473351212) (lf 137447141064726) (lf 999903581619609754)) (node (lf 466993) (lf 9371927859933582409756) (lf 466993) (lf 466993)) (node (lf 1056857) (lf 9371873833230728282170) (lf 1056857) (lf 1056857)) (node (lf 1056893) (lf 1157560360539963508) (lf 1056893) (lf 1056893))) (node (node (lf 103915460010125) (lf 7895891089861657165840) (lf 1107970178648211482) (lf 103915460010125)) (node (lf 1679437) (lf 9298086841542593069086) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 90170758299656) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227941) (lf 134148203528200) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1155085) (lf 3408225) (lf 9224173754562449391628) (lf 1155085)) (node (lf 65425170161715) (lf 6420223625954293252120) (lf 8560235103986494619698) (lf 65425170161715)) (node (lf 65427317907479) (lf 9297969755648862617644) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104664461525) (lf 141297579245594) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 3473791) (lf 1044946171204288526) (lf 1269787)) (node (lf 1548349) (lf 7379409283991684235292) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 9371927869829187059758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204578791611) (lf 1157552659529269298) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1315079681447624741) (lf 1116991671687995444) (lf 1108000964973576214) (lf 1315079681447624741)) (node (lf 2105505) (lf 6420241643651337650206) (lf 2105505) (lf 2105505)) (node (lf 1712289) (lf 9150548940839411433544) (lf 1712289) (lf 1712289)) (node (lf 3318163) (lf 1098955282677071880) (lf 3318163) (lf 3318163))) (node (node (lf 61026049777679) (lf 6198817656675055681552) (lf 7748434241857140441124) (lf 61026049777679)) (node (lf 12322920488879407095882) (lf 7600833269868454576168) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1648386740299874350) (lf 88520081391628) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3260715) (lf 1126010965704917000) (lf 3260715) (lf 3260715)))) (node (node (node (lf 94568470151309) (lf 3178861) (lf 90162369576974) (lf 94568470151309)) (node (lf 135252682399922) (lf 8043555118842196099096) (lf 9002956974950468698186) (lf 135252682399922)) (node (lf 5973385241) (lf 9371873825534146887724) (lf 5973385241) (lf 5973385241)) (node (lf 13798732086666477617206) (lf 1157559254988521498) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 1286173) (lf 1143993478645571600) (lf 135247849947150) (lf 1286173)) (node (lf 12685058205) (lf 7379472334386467536924) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 9298239976024551850036) (lf 14832804045) (lf 14832804045)) (node (lf 68727329366077) (lf 1107996569813041226) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1384489) (lf 1135017065582231619) (lf 801725399423041562) (lf 1384489)) (node (lf 15503909065) (lf 7379508364282998194206) (lf 15503909065) (lf 15503909065)) (node (lf 16040927463) (lf 9298239990318203011150) (lf 16040927463) (lf 16040927463)) (node (lf 3244303) (lf 90162369576968) (lf 3244303) (lf 3244303))) (node (node (lf 11879702701) (lf 6862963493724590800912) (lf 9002956954059747770404) (lf 11879702701)) (node (lf 7583965257) (lf 7896017203845363302440) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762097385646) (lf 10804707342) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3424565) (lf 76967290454028) (lf 3424565) (lf 3424565)))) (node (node (node (lf 44531361882121) (lf 3539313) (lf 1071941381091704846) (lf 44531361882121)) (node (lf 12416622745) (lf 8855256894083166552088) (lf 1044950569519480914) (lf 12416622745)) (node (lf 51133398212635) (lf 8855256906177794457646) (lf 51133398212635) (lf 51133398212635)) (node (lf 9372063017957162926262) (lf 141298250907684) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 17044242358287) (lf 1134993975838007326) (lf 801730896981164054) (lf 17044242358287)) (node (lf 12819325111) (lf 7822257242551085383708) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 9150548930943806783542) (lf 14967070935) (lf 14967070935)) (node (lf 115457138711704186634747998) (lf 1157559260223012968) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1044936280432255140) (lf 1080983764853276739) (lf 9224173762259030786074) (lf 1044936280432255140)) (node (lf 15638143177) (lf 8855274911780210950174) (lf 15638143177) (lf 15638143177)) (node (lf 128108474212521) (lf 9372081028500401651824) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195163) (lf 1125984577425457160) (lf 3195163) (lf 3195163))) (node (node (lf 133603213615283) (lf 9298140877041540218896) (lf 1107983372787269670) (lf 133603213615283)) (node (lf 1522263958689046594) (lf 9371783751342576058408) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1153054011731804336) (lf 134151224066062) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3375433) (lf 1071933684510277644) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1170955695131000837) (lf 3342675) (lf 909804095509151756) (lf 1170955695131000837)) (node (lf 134702322573477) (lf 6862900447727854010392) (lf 135247849947174) (lf 134702322573477)) (node (lf 16443416787) (lf 9371927866530652176424) (lf 16443416787) (lf 16443416787)) (node (lf 1675407239156768852) (lf 141303216979990) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 47830836387863) (lf 3277179) (lf 134148203528206) (lf 47830836387863)) (node (lf 103916399648923) (lf 9150548914451132366872) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003676356811) (lf 8855364992568851546158) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827377979483) (lf 130850541649958) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270365) (lf 1135001672419401772) (lf 97863783038998) (lf 270365)) (node (lf 1564849) (lf 6641584558137745408030) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 8855419042361449857082) (lf 1827033) (lf 1827033)) (node (lf 2105597) (lf 1157562559697469558) (lf 2105597) (lf 2105597))) (node (node (lf 103365905588364) (lf 9371630615761105649680) (lf 9224470999834437779482) (lf 103365905588364)) (node (lf 59929625468941) (lf 9371909846634584522782) (lf 59929625468941) (lf 59929625468941)) (node (lf 1639378441600868396) (lf 97867339808776) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3211559) (lf 945853783786012680) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42333143965709) (lf 3514795) (lf 9002920912068589207564) (lf 42333143965709)) (node (lf 65425170161703) (lf 7379454317788934766616) (lf 9224317890641246437426) (lf 65425170161703)) (node (lf 135804250415315) (lf 7527109346167288709164) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040563618513076) (lf 1157522971104264218) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50031738740763) (lf 711647910458277904) (lf 1107996566926999566) (lf 50031738740763)) (node (lf 8389107771) (lf 7895918118056491204636) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 9372062977818008420398) (lf 8389369947) (lf 8389369947)) (node (lf 9372081034555501134042) (lf 1157559256599134258) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 99517413531813) (lf 1116992771199623222) (lf 1126030756914511894) (lf 99517413531813)) (node (lf 14295867593) (lf 9297933719155262193694) (lf 14295867593) (lf 14295867593)) (node (lf 1925349) (lf 9372062992111659581512) (lf 1925349) (lf 1925349)) (node (lf 3416479) (lf 90162369511432) (lf 3416479) (lf 3416479))) (node (node (lf 15973351599) (lf 7379409277394614468624) (lf 9076599815166644076580) (lf 15973351599)) (node (lf 14966972619) (lf 6641611585233067819048) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735759) (lf 738678858970333196) (lf 140203907735759) (lf 140203907735759)) (node (lf 3457325) (lf 1098993765584617480) (lf 3457325) (lf 3457325)))) (node (node (node (lf 918828892453732493) (lf 3162479) (lf 115454224023566) (lf 918828892453732493)) (node (lf 8120639543) (lf 7379481339386699038744) (lf 8781695125257353756746) (lf 8120639543)) (node (lf 14564384981) (lf 9298140892434703007788) (lf 14564384981) (lf 14564384981)) (node (lf 136905775538359) (lf 1157562553523453978) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10478164982626875817996) (lf 1080947480969371672) (lf 1126030756914511886) (lf 10478164982626875817996)) (node (lf 16980091037) (lf 6862972507520915324956) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 8855274924974350483510) (lf 14832738461) (lf 14832738461)) (node (lf 114852675792886373586534460) (lf 1157552661676752978) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57727112241161) (lf 1144026463994478659) (lf 84669643407386) (lf 57727112241161)) (node (lf 1892567) (lf 6863008537417445982238) (lf 1892567) (lf 1892567)) (node (lf 1958119) (lf 9298239993616737894484) (lf 1958119) (lf 1958119)) (node (lf 3457297) (lf 127550328324104) (lf 3457297) (lf 3457297))) (node (node (lf 11879686289) (lf 9297933711458680799248) (lf 9224416962136467374116) (lf 11879686289)) (node (lf 14027448521) (lf 7822239234749645635624) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946257) (lf 10804838414) (lf 62129856946257) (lf 62129856946257)) (node (lf 3391803) (lf 801717702841450508) (lf 3391803) (lf 3391803)))) (node (node (node (lf 82209907429036952849055752) (lf 3211639) (lf 90162503909390) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 7600896311467144855576) (lf 9224416987425234813010) (lf 16711622809)) (node (lf 52232909840411) (lf 7600896323561772761134) (lf 52232909840411) (lf 52232909840411)) (node (lf 66528440393817) (lf 1125990074983677985) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 52228882915343) (lf 819747495654899752) (lf 1071946878649925654) (lf 52228882915343)) (node (lf 12819292335) (lf 9150422815860589019164) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 9298276005921082507318) (lf 14967038159) (lf 14967038159)) (node (lf 115457138711701987074490430) (lf 1157562558757945448) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 19998818348) (lf 1135039055815114819) (lf 9076707896060143026202) (lf 19998818348)) (node (lf 1486230763086635074) (lf 7527172388865490616350) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 136904835670185) (lf 141302814277665) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326235) (lf 945846087204503560) (lf 3326235) (lf 3326235))) (node (node (lf 133053122248883) (lf 9372080975723843518480) (lf 111057922768934) (lf 133053122248883)) (node (lf 1089990970954121427) (lf 7896107275837910876200) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16577896691) (lf 137449758998542) (lf 16577896691) (lf 16577896691)) (node (lf 3539273) (lf 7453178237092054122508) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 22541666164741) (lf 3359063) (lf 1071933684510408716) (lf 22541666164741)) (node (lf 12685058213) (lf 7822131139562495524888) (lf 1108019656671526950) (lf 12685058213)) (node (lf 1810645) (lf 9298275998224501112872) (lf 1810645) (lf 1810645)) (node (lf 136905641320629) (lf 141303753916438) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1252047977422454807) (lf 3416479) (lf 945853783786012686) (lf 1252047977422454807)) (node (lf 138001528610971) (lf 9372062965723380514840) (lf 138001528610971) (lf 138001528610971)) (node (lf 120410684874907) (lf 9150539919346505515054) (lf 120410684874907) (lf 120410684874907)) (node (lf 1702429936701104218) (lf 135248588226598) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1319069) (lf 900815587818102830) (lf 1044946171204288534) (lf 1319069)) (node (lf 1548465) (lf 7527028273677414498334) (lf 1548465) (lf 1548465)) (node (lf 1810649) (lf 9150666026733141884986) (lf 1810649) (lf 1810649)) (node (lf 3187075) (lf 738667307118723080) (lf 3187075) (lf 3187075))) (node (node (lf 3288719399) (lf 6715317483540607893520) (lf 945846087204519972) (lf 3288719399)) (node (lf 14832738507) (lf 9371927861033094037534) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574799) (lf 141302814277640) (lf 69826572574799) (lf 69826572574799)) (node (lf 3326247) (lf 1107983372787269640) (lf 3326247) (lf 3326247)))) (node (node (node (lf 42334217805837) (lf 3228003) (lf 8781596011980690964492) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 8043537104443686584344) (lf 1125997771565662258) (lf 93696104730989123407855638)) (node (lf 16577716439) (lf 7822320301741961707564) (lf 16577716439) (lf 16577716439)) (node (lf 9298276040562678857908) (lf 1157540563290570778) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008792731) (lf 900799095143686160) (lf 1071972167417741326) (lf 102815008792731)) (node (lf 4094009373) (lf 9297870667660967264284) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 8043618184630142189620) (lf 6241820701) (lf 6241820701)) (node (lf 9298289549712696230074) (lf 1157540566511796298) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 125355869667493) (lf 927843783054745658) (lf 7453223280784909303834) (lf 125355869667493)) (node (lf 125358554317000) (lf 7600842271570151194654) (lf 125358554317000) (lf 125358554317000)) (node (lf 1990891) (lf 9298140910026889052236) (lf 1990891) (lf 1990891)) (node (lf 3522821) (lf 115454223958024) (lf 3522821) (lf 3522821))) (node (node (lf 1450033) (lf 8043492064049366286352) (lf 909817291930681380) (lf 1450033)) (node (lf 1071978771065200842) (lf 7895990182247599030312) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 140203773485231) (lf 909815644810723340) (lf 140203773485231) (lf 140203773485231)) (node (lf 3162419) (lf 1071984262045827080) (lf 3162419) (lf 3162419)))) (node (node (node (lf 43433863667727) (lf 3309935) (lf 135247849242638) (lf 43433863667727)) (node (lf 3825541145) (lf 9150368770466037219352) (lf 1098989367538319434) (lf 3825541145)) (node (lf 14564368585) (lf 9372026947921477763116) (lf 14564368585) (lf 14564368585)) (node (lf 140204310421719) (lf 801730902282879012) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10537361549) (lf 837755297094647836) (lf 909811792090447894) (lf 10537361549)) (node (lf 4228341791) (lf 8043591149838238384156) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 8043681236124437119030) (lf 6376087631) (lf 6376087631)) (node (lf 9445872513900345000124) (lf 1157555960211685458) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 89464347826477860678565896) (lf 1080977167783411779) (lf 1125984577425555482) (lf 89464347826477860678565896)) (node (lf 1477237858288402505) (lf 9297978755151535980574) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 66528037642281) (lf 9298276023513268551766) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277079) (lf 801725399422943240) (lf 3277079) (lf 3277079))) (node (node (lf 16174686353) (lf 6863008529720864587792) (lf 9224471005331995918372) (lf 16174686353)) (node (lf 16174948557) (lf 9150404808059149271080) (lf 16174948557) (lf 16174948557)) (node (lf 62129722499121) (lf 141300800765966) (lf 62129722499121) (lf 62129722499121)) (node (lf 3350935) (lf 1071933684510212108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 114361021759633) (lf 3309943) (lf 1044925280483049486) (lf 114361021759633)) (node (lf 4094124059) (lf 7822320290746845429784) (lf 1126015363751706706) (lf 4094124059)) (node (lf 67626072694811) (lf 9297996778346138517550) (lf 67626072694811) (lf 67626072694811)) (node (lf 66528306077785) (lf 141299189956646) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 52231030431767) (lf 1080956277062393896) (lf 97859890626582) (lf 52231030431767)) (node (lf 17114325167) (lf 8043699236229295472668) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 7896107285733515526202) (lf 14966972575) (lf 14966972575)) (node (lf 140204310388959) (lf 141303753916524) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7315267629) (lf 1144052852273938499) (lf 9002956948562189631514) (lf 7315267629)) (node (lf 129206509478091) (lf 8043681222930297585694) (lf 129206509478091) (lf 129206509478091)) (node (lf 9150634525732254580904) (lf 137449759055994) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473693) (lf 1107975676205760520) (lf 3473693) (lf 3473693))) (node (node (lf 31339638579237) (lf 6715317487938654404632) (lf 1126010965704917030) (lf 31339638579237)) (node (lf 133055538446547) (lf 9371846801737359360040) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846348531) (lf 90170758299670) (lf 16846348531) (lf 16846348531)) (node (lf 3260747) (lf 9224065668171392303116) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 40134926016521) (lf 3490139) (lf 7748434228663000907788) (lf 40134926016521)) (node (lf 31339772796951) (lf 9150296712871999160344) (lf 909824988512075826) (lf 31339772796951)) (node (lf 48934106587159) (lf 9297942734051098345516) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028021) (lf 1157515274522755098) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330573028833030774806) (lf 3359103) (lf 1098976173398310926) (lf 10330573028833030774806)) (node (lf 9224227824150620029082) (lf 6420178592157042720796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8191345281055680184474) (lf 9150548926545760272430) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204713140459) (lf 1157536166854606898) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 29140078370853) (lf 1080959575597277230) (lf 1107996566926999574) (lf 29140078370853)) (node (lf 1515681) (lf 8855193846986918133790) (lf 1515681) (lf 1515681)) (node (lf 1777873) (lf 8855365006862502707272) (lf 1777873) (lf 1777873)) (node (lf 3252619) (lf 945832893064773640) (lf 3252619) (lf 3252619))) (node (node (lf 7449468967) (lf 8043483056850111528976) (lf 1098968476816818212) (lf 7449468967)) (node (lf 14832738445) (lf 9298275992726942973982) (lf 14832738445) (lf 14832738445)) (node (lf 1648386740367253582) (lf 135250735710216) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3522857) (lf 111057922768904) (lf 3522857) (lf 3522857)))) (node (node (node (lf 95118293082253) (lf 3178857) (lf 1098955282677858316) (lf 95118293082253)) (node (lf 1107989974287311026) (lf 9371702677753190219800) (lf 9224480020227832070194) (lf 1107989974287311026)) (node (lf 5973401673) (lf 9150503889449974857772) (lf 5973401673) (lf 5973401673)) (node (lf 66528440148023) (lf 141297579819034) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 119857371906203) (lf 981863889644314640) (lf 127550597431310) (lf 119857371906203)) (node (lf 12685107373) (lf 7379454319987958022172) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 7896107282434980642868) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084797) (lf 141300801044554) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1324087980348211239) (lf 1144016568389754938) (lf 8781388854094412939290) (lf 1324087980348211239)) (node (lf 15302557900) (lf 9150368773764572102686) (lf 15302557900) (lf 15302557900)) (node (lf 15638241445) (lf 9372062994310682837068) (lf 15638241445) (lf 15638241445)) (node (lf 3178765) (lf 134148203331592) (lf 3178765) (lf 3178765))) (node (node (lf 7583703085) (lf 6346436645261274316816) (lf 9224281854147646013476) (lf 7583703085)) (node (lf 7583965263) (lf 6715425583125804515368) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762366017742) (lf 1071945231396356108) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3309875) (lf 137447141638152) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9346855575561) (lf 3441009) (lf 801725399422943246) (lf 9346855575561)) (node (lf 12416639145) (lf 6863008534118911098904) (lf 9076870052035007725642) (lf 12416639145)) (node (lf 14564270233) (lf 9297969756748374245422) (lf 14564270233) (lf 14564270233)) (node (lf 9372063017957968363734) (lf 1044925280483049505) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12684861581) (lf 954849988058832926) (lf 1071941381091704854) (lf 12684861581)) (node (lf 8523341879) (lf 9371765730346996776988) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 9371864823832450269238) (lf 6376054815) (lf 6376054815)) (node (lf 69827243729007) (lf 1157562557281550418) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1044936280432255140) (lf 1117009263874179139) (lf 801725403315453978) (lf 1044936280432255140)) (node (lf 1777865) (lf 7600896314765679738910) (lf 1777865) (lf 1777865)) (node (lf 1621361844068098088) (lf 9298276025712291807322) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424537) (lf 84669643309064) (lf 3424537) (lf 3424537))) (node (node (lf 168229171789875) (lf 9297996761853464100880) (lf 1044932977064558630) (lf 168229171789875)) (node (lf 16174948497) (lf 7822257249148155150376) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 10805411854) (lf 132507192074449) (lf 132507192074449)) (node (lf 3473729) (lf 801717702841516044) (lf 3473729) (lf 3473729)))) (node (node (node (lf 14295670937) (lf 3424633) (lf 1107975676205760526) (lf 14295670937)) (node (lf 4228341787) (lf 9150485864056349065240) (lf 9224471030620763357266) (lf 4228341787)) (node (lf 104576584825608357357895706) (lf 7822320302841473335342) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554793) (lf 141301337702438) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 122608365592731) (lf 783720897659125804) (lf 7248068630) (lf 122608365592731)) (node (lf 516145) (lf 8043744272225569259548) (lf 516145) (lf 516145)) (node (lf 778321) (lf 8855355991966666555450) (lf 778321) (lf 778321)) (node (lf 9445881521099197104318) (lf 1108016361022341230) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7315234829) (lf 6346364587667236257808) (lf 9003056027753991962650) (lf 7315234829)) (node (lf 119860593524939) (lf 9371864810638310735902) (lf 119860593524939) (lf 119860593524939)) (node (lf 16040943819) (lf 10804707336) (lf 16040943819) (lf 16040943819)) (node (lf 3490079) (lf 115454224154632) (lf 3490079) (lf 3490079))) (node (node (lf 11363464596172608782372) (lf 7895909108658213191704) (lf 1098993765584617510) (lf 11363464596172608782372)) (node (lf 1531274456747122770) (lf 9150512894450206359592) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 16846315699) (lf 111061479538710) (lf 16846315699) (lf 16846315699)) (node (lf 3490125) (lf 7748371178268217606156) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 872488965) (lf 3227987) (lf 9076536751577721241612) (lf 872488965)) (node (lf 103915996995749) (lf 6420178589958019465240) (lf 1099005860212703270) (lf 103915996995749)) (node (lf 14832804051) (lf 9150548923247225389096) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867061) (lf 10805411862) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14228553884) (lf 3187075) (lf 127550328455182) (lf 14228553884)) (node (lf 67623924949019) (lf 9150512885654113337368) (lf 67623924949019) (lf 67623924949019)) (node (lf 122610245066955) (lf 9298059828740921819182) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445854497302006923448) (lf 17247862822) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 122058542678175) (lf 981879282807103532) (lf 909824986230177814) (lf 122058542678175)) (node (lf 96718788214909369626001440) (lf 9372026939125384740892) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729121) (lf 8043735281518988918842) (lf 729121) (lf 729121)) (node (lf 1056889) (lf 1126034058066739316) (lf 1056889) (lf 1056889))) (node (node (lf 846773498580074636) (lf 8043465042451602014224) (lf 1125984577426128922) (lf 846773498580074636)) (node (lf 59928820162635) (lf 8043735266125826129950) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722466349) (lf 141298250317832) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309861) (lf 135247849373704) (lf 3309861) (lf 3309861)))) (node (node (node (lf 15944059559941) (lf 3440993) (lf 7748542315054057996300) (lf 15944059559941)) (node (lf 30239992635415) (lf 6641584554839210524696) (lf 945853785531105330) (lf 30239992635415)) (node (lf 12618104422856315822162) (lf 9297978762848117375020) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139104664461493) (lf 801725399423000602) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 32437673631771) (lf 3506559) (lf 111057922768910) (lf 32437673631771)) (node (lf 4094124085) (lf 7526983236581629083676) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 9150666020136072118318) (lf 1810525) (lf 1810525)) (node (lf 140204578660539) (lf 141299190431794) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1315075283132653572) (lf 900819985864613942) (lf 1071984262045827094) (lf 1315075283132653572)) (node (lf 9445588753034933305504) (lf 6862963501421172195358) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9445732885817342951584) (lf 9298239987019668127816) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326211) (lf 1125976880843948040) (lf 3326211) (lf 3326211))) (node (node (lf 91277957943850287122137102) (lf 6346391609265000529936) (lf 8560090981101837107236) (lf 91277957943850287122137102)) (node (lf 12322920488879407095822) (lf 8855211866882985787432) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 140203907735787) (lf 88520081457164) (lf 140203907735787) (lf 140203907735787)) (node (lf 3309867) (lf 1044950569250865160) (lf 3309867) (lf 3309867)))) (node (node (node (lf 112160656195725) (lf 3195245) (lf 2550317070) (lf 112160656195725)) (node (lf 1515577) (lf 6641611576436974796824) (lf 9076743951245441122378) (lf 1515577)) (node (lf 8120901705) (lf 9150539918246993887276) (lf 8120901705) (lf 8120901705)) (node (lf 1684412239320891446) (lf 1107974029354909722) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 33537051025421) (lf 702645109250031640) (lf 137447141638158) (lf 33537051025421)) (node (lf 16980091061) (lf 8043555121041219354652) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 9372026952319524274228) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672658419772) (lf 1157560357721391178) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 22542605918217) (lf 1144024264971190339) (lf 909811792090546202) (lf 22542605918217)) (node (lf 1761481) (lf 7527082316872943042590) (lf 1761481) (lf 1761481)) (node (lf 16577798375) (lf 9372026966613175435342) (lf 16577798375) (lf 16577798375)) (node (lf 3293455) (lf 2550317064) (lf 3293455) (lf 3293455))) (node (node (lf 11879702697) (lf 7527046280379342618640) (lf 9076743930354720194596) (lf 11879702697)) (node (lf 5436416017) (lf 8043591156435308150824) (lf 5436416017) (lf 5436416017)) (node (lf 9372022478413690945710) (lf 17247158286) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3359031) (lf 693631310173945868) (lf 3359031) (lf 3359031)))) (node (node (node (lf 44533509398537) (lf 3178869) (lf 1098962979258581006) (lf 44533509398537)) (node (lf 16711622837) (lf 9150404799263056248856) (lf 8781695129655400267858) (lf 16711622837)) (node (lf 67626206978075) (lf 9150404811357684154414) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372058511608756486326) (lf 1157555957124677668) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 34636696870935) (lf 1144001175226966046) (lf 909817289648668694) (lf 34636696870935)) (node (lf 12819325103) (lf 7896044218846057807900) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 9371909859828724056118) (lf 14967070927) (lf 14967070927)) (node (lf 115457138711704186634747966) (lf 1108013062487457896) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3959808045) (lf 1135026961187029059) (lf 7748542322750639390746) (lf 3959808045)) (node (lf 1663051) (lf 9150422816960100646942) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 9372081032898448162936) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244315) (lf 90162503909384) (lf 3244315) (lf 3244315))) (node (node (lf 133603213631667) (lf 9371927853336512643088) (lf 1125997771565187110) (lf 133603213631667)) (node (lf 1522266157712302146) (lf 7527172394363048755240) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1153054011731607728) (lf 141303619682318) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3408201) (lf 6051225687487578062860) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 13745036271621) (lf 3391829) (lf 945832893064986636) (lf 13745036271621)) (node (lf 16443154611) (lf 7379409281792660979736) (lf 1099009158747635750) (lf 16443154611)) (node (lf 16443449557) (lf 9150666016837537234984) (lf 16443449557) (lf 16443449557)) (node (lf 1675407239156768820) (lf 134151224066070) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 47832447000599) (lf 3309947) (lf 135247849373710) (lf 47832447000599)) (node (lf 138001394393243) (lf 9371909843336049639448) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245001371) (lf 9150512897748741242926) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827377979451) (lf 141303216980006) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270361) (lf 1144008871808360492) (lf 1071954575231434774) (lf 270361)) (node (lf 1564833) (lf 6715371534432717832222) (lf 1564833) (lf 1564833)) (node (lf 1827025) (lf 9150566947541339553850) (lf 1827025) (lf 1827025)) (node (lf 2105593) (lf 76966753566728) (lf 2105593) (lf 2105593))) (node (node (lf 103365704188044) (lf 5829873768000938803216) (lf 9224480007033692536858) (lf 103365704188044)) (node (lf 12249124504285802504204) (lf 8855419026968287068190) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1639371844329504812) (lf 141300800765960) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3227943) (lf 1044932977064558600) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42334217707533) (lf 3539297) (lf 9076707888363561631756) (lf 42334217707533)) (node (lf 65425170161687) (lf 7600815246673852039192) (lf 1044932977333436466) (lf 65425170161687)) (node (lf 16577667287) (lf 8043618180232095678508) (lf 16577667287) (lf 16577667287)) (node (lf 9298276040563618382004) (lf 909815645750247450) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1270046982769180699) (lf 756683906732064784) (lf 1126010965704917006) (lf 1270046982769180699)) (node (lf 4094074925) (lf 8043492070646436053020) (lf 4094074925) (lf 4094074925)) (node (lf 6241869853) (lf 9372080992216517935150) (lf 6241869853) (lf 6241869853)) (node (lf 9372081034555501134010) (lf 1157560356110778418) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 125906229469349) (lf 1135007169977540662) (lf 1126035154961088534) (lf 125906229469349)) (node (lf 15369609417) (lf 6715398556030482104350) (lf 15369609417) (lf 15369609417)) (node (lf 1990885) (lf 9372081006510169096264) (lf 1990885) (lf 1990885)) (node (lf 3449251) (lf 2550251528) (lf 3449251) (lf 3449251))) (node (node (lf 130854635831471) (lf 7526983229984559317008) (lf 9224173767756588924964) (lf 130854635831471)) (node (lf 16040714443) (lf 6715398561528040243240) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735727) (lf 1157515273583230988) (lf 140203907735727) (lf 140203907735727)) (node (lf 3506477) (lf 1108000964973576200) (lf 3506477) (lf 3506477)))) (node (node (node (lf 25840603766799) (lf 3211631) (lf 127550328324110) (lf 25840603766799)) (node (lf 3825639465) (lf 7600842268271616311320) (lf 9003056054142271029322) (lf 3825639465)) (node (lf 14564384969) (lf 9371927868729675431980) (lf 14564384969) (lf 14564384969)) (node (lf 140204444672215) (lf 90170758316068) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10478164998020239958042) (lf 1116976278525206552) (lf 738675003700232214) (lf 10478164998020239958042)) (node (lf 1564735) (lf 7379481341585722294300) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 9297996782744185028662) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245789) (lf 115459526328402) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 57728185999397) (lf 954876376337989699) (lf 1071941381091803162) (lf 57728185999397)) (node (lf 126458200178888) (lf 8043600158137004769310) (lf 126458200178888) (lf 126458200178888)) (node (lf 2023655) (lf 9372026969911710318676) (lf 2023655) (lf 2023655)) (node (lf 3490065) (lf 135247849242632) (lf 3490065) (lf 3490065))) (node (node (lf 16174686381) (lf 9371720687753653223440) (lf 1071946878650515492) (lf 16174686381)) (node (lf 16174948559) (lf 7896026211044618059816) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946225) (lf 17247289358) (lf 62129856946225) (lf 62129856946225)) (node (lf 3440955) (lf 909804095508955148) (lf 3440955) (lf 3440955)))) (node (node (node (lf 96767761850508) (lf 3228023) (lf 801730896981164046) (lf 96767761850508)) (node (lf 1531963) (lf 8043618169236979400728) (lf 1071972167417954386) (lf 1531963)) (node (lf 67626341195803) (lf 8043618181331607306286) (lf 67626341195803) (lf 67626341195803)) (node (lf 66528440393785) (lf 1125990077601628196) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 52231030431771) (lf 900812289283219496) (lf 1098968476816801814) (lf 52231030431771)) (node (lf 12819292319) (lf 9297996768450533867548) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 9372062982216054931510) (lf 17114587351) (lf 17114587351)) (node (lf 140204578889967) (lf 130852689133676) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 19998916652) (lf 1144046255204073539) (lf 8560235090792355086362) (lf 19998916652)) (node (lf 1486237360156401730) (lf 7600959365160463040542) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 9150666052579048063176) (lf 17247862817) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375389) (lf 1044925280483049480) (lf 3375389) (lf 3375389))) (node (node (lf 133053390684339) (lf 5829873772398985314328) (lf 1071967769371164710) (lf 133053390684339)) (node (lf 119861130461395) (lf 8043681228427855724584) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846332147) (lf 141304022384654) (lf 16846332147) (lf 16846332147)) (node (lf 3162443) (lf 7748326142271943819276) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 40133852209157) (lf 3424599) (lf 1098955282677284876) (lf 40133852209157)) (node (lf 16443154597) (lf 7895918115857467949080) (lf 1126034055449444390) (lf 16443154597)) (node (lf 2007253) (lf 9372062974519473537064) (lf 2007253) (lf 2007253)) (node (lf 139104664576213) (lf 137449758998550) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1252047979033067543) (lf 3473789) (lf 1044932977064558606) (lf 1252047979033067543)) (node (lf 138001260109979) (lf 9372080980121890029592) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855771) (lf 9298113871936450363438) (lf 138003407855771) (lf 138003407855771)) (node (lf 1702428837122097210) (lf 141303753916454) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1319065) (lf 918829986596020270) (lf 111057922768918) (lf 1319065)) (node (lf 1548449) (lf 7822176178857304195102) (lf 1548449) (lf 1548449)) (node (lf 1810641) (lf 9298239979323086733370) (lf 1810641) (lf 1810641)) (node (lf 3195139) (lf 76968364179464) (lf 3195139) (lf 3195139))) (node (node (lf 3288719375) (lf 6862891436130552741904) (lf 1044925280483065892) (lf 3288719375)) (node (lf 13758980237) (lf 9150666011339979096094) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574767) (lf 17247862792) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424553) (lf 1125997771565187080) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9887652997286160605188) (lf 3260771) (lf 9076743917160580661260) (lf 9887652997286160605188)) (node (lf 135802102669491) (lf 8855193843688383250456) (lf 9076870038840868192306) (lf 135802102669491)) (node (lf 1108007568621101266) (lf 7896107278036934131756) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2023543) (lf 1044923634571608090) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 927820693310562320) (lf 1098993765584617486) (lf 120407194837147)) (node (lf 8389107757) (lf 9371657643955939688476) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 9297996781644673400884) (lf 8389369933) (lf 8389369933)) (node (lf 9372076526007534436538) (lf 1044946175029739594) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 125356406538405) (lf 981886979388497978) (lf 7748371185964799000602) (lf 125356406538405)) (node (lf 14228750536) (lf 7895990176750040891422) (lf 14228750536) (lf 14228750536)) (node (lf 133056612319460) (lf 9150666036628746534988) (lf 133056612319460) (lf 133056612319460)) (node (lf 3547567) (lf 127550328258568) (lf 3547567) (lf 3547567))) (node (node (lf 3288719401) (lf 8855148803294062952464) (lf 8781559996377811468324) (lf 3288719401)) (node (lf 1712209) (lf 8855220874082240544808) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 945844441829752844) (lf 140203773452495) (lf 140203773452495)) (node (lf 3195187) (lf 1108013059601661960) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1216014783430656015) (lf 3342703) (lf 137447140933646) (lf 1216014783430656015)) (node (lf 8120639529) (lf 9371729699350954491928) (lf 1107996566927278154) (lf 8120639529)) (node (lf 16711885013) (lf 9298276000423524368428) (lf 16711885013) (lf 16711885013)) (node (lf 140204310323415) (lf 1157536165915082788) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12684861595) (lf 981870486714081308) (lf 945840589646282774) (lf 12684861595)) (node (lf 8523341883) (lf 6863008536317934354460) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 8855337975369133785142) (lf 8523604059) (lf 8523604059)) (node (lf 1153060609606779068) (lf 1157559258746617938) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 128104984289445) (lf 1117005965339246659) (lf 7453286331179692605466) (lf 128104984289445)) (node (lf 1477229061658451976) (lf 9371765731446508404766) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 62129453998121) (lf 9372062999808240975958) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293463) (lf 909811792090447880) (lf 3293463) (lf 3293463))) (node (node (lf 1466419) (lf 7896026197850478526480) (lf 9224480012531250675748) (lf 1466419)) (node (lf 14027432081) (lf 9371765736944066543656) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991998988336) (lf 115459526115342) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3375425) (lf 1098955282677088268) (lf 3375425) (lf 3375425)))) (node (node (node (lf 936845490254913676) (lf 3342711) (lf 90167201529870) (lf 936845490254913676)) (node (lf 8254890043) (lf 7896107267041817853976) (lf 9003083080138081812562) (lf 8254890043)) (node (lf 67626072629275) (lf 9371783754641110941742) (lf 67626072629275) (lf 67626072629275)) (node (lf 113643749955258445950812216) (lf 111061479538726) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550798358) (lf 1116985074618228776) (lf 111055640772630) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 9371864809538799108124) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 8043681238323460374586) (lf 17114587295) (lf 17114587295)) (node (lf 140204310257855) (lf 137449758998636) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3020201997) (lf 5756068777307456864272) (lf 9076743924857162055706) (lf 3020201997)) (node (lf 129207314784459) (lf 9150485867354883948574) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052579047833768) (lf 88520081375240) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490077) (lf 1125990074983677960) (lf 3490077) (lf 3490077))) (node (node (lf 64325255864371) (lf 6862891440528599253016) (lf 1044950569250865190) (lf 64325255864371)) (node (lf 1744981) (lf 9371864816135868874792) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 10804838422) (lf 16577880275) (lf 16577880275)) (node (lf 3293515) (lf 738667307253137420) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 40134926082057) (lf 3539291) (lf 801717706734059532) (lf 40134926082057)) (node (lf 65424767508531) (lf 9297870665461944008728) (lf 8781560004074392862770) (lf 65424767508531)) (node (lf 65427317907539) (lf 9371729710346070769708) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905641205973) (lf 84664945745946) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 84628054252200188107210760) (lf 3383707) (lf 1107983372787269646) (lf 84628054252200188107210760)) (node (lf 1126004373065261210) (lf 6641539521041959993372) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029675162) (lf 9371909855430677545006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067032763) (lf 945853789087875122) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 24741763391493) (lf 1116988373153112110) (lf 1044950569250865174) (lf 24741763391493)) (node (lf 2105529) (lf 9150341752166807830558) (lf 2105529) (lf 2105529)) (node (lf 2105561) (lf 9150512912042392404040) (lf 2105561) (lf 2105561)) (node (lf 3260675) (lf 1044912086343319560) (lf 3260675) (lf 3260675))) (node (node (lf 4228243471) (lf 8855139796094808195088) (lf 1107975676205776932) (lf 4228243471)) (node (lf 990906280989769868) (lf 9372080983420424912926) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1648386740367253550) (lf 141303753916424) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3162411) (lf 1071967769371164680) (lf 3162411) (lf 3162411)))) (node (node (node (lf 112710479126669) (lf 3211625) (lf 1107962482066817036) (lf 112710479126669)) (node (lf 1107989974287311026) (lf 6420241640352802766872) (lf 8560235117180634153034) (lf 1107989974287311026)) (node (lf 8120901719) (lf 9371864818334892130348) (lf 8120901719) (lf 8120901719)) (node (lf 69826975031351) (lf 1071945232335880218) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981886983952629915) (lf 1080943082922860560) (lf 1071984262045827086) (lf 981886983952629915)) (node (lf 12685107357) (lf 7600815248872875294748) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 8043681235024925491252) (lf 14832853197) (lf 14832853197)) (node (lf 68727732019293) (lf 1071967772794011722) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 161631296618535) (lf 981894675969933379) (lf 9002749782979330211866) (lf 161631296618535)) (node (lf 14430101705) (lf 9297942726354516951070) (lf 14430101705) (lf 14430101705)) (node (lf 2007269) (lf 9372081008709192351820) (lf 2007269) (lf 2007269)) (node (lf 3244301) (lf 135247849177096) (lf 3244301) (lf 3244301))) (node (node (lf 3288670225) (lf 6420223621556246741008) (lf 8560235096289913225252) (lf 3288670225)) (node (lf 5436465169) (lf 7379508369780556333096) (lf 5436465169) (lf 5436465169)) (node (lf 9372026984762366017710) (lf 1157555955514064908) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3326259) (lf 1108016358136594440) (lf 3326259) (lf 3326259)))) (node (node (node (lf 44531361898509) (lf 3457393) (lf 909811792090447886) (lf 44531361898509)) (node (lf 12416639129) (lf 7379517368183718068248) (lf 9076897073632771997770) (lf 12416639129)) (node (lf 16711884953) (lf 6863008546213539004462) (lf 16711884953) (lf 16711884953)) (node (lf 9372063017957968363702) (lf 1044925284308811812) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14832345229) (lf 963857187447791646) (lf 1107970178647539734) (lf 14832345229)) (node (lf 4228243487) (lf 7379535384781250838556) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 9150512902146787754038) (lf 8523604047) (lf 8523604047)) (node (lf 69827243663455) (lf 141302814310504) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 127555161366692) (lf 1144030862041055299) (lf 8781451904489196240922) (lf 127555161366692)) (node (lf 1908937) (lf 7822257243650597011486) (lf 1908937) (lf 1908937)) (node (lf 1621357445551554600) (lf 9372063002007264231514) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473689) (lf 1071941381091704840) (lf 3473689) (lf 3473689))) (node (node (lf 168229171806259) (lf 9371783738148436525072) (lf 97863783039014) (lf 168229171806259)) (node (lf 1728595) (lf 7896044225443127574568) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 17247862798) (lf 132507192074417) (lf 132507192074417)) (node (lf 3506497) (lf 909804095509020684) (lf 3506497) (lf 3506497)))) (node (node (node (lf 14295670941) (lf 3449251) (lf 1125990074983677966) (lf 14295670941)) (node (lf 8254906427) (lf 9298059816646293913624) (lf 9224480037820018114642) (lf 8254906427)) (node (lf 121510733439179) (lf 7896107279136445759534) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456473) (lf 127550328455201) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 104464343359642) (lf 819749694678155308) (lf 130849265991702) (lf 104464343359642)) (node (lf 1056831) (lf 8855419025868775440412) (lf 1056831) (lf 1056831)) (node (lf 761945) (lf 9298077849736501100602) (lf 761945) (lf 761945)) (node (lf 9445881518900173848766) (lf 1157560360137310318) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 59926403915789) (lf 6420151563962208682000) (lf 9076843004048964386842) (lf 59926403915789)) (node (lf 128656686547147) (lf 8043708244528061857822) (lf 128656686547147) (lf 128656686547147)) (node (lf 16846250187) (lf 84664610144264) (lf 16846250187) (lf 16846250187)) (node (lf 3522847) (lf 127550328455176) (lf 3522847) (lf 3522847))) (node (node (lf 11363716799950966136882) (lf 8043483061248158040088) (lf 1108000964973576230) (lf 11363716799950966136882)) (node (lf 12544308438262711230546) (lf 7896161319033439420456) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16309182643) (lf 141300800765974) (lf 16309182643) (lf 16309182643)) (node (lf 3359055) (lf 8560027917512914272268) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 2483101701) (lf 3277139) (lf 9224110704167666089996) (lf 2483101701)) (node (lf 12685058227) (lf 6641539518842936737816) (lf 130849266565158) (lf 12685058227)) (node (lf 16443416787) (lf 9150566937645734903848) (lf 16443416787) (lf 16443416787)) (node (lf 66528305913909) (lf 17247862806) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116560313417880) (lf 3219847) (lf 7248068622) (lf 116560313417880)) (node (lf 8254873627) (lf 9371873814539030609944) (lf 8254873627) (lf 8254873627)) (node (lf 138003676356819) (lf 9298077843139431333934) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445854496202495295672) (lf 130849265991713) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1318945) (lf 1080958476085649452) (lf 945853783786012694) (lf 1318945)) (node (lf 1564861) (lf 6346436652957855711262) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 9371900854828492554298) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 1056881) (lf 1157562559563251828) (lf 1056881) (lf 1056881))) (node (node (lf 103365905588388) (lf 8855121781696298680336) (lf 9076870025646728658970) (lf 103365905588388)) (node (lf 59929625469003) (lf 8043744273325080887326) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792233005) (lf 10804838408) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326245) (lf 137447141064712) (lf 3326245) (lf 3326245)))) (node (node (node (lf 42332338626565) (lf 3473761) (lf 8560199054298754662412) (lf 42332338626565)) (node (lf 65424633258023) (lf 6715371531134182948888) (lf 8781596032871411892274) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 9371765739143089799212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664330421) (lf 801729254693158938) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50029859676187) (lf 3539327) (lf 1071967769371164686) (lf 50029859676187)) (node (lf 4094124077) (lf 7600770212876601507868) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 9298239972726016966702) (lf 6241869909) (lf 6241869909)) (node (lf 138005018534075) (lf 1071954578654478386) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1315079681179164676) (lf 927841584031490102) (lf 137447141638166) (lf 1315079681179164676)) (node (lf 614467) (lf 7379472335485979164702) (lf 614467) (lf 614467)) (node (lf 2900034) (lf 9372026963314640552008) (lf 2900034) (lf 2900034)) (node (lf 3350935) (lf 1476509704) (lf 3350935) (lf 3350935))) (node (node (lf 12752126127) (lf 6420178585559972954128) (lf 801730900873592868) (lf 12752126127)) (node (lf 14027448523) (lf 9150359772062875484200) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090799) (lf 725164211797442572) (lf 132507192090799) (lf 132507192090799)) (node (lf 3326251) (lf 115455969345544) (lf 3326251) (lf 3326251)))) (node (node (node (lf 112161729937549) (lf 3244397) (lf 97859890495502) (lf 112161729937549)) (node (lf 3825655861) (lf 6715398552731947221016) (lf 9224317903835385970762) (lf 3825655861)) (node (lf 5973286937) (lf 9298113870836938735660) (lf 5973286937) (lf 5973286937)) (node (lf 1684415537855774774) (lf 1157560354500165658) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 51129237069837) (lf 774702703288090648) (lf 1099009158747635726) (lf 51129237069837)) (node (lf 12684992669) (lf 9297933718055750565916) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 7379535399074901999670) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672658288700) (lf 1157562556744679498) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727112241189) (lf 1080976068271767619) (lf 945840589646381082) (lf 57727112241189)) (node (lf 1892553) (lf 7822230222052832739358) (lf 1892553) (lf 1892553)) (node (lf 1908967) (lf 9372062995410194464846) (lf 1908967) (lf 1908967)) (node (lf 3408145) (lf 97859890495496) (lf 3408145) (lf 3408145))) (node (node (lf 16174686383) (lf 7895981161854204739600) (lf 9224317882944665042980) (lf 16174686383)) (node (lf 7583965201) (lf 7379517376979811090472) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 88521021014030) (lf 1974385) (lf 1974385)) (node (lf 3506487) (lf 738667307118739468) (lf 3506487) (lf 3506487)))) (node (node (node (lf 82209907429036952849072140) (lf 3277173) (lf 1107970178647539726) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 9371765728147973521432) (lf 9003056058540317540434) (lf 12416524441)) (node (lf 52232909905995) (lf 9297978763947629002798) (lf 52232909905995) (lf 52232909905995)) (node (lf 2039929) (lf 1157559255659610148) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915351) (lf 774711499381112872) (lf 945846087204503574) (lf 52228882915351)) (node (lf 12819325087) (lf 8043618171436002656284) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 9150666024534118629430) (lf 17114587355) (lf 17114587355)) (node (lf 115457138711704186634616894) (lf 1157560359734657128) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 163831125229612) (lf 1144034160575987779) (lf 8560199061995336056858) (lf 163831125229612)) (node (lf 50033081294923) (lf 9297996769550045495326) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803241) (lf 10805583886) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277083) (lf 801730896981164040) (lf 3277083) (lf 3277083))) (node (node (lf 102266796671155) (lf 9372026932528314974224) (lf 945866977925742630) (lf 102266796671155)) (node (lf 1522266157846519874) (lf 7600959370658021179432) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445818464106941382832) (lf 135250735710222) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3424585) (lf 693631310979350540) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 22541129293829) (lf 3424597) (lf 1044912086343532556) (lf 22541129293829)) (node (lf 12416622757) (lf 7526983234382605828120) (lf 1108016358136594470) (lf 12416622757)) (node (lf 1777877) (lf 9298239969427482083368) (lf 1777877) (lf 1777877)) (node (lf 1675405039931916340) (lf 141303619682326) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 47832447049751) (lf 3342715) (lf 137447141064718) (lf 47832447049751)) (node (lf 105015911276699) (lf 9298140881439586730008) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003676356763) (lf 9298086850338686091310) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727731871803) (lf 134148203528225) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270353) (lf 819750794189783086) (lf 1125997771565187094) (lf 270353)) (node (lf 2105535) (lf 6862945487022662680606) (lf 2105535) (lf 2105535)) (node (lf 2105567) (lf 9298140900131284402234) (lf 2105567) (lf 2105567)) (node (lf 2105585) (lf 76967290437640) (lf 2105585) (lf 2105585))) (node (node (lf 846773498580074636) (lf 6346382602065745772560) (lf 801730896981180452) (lf 846773498580074636)) (node (lf 14027432139) (lf 9150566932148176764958) (lf 14027432139) (lf 14027432139)) (node (lf 1639378441399271468) (lf 115459526115336) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3260711) (lf 97863783038984) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42333143932933) (lf 3162467) (lf 8560235083095773691916) (lf 42333143932933)) (node (lf 65424633159703) (lf 7822176175558769311768) (lf 9076843017243103920178) (lf 65424633159703)) (node (lf 14967038163) (lf 9297996777246626889772) (lf 14967038163) (lf 14967038163)) (node (lf 9150688575524852891828) (lf 1157536165243994138) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1270064576834273307) (lf 783705504496336912) (lf 1044950569250865166) (lf 1270064576834273307)) (node (lf 4094074909) (lf 8855148809891132719132) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 7379517383576880857140) (lf 6241820749) (lf 6241820749)) (node (lf 9372081034555501002938) (lf 1157562555134066738) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 125906229502117) (lf 1144014369366499382) (lf 738675003834531866) (lf 125906229502117)) (node (lf 15369674953) (lf 6862972508620426952734) (lf 15369674953) (lf 15369674953)) (node (lf 1925351) (lf 9371900864724097204300) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 97859890429960) (lf 3482023) (lf 3482023))) (node (node (lf 130854635831471) (lf 7600770206279531741200) (lf 7748542328248197529636) (lf 130854635831471)) (node (lf 131406606491851) (lf 7379481348182792060968) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191861423) (lf 88520081588236) (lf 132507191861423) (lf 132507191861423)) (node (lf 3359023) (lf 1126015363751493640) (lf 3359023) (lf 3359023)))) (node (node (node (lf 43432789811215) (lf 3244399) (lf 7247937550) (lf 43432789811215)) (node (lf 3825639449) (lf 7895990173451506008088) (lf 9076843030437243453514) (lf 3825639449)) (node (lf 16711885015) (lf 9150666019036560490540) (lf 16711885015) (lf 16711885015)) (node (lf 140204444672183) (lf 141298250334244) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 85837127663781805736280076) (lf 1134990677303123992) (lf 84664945688598) (lf 85837127663781805736280076)) (node (lf 4228341815) (lf 8043564128240474112028) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 7822320307239519846454) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 141301337915474) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 57727112224777) (lf 963883575726948419) (lf 1098962979258679322) (lf 57727112224777)) (node (lf 1646665) (lf 8855256897381701435422) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9150666042126304673878) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 738675003700232200) (lf 3522833) (lf 3522833))) (node (node (lf 11879653521) (lf 6715398548333900709904) (lf 9076870031144286797860) (lf 11879653521)) (node (lf 14027448465) (lf 8043600163634562908200) (lf 14027448465) (lf 14027448465)) (node (lf 62129722695761) (lf 97867339808782) (lf 62129722695761) (lf 62129722695761)) (node (lf 3506491) (lf 945832893064790028) (lf 3506491) (lf 3506491)))) (node (node (node (lf 114359947894924) (lf 3252619) (lf 909817289648668686) (lf 114359947894924)) (node (lf 4094124083) (lf 7527172385566955733016) (lf 1098993765584830546) (lf 4094124083)) (node (lf 67626072694859) (lf 8855274920576303972398) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440295513) (lf 1157562554194542628) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 34636696838159) (lf 918826688061136936) (lf 1107975676205760534) (lf 34636696838159)) (node (lf 17114325175) (lf 9371783744745506291740) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 9372080996614564446262) (lf 14967038111) (lf 14967038111)) (node (lf 140204578889951) (lf 141303216980076) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 19998916654) (lf 1135043453861691459) (lf 945840591391571994) (lf 19998916654)) (node (lf 1486237360290619458) (lf 7822320294045380313118) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 9150666052579048063144) (lf 141303216980001) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391773) (lf 90167201529864) (lf 3391773) (lf 3391773))) (node (node (lf 133053390700723) (lf 6198808653873847435288) (lf 1098989367538040870) (lf 133053390700723)) (node (lf 133055269994707) (lf 9150485872852442087464) (lf 133055269994707) (lf 133055269994707)) (node (lf 16443662547) (lf 88521021014038) (lf 16443662547) (lf 16443662547)) (node (lf 3195211) (lf 8559982881516640485388) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 22541666230281) (lf 3539287) (lf 1107962482066243596) (lf 22541666230281)) (node (lf 9002857885867424759972) (lf 8043492068447412797464) (lf 7748542335944778924082) (lf 9002857885867424759972)) (node (lf 1761367) (lf 7600842279266732589100) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 141304022384662) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1252047979033116695) (lf 3506557) (lf 97863783038990) (lf 1252047979033116695)) (node (lf 855787295844221082) (lf 6198817663272125448220) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003407790235) (lf 9371900848231422787630) (lf 138003407790235) (lf 138003407790235)) (node (lf 1702429936633724986) (lf 137449758998566) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1319057) (lf 927837185984978990) (lf 1071967769371164694) (lf 1319057)) (node (lf 2105533) (lf 7895963155152276619294) (lf 2105533) (lf 2105533)) (node (lf 2105565) (lf 9298276008120105762874) (lf 2105565) (lf 2105565)) (node (lf 3219847) (lf 801717702841434120) (lf 3219847) (lf 3219847))) (node (node (lf 4228243495) (lf 7822122127965194256400) (lf 90167201546276) (lf 4228243495)) (node (lf 121509793849485) (lf 9298239963929923944478) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856700463) (lf 134151224066056) (lf 62129856700463) (lf 62129856700463)) (node (lf 3457321) (lf 945866977925742600) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9887797121270329483268) (lf 3309923) (lf 9224317869750525509644) (lf 9887797121270329483268)) (node (lf 135802505322675) (lf 9150341748868272947224) (lf 9224443991430813040690) (lf 135802505322675)) (node (lf 1777753) (lf 9150485875051465343020) (lf 1777753) (lf 1777753)) (node (lf 69827109511255) (lf 1157552657918656538) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073885339) (lf 954842291477438480) (lf 1108000964973576206) (lf 120409073885339)) (node (lf 8389107741) (lf 6420223628153316507676) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 9371783757939645825076) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 1157552661139882058) (lf 2072701) (lf 2072701))) (node (node (lf 125356406571173) (lf 1080966172667043898) (lf 8560027925209495666714) (lf 125356406571173)) (node (lf 15302492360) (lf 8043564129339985739806) (lf 15302492360) (lf 15302492360)) (node (lf 16443580645) (lf 9372026965513663807564) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 7247872008) (lf 3383707) (lf 3383707))) (node (node (lf 3288719377) (lf 9150296708473952649232) (lf 9002920925262728740900) (lf 3288719377)) (node (lf 5436465229) (lf 9150368779262130241576) (lf 5436465229) (lf 5436465229)) (node (lf 140203773452463) (lf 1157540562351046668) (lf 140203773452463) (lf 140203773452463)) (node (lf 3227955) (lf 1126027458379579400) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1216014783430770703) (lf 3375473) (lf 738675003700232206) (lf 1216014783430770703)) (node (lf 8120639513) (lf 7379508360984463310872) (lf 1126010965705195594) (lf 8120639513)) (node (lf 14564368537) (lf 7379508373079091216430) (lf 14564368537) (lf 14564368537)) (node (lf 140204310323383) (lf 945846092506480676) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14832345243) (lf 756691603313459230) (lf 1044919782924828694) (lf 14832345243)) (node (lf 4228309039) (lf 7896026204447548293148) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 9150485880549023481910) (lf 6376087583) (lf 6376087583)) (node (lf 1153060609204125884) (lf 1108000967859552338) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 128105521160357) (lf 1135020364117164099) (lf 7748434236359582302234) (lf 128105521160357)) (node (lf 12101532535098593320968) (lf 7379535385880762466334) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66527500509225) (lf 9298239996915272777818) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326231) (lf 945840589646282760) (lf 3326231) (lf 3326231))) (node (node (lf 32439284441139) (lf 9371765723749927010320) (lf 909824986230177830) (lf 32439284441139)) (node (lf 16174948553) (lf 7379535391378320605224) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991730552880) (lf 141301337702414) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3408193) (lf 693631310174011404) (lf 3408193) (lf 3408193)))) (node (node (node (lf 12147990681) (lf 3375481) (lf 1071946878649925646) (lf 12147990681)) (node (lf 67624059232283) (lf 8043681219631762702360) (lf 9076870056433054236754) (lf 67624059232283)) (node (lf 104576584825608357357961290) (lf 7527172397661583638574) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643749955258445145505848) (lf 141300800765990) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614550798350) (lf 1134999473396146216) (lf 115454224154646) (lf 86441664369572614550798350)) (node (lf 9371806279240076607646) (lf 8043708243428550230044) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9371950412022486253726) (lf 9150485882748046737466) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106334) (lf 141304022384748) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7315234853) (lf 5829855753602429288464) (lf 1044919783193903130) (lf 7315234853)) (node (lf 129207314800843) (lf 9298059819944828796958) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052578913616040) (lf 10804641800) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359007) (lf 97859890626568) (lf 3359007) (lf 3359007))) (node (node (lf 64325524299827) (lf 7379400274593406222360) (lf 115455969345574) (lf 64325524299827)) (node (lf 64327403610195) (lf 7822347321140702724136) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880243) (lf 17247289366) (lf 16577880243) (lf 16577880243)) (node (lf 3342667) (lf 6567779557548658819084) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 9740205152083120300036) (lf 3318163) (lf 8781451896792614846476) (lf 9740205152083120300036)) (node (lf 65424767508519) (lf 9371657641756916432920) (lf 9076707909254282559538) (lf 65424767508519)) (node (lf 52232641470487) (lf 7822230229749414133804) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905641205941) (lf 88521021112346) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10330573028833030774792) (lf 3408255) (lf 1125997771565187086) (lf 10330573028833030774792)) (node (lf 1126003273486450842) (lf 6715326497336932417564) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956933029609626) (lf 8855419035764380090414) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578857179) (lf 1157540564901183538) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 29139809902597) (lf 1135002771931029550) (lf 115455969345558) (lf 29139809902597)) (node (lf 1450145) (lf 9297915704756752678942) (lf 1450145) (lf 1450145)) (node (lf 1777825) (lf 9150539933640156676168) (lf 1777825) (lf 1777825)) (node (lf 3285391) (lf 76973061799944) (lf 3285391) (lf 3285391))) (node (node (lf 7449600047) (lf 9297861653864642740240) (lf 1125990074983694372) (lf 7449600047)) (node (lf 1695823) (lf 6420241649148895789096) (lf 1695823) (lf 1695823)) (node (lf 1648379043718479918) (lf 137449758998536) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3195179) (lf 1098989367538040840) (lf 3195179) (lf 3195179)))) (node (node (node (lf 112711552868493) (lf 3228009) (lf 1125976880844734476) (lf 112711552868493)) (node (lf 135252279746738) (lf 7379472332187444281368) (lf 945866979670638666) (lf 135252279746738)) (node (lf 5973401625) (lf 8855364991469339918380) (lf 5973401625) (lf 5973401625)) (node (lf 1684415537923154006) (lf 1157555956453589018) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 119859250954395) (lf 1116971880478695440) (lf 1108013059601661966) (lf 119859250954395)) (node (lf 16980091067) (lf 8043537106642709839900) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 9371864822732938641460) (lf 16980353243) (lf 16980353243)) (node (lf 68727732019261) (lf 1157555959674814538) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 161631833489447) (lf 1080973869248479299) (lf 9076536759274302636058) (lf 161631833489447)) (node (lf 15503843529) (lf 9371729702649489375262) (lf 15503843529) (lf 15503843529)) (node (lf 16443547813) (lf 9371927887421373104206) (lf 16443547813) (lf 16443547813)) (node (lf 3293453) (lf 137447140868104) (lf 3293453) (lf 3293453))) (node (node (lf 7583703081) (lf 6715371526736136437776) (lf 945846088949710884) (lf 7583703081)) (node (lf 7583965261) (lf 7600869298665473605672) (lf 7583965261) (lf 7583965261)) (node (lf 8855513644349823500462) (lf 1107974028415385612) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375413) (lf 1126034055449444360) (lf 3375413) (lf 3375413)))) (node (node (node (lf 26939175854089) (lf 3482023) (lf 945840589646282766) (lf 26939175854089)) (node (lf 16711622839) (lf 7600878297068635340824) (lf 9224471026222716846154) (lf 16711622839)) (node (lf 1794139) (lf 7600878309163263246382) (lf 1794139) (lf 1794139)) (node (lf 9372063017957968232630) (lf 1044925282161328164) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8117414157133615939724) (lf 1080950779504255006) (lf 1125984577425457174) (lf 8117414157133615939724)) (node (lf 8523341871) (lf 7527109337371195686940) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 9371900852629469298742) (lf 6375989279) (lf 6375989279)) (node (lf 69827243663423) (lf 1071984265468428392) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 127555698237604) (lf 1117010363385823299) (lf 9002812833374113513498) (lf 127555698237604)) (node (lf 15638143177) (lf 7896044219945569435678) (lf 15638143177) (lf 15638143177)) (node (lf 1621361843598065704) (lf 9298276037806919712880) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490073) (lf 1098962979258581000) (lf 3490073) (lf 3490073))) (node (node (lf 102816619602099) (lf 9371864802941729341456) (lf 1071954575231434790) (lf 102816619602099)) (node (lf 50033618231379) (lf 8043618178033072422952) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507191877809) (lf 130852689133582) (lf 132507191877809) (lf 132507191877809)) (node (lf 3522881) (lf 945832893064855564) (lf 3522881) (lf 3522881)))) (node (node (node (lf 12080873624) (lf 3473785) (lf 97859890626574) (lf 12080873624)) (node (lf 67624193450011) (lf 9371846792941266337816) (lf 1126027458379612264) (lf 67624193450011)) (node (lf 138003542139091) (lf 8043681231726390607918) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775456441) (lf 127554154201126) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 122056529404058) (lf 837764093187670060) (lf 134148203528214) (lf 122056529404058)) (node (lf 499761) (lf 9150566931048665137180) (lf 499761) (lf 499761)) (node (lf 761937) (lf 8043708259921224646714) (lf 761937) (lf 761937)) (node (lf 2105473) (lf 1126030759531855982) (lf 2105473) (lf 2105473))) (node (node (lf 90673421238059478307602444) (lf 6715299469142098378768) (lf 9224416956638909235226) (lf 90673421238059478307602444)) (node (lf 128657491853515) (lf 8855364983772758523934) (lf 128657491853515) (lf 128657491853515)) (node (lf 137454927306954) (lf 88521021014024) (lf 137454927306954) (lf 137454927306954)) (node (lf 3178789) (lf 7248068616) (lf 3178789) (lf 3178789))) (node (node (lf 11363716799950966136868) (lf 9371648634557661675544) (lf 1126015363751493670) (lf 11363716799950966136868)) (node (lf 1531287651155116117) (lf 8855392010868080934952) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 9224480056519836713138) (lf 115459526115350) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3457359) (lf 738667311950757900) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p35487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d4600080b10ece1c7c3f9836ea69f21bc444534d86ba0d329a5c209041a400a9a4c53f0a694d1e2fb8534884b141c2128821102722744095345913a1ff29a1c1e703de17dc2fd820923a94d063ce933f910a210a99ed2cf25a14cee3ce87131086163a99cc541257d4cde38988430b114cd610a8136a667003c0cc800126634c4c09e532f9062149a280c7c10f861cac39687d70ee20c1428080d0a65b1e3c3a9c8510ea5321e387870b0e1235242ca8d4298371c2c60d8c86a6570c84187857b03514bee2908323064200fc0384ba58e1e1c24190830f174a15e497d81a70b794b5e96b836e8e331c6400147278f260f9c393880aa65306640b75327a5da1e226a7c70f0e1a353a98bc7270f4d4bee2a58ba4a5ab1e94966c003256b1c8c39052a98e4e1e4a3a0c8870e814a6e97d814099cf1c3c38685550aae339a6a7c5550aae353a717c88710051fc643787f0974b1c2c3848317061e38bc5d286b10d5617ec14b47118e22000a62ec7a1024a1c6c3c147878e4e1e1a5d3d29902d12e9694d8c5d174e117c7178321061e2e9495481a90a6a17ec75483290e1a1c2418e830f0be617ec756823b0a4e066c41a93170e3e201c96a83e6a55338bc5d38c5d25362e9438587090a5a1ab413692a904da1504194929925692e963878321063a0c5c7698e9f0bf614d42a085391cb2056c0c38ecb1d9e051c0bb85c917494a6e5d38e2f0e161c24190830f0a621ab413681a925363b4c0cd92890f421c6c4198ecf0a8e4b347655325872a0cea94dce2f0e161c2429886ad0a2e143c5d3929b09354c8e19483e4a5674bb43ce529b865209b4294845f25364c4419483f51dde149c19d8833072a4aca94dc32904da4a6a954c32925324aa295bc003256e04a2990c5cf0ab14c7e19486050c06076c98383e4a63b207c404530d865218249884e1390a2201a62ecba7261a17b42f986a71c2638cc76c82271da60754187831d04760c840d78dd703460a0462e4cdd8e1e1c343848ced19ce164c66e52fd886a0d32709ce131c863c0c19482812601384e70981d5061e0c7411d92fca637066c0b552fd88be4bf438f9319906a0ca429352fd86521c3438587b9100e076497e83e4a62f0ca438687090336149c6348c65106a18dc38f880707cd4c5609d93138a4e1e2c4438830a6230f94987c8070e3e4bc2986c1d51c5e1c2c3848317061e4c2e14b86aca6130ca41f381dd260f202440f87baa60b068c0a04ba79c5e1c2c38485f909222e9c3564e13844e384a981c147027d4c0611392e18a4e4b840ee52ff8e120c7418782390cb94bf6303860919d54bee3c587170f6a077297cd28b0f694bde0ec92f58f6a1c5c3c5813e9c27089470952f3844e0772978c8350a4d4bbe3d992ed910a1dfa975d2e925c2149a974c1f903b51cee442873aa5cf102404252cb864e4b2a972c70d0e16102c31452e38a4e076c970c83525bf21443dc52dd86da4b5e00187f1258321bc38c4ba788be2e9c29492c125ae4b6296dd29902d94b66204833aa5af3afc193838325954b065d3826d25814b5631d92d38c7a32aa968c32706d94b0696088330e361e8494452c18a9a4b02966c5c925994b0618783210352149c193819b25814a8e386870b041618aa950d29d06dd306e387870b2542306a5d3c26d0a6a2e9c29c92a2a59f1e94964c81f0fe94a8e187832103524b240cd92890f421c6c41992cd0e1a4a8c2a992c31d6d4b36387891b0a4d4b2e94e836ca593066c94492c78f3e1c5c3c5813ca54724742934ba78a6a4b14777870d06420c7418b8efd0a8214f429c81871cca056c77c8ee102ee19a40a38ba6a53b4a9c3f84e2f8e161c24299857d253a1abc717832708be14cc9518e3b1dde066c963836f0fde1fd438b87230f161e9495482811d4a07bc10c8140a58f0e846ee52a39c5e0c9c22f830f064206a4299852f258e20cc38d87a10fe20db4965819b25924a8a965d2a102d54b1e9618e2ea58b1c3438492c4a5470c3c19081a9254606646f052a3a5464b1a964c70d0e12086432e8efd044e07bc75452c7864e1e7c3f7816b06da4a86387870b0b0a161c6534e2f8a2e143c24d830f064206a4299852f0a561c343848e2f1d7e3aec0cd92a125824b16218865aa5830c741878ec50a4e090496052a1906220cc38b871b0f161e840b7816b050205c40bb8e9b1caa07bc0998219028604ea60dcc1b0b02306294ec30f064206a42be85330a5e1c34384826d0d524a8432e929d1d7e3b140cd92890f421c6c419852725831c34384890f124218e448e529d84da0c5c1878297064e4a7496052c3864e149a960c26d0a563bbc29388330e361e840b692b502e24afe1048136a57b083431552bb824e4ae600192b78efe221438852b5a51205b4957c1771cc94aa69448eeea54309b4299852f04324a8495792a8a5430c741878241254205bc10c928ea543066c75f870d0e12196c218928708e24a82959cdbd0e3605ec958c7a102d94abe0cd8e3ea55b149c94b816ea55721bc3d052a9a51e05ba953c71b254b20cc29352a38e2e1e2c0a052a1864e1c3c385929d1dde149c419871b0f421fc40b6836d253f16142c38d56a53b0c9c94dd2892533149c94bc7a1252b21bc419529383364a46944928f82824a363cf928b910e1e2a944c19b02dd4a1e7699285833639ea1f0c32907c1) (ReplayFast.packedGroup 6 0x3fc17884f316ee2dac511805114592dde525805114e12dae1858a58951718e431e8a8a950f471c23891ba8e470a9412381d7060a1c8c0fd4a5594aa01445434a5f948e014452f4a5986ba0582522ca4500a229624fcc9f100a227e2593c115270a10dc28585130a3a115c22d845d08a203fc5888b7116de2dd4551870500ee2d0c30382510a02108c25784b116d62ddc165832501be0b340208b27055a4e660ff83050e471f0444987d688471c141ff880d0e56208c43c8507084619d2280c1c9038a2c9c9b282ad03fe1f0439587d7033a0c121b6c0e301460034007805f021e0014003836d0d121c8c122830906224e2c9cc8a0104c2096c5038a090a020a74421539986220c24133939b053a2c3a999c4590d0929ae05888050ecb21bc3b24723801a29ac0718011000a043c030800f06da1c8c500939906160c1c9d881590d12028c104829f26654e660068a6b018601fc9cc82b926654e6634480a3053a4cce1438a0a8e47030c9c2845708b64e640428b11060e0c2c3918163163f14e419c47238d12028c104829f050e2d5a1b6c0e3014600340078005000e0db439183092716030c9d0831d06320c44061826304ce09ac58e8b0b010a062c0988413082a400c30286d7163d1c8e0038005021e0184007800d00224ccc1b68a6b0e460c2c07193a9140228349d980c30102280c0b0832b0ad2283c50c858520214ece0068a6b01c6003c0038005021e0184008836d26661c8c9d48a01276604ac7fa53b3801a29ac0718007000a043c030800f00220db4999872327524ec6061807ea75f17ec0f753a981864e1421b845708b61174228808516222dc45b78b7509661c149d78b2705664ea29d7c30b060e04ac0c7472381c61c8a6d6c56b0d0d1c8e0619399140228349d7807f1b5a1c8c15c82132766282a391c0a327621c8a9d9c2811fed4ec614090089b5b01fc50180810412081c6d68dab064a0cac0e88a0f143216147ff53af80fe4eb60e482c102564eae6d68dab06494e660619385273210dc22b845b08ba11445938b7116de2dd415984b30e0a4ea6068876f0ee21cac3968823101e107c1fd4501855e1402736ce6d1cde0c929d3c115270a147419253a581a207fc3b893a390fa1f0a541c5f30a6929ae051811101fa028c53580a9150538be09582c1042d0db671780c301c6028c006800f00be043c002800706da0c24188938b052e210c9cd93a194024e7e130807ea7370aa4122826304ce09745858b0d0a03075c167850103f50db61b68e2f0186038c008800d001e016402180a327360c1c185830d273e020403f8415042d4e7e9c2850b08b603fc0ac8b10a7374e2c9cc8a01039205629ccc115270a147422b845b010a2c449c9c2c103920c921b6c0c300b20db40214a83861a03fc178850b09d213cc9c28a5100a22a0a9c5c11101f929ae18680ff05ce0bc428584f3270a2926535805114911c8e14b872301fa282c9c38b5690872c3c1338a0a8fdb1dd418287310fb91c8e088811514150db6061836d041e01fc13387138a8204d21b6c059018601141c1800f001a004405180e31c5e060c9c580a905524e4c0c0817100be0184087800500024e0410a812b27320b34187939d27361c0c25c935f01a21dbc3ba836d0e561cc43f687ef0fea216444b87130e2e1c8c364883b10861d443d2809102d6163412581a10abe175a9cec4c90dad4e6e51c938717e14e669cb80fd064a280428e9384a72f044408a8a00a72738bc9c9805901864e561ca8044a727003c00680110146038c061818327164ccc14091d6a7174e4c9c583090636083c07e807f04ce2c3a9c9c29726fe0c249c0812b16224e1c500538d85c60a5a9c5d381025628a49c38bd6a70301fc9c58084a6cb2cc49c38a049c5f4e0406180e3001a001c00093650a5a17dc2fd85fd271a47548e3842101260f9c7178750a71b082403f8085026a099c9c553838ece4dc642887a2a6cb4e0406180e3001a00049b2938300a24dc29c1c00d00b200049c1821901221d4438b879f0fde4e340b8816aa707016400081ef04da02c43b3871f0f461fcc9c1938d80960e0c1b6538384da4e0a9b2d3652666030c02c8045000e4e329b2d38101c600349b2821901221d4438b8763016209b49c7c20903d94e2e22b9384a7034e2c9c080510152030c9c75391841201fa9c7c059008601140b8838300024b3e1b592cf02d94e2e99980c300b24e2c02285fb072a47ca9c5d33301860164003804527164e361ca9190a717030c02c804302e202a4071800d26ca086404887510e2e1e7c0b653898bf614d29c3c11508b602829c2c11501414e0e0b88166a70302a499980c301c6003402c8007008601140b881670f3e1c5c3a880930122086420b845f072a4e0423893830bf617f48ff538387e607ac1049192a70346449b285f70bf617f49308421248d4dfe08882e701f94df62fd9366a6f71ae49ba53799c5e1e2a9bbc7f110094dd605886950ed2207c44653738a9614d29b8c36f26a21fbc136871703de1d4410c8090a6df099c050536d8a9214d29b5c78d26d321bc3a153678a8214d220fc41f0836141a9b2c20903d54d8e44e87c8a6c315e429a46eb8e021baa9afc70309720c1406887d726bb224c3b7535b8e0e175c9acc30510ba217c3ed53578e061c1c2c5535588120fc29a9c5f507e5)) (q (ReplayFast.packedGroup 6 0x29fc5348a5d0e020aa4064876d0ede1cdc39587c90fae0c14125821b14f60a2434486910d1a29dc53e861b097e1b4a4fcca0f13f128f6210822914c1283e229808093f30f2c29280bf09760202331c10f14be2ddc52a8a4913f21c0415480c90ede1cac3eb83050496198c2b5816308b208546d64663950a0144529436d86da29fa309c22d02220044006800f00be01840878005000e4e2c08285090a16143c27484ef09e613d451e80b3156e184c51d8a3314621c04252807d145d184e161832500b24e4c0e881c516ee198c309823903c2090430fc54d0cb5184e507856b1b5a011c342861f0c36184c1ca854d0d5e170c2bf85348cc707145248a550586297c5498a8b151e034c589865f8cbe14c43314b13a042089480b4a8f83de4d0c2f885fb0d221a343698a8e956f043c55b8a25147628a438080fd159a289a561c5f703d92ade5618701101e2adc53f4ac3821e2b0c0e28a45149203f452f8acd847207b42fb8240958703541924ab78ad636b434285eb0a9a19940f68238947b044408284f509de13a42878509099e08b4049800d001e018408780050f5628f44f78a3b146628c438084ad094a032c517876d0ede1cdc39588191046141c20f843d08f228dc34486910d1618845148a3905721b4a51ec7ab0222041427a84ef0a1e142c1168011001a016400280072726010c51e8701101e283c53f4a3d800e001402f800d0022024c11687ab147a4e2c088810509d202fa549c56b1b5a1a14309854d0cc929069d9876c947b044408284f509e613bc287850b099e043c02c82b9064a07240e2804316ee29544fc8a0f147a0acc064876d0ede1cdc395889b0fae290452f81df0471290616d8a8b0dd60c140d0824b14a528f651e80511481283e2b58dad0d0a1804309854d269608e4332480f8e021c1454947ed8e6a20b23d5c22d00fd1ea630c86d286db1c0452e8a5701fa29a2116c11101260044007805f00c2043c0028007045a0914184831904c6099c12e826b2716041427484ef09e613d43d4836d016601e43d587ed01fa2f3c5e684a517951fb65ee8bdf094a2f6a3d5cbc5178212945e1436d801e0db43d4c7010e0a30521b6c093001e017c0028007034e0db23b1c72d10f51d4606585638a0e1dbc449882286db043c1b68563055e03243b787710e561cb43eb87c3060a07ec1108bd505be2eb22b1cabd00a22ada1b6cbab00a22efa116c111270a10dc28585130a3a115c22d845d08a203fc08282cd05ce0bb417882f506da02d403b85630e2e08b438087051a5508b63a884a7045a32ec3918cd08ea332f43918cd28e2f347c65c8ccf0e0a1c8a2b1ccf70e0a33c46798cf5094b129c116436d859a0db45eb8bef178e2aec154870504960fee3f680c886db0214185836d159a2b740ac812b02ca2b0a1b6c30b060e0db4064876f0ee21cac3968823101e05640958215094a12cc1fd83ff0e2e158c0b286d71906180c6424563986a158c61b471799e633dc2b1c705083d12966198cf102ca31ea1b6c30b05520acc5098c28845b134450740fd859e1c8a049c10f00c2017c007800d0022038c1b680fd01460c249c58093015b283418c8309034e1ea4502409386220914051800704c6099c12e826b152e2c345858b1d00f22c54303844102fe0ab41528b07015a281c3b18b130e2e12bc3a88423012505fe38281ff0f821cac3eb8879060a08b433a40fd81c60034003810f00c2017c007801101460db459380fd140205fc50684a50ac60c2c1668a0d021e01449b282eb05e6282450f81610a9e15a42b58a191436164c125935a894b001c087806100be003c00680110146038c1b68b2701fa1eac0bf8a010616284c5018a0d054e1292509c12b02b1281e08984cb0082037a3d5c007021e018402f800f001a004405180e306da2c9c07e87ab140d283e21c83df0a0e0fec414c8230ff7224c40647ad8e6220a428347ab82fe038c0068007021e018402f800f0022028c1b68b2701fa28343d587ad059a0bac1798a09143e1c0439147ab800e043c030805f001e003400880a301c60db459380fd141a05fc252ca0b05ca1eb2151c2b50f5505fe071800d000e0014087806100be003c00880a306da2c9c07e89ed05460b0c0898a0d140201f450984a5140605fc19281c50f5b4d943d4c0510ac70d04508417f8e161c343878a1d1436286425882b50c0611042c183ff02fe203c43e87a8894b07249d6812b0082058c2b1833a8547038c0068007000a043c030805f001e0044051836d164e03f45038a0d140227b425282a306260b1c16580db140628743d58a0f06560cb450981370c12058c801856b0c651eae25a858702fe0e343d6882b0ff51296087805f001a038c1b68007000a0184007801101462c9c07e8a07275227b40898a0d14020c940e481d1038a280c50c9365055a1c1c0288a11276e4ec406f84a5098e132c2668a13141e2874304858702fe1b2c3d5885f11294ec608980dd27614ede38382ad099e13c42758a1f142a0b7c2ca93b701221d4438b876302ca02b29dbc2470c7a0c1437593b58faa4ece44e889aa7630f2c292845301054ea600386ff0e121c2c3868a1f143a286c158860504a207fc3e0872b0fae0c1416a82db015a02449d0c7632737221c3a840fd800e043c030805f001e003400880a301c60db4593811101fa) (ReplayFast.packedGroup 6 0x9741338263063a091422d8079094a0f2c0fd8423067a2f0c6028bfd18021c142208607094e0fea211c08f179e2eec5e58bd3094e11043038422894b0c64188824517f62efc5e48bf70e0a110430380fd02fe2f641568093174510de135825d04ce098c18c8311048a2c2c5868b1d0e0a03f403c8843162a1104303817f055a2c1c049ca4501a6062a03bc05901660044006800f00c20014003809300ee02d650080b514550db62fb8238859b14e419d40778226043c9c2938700ee01e421b850b0a26146c28e845d08a22c445de8be917de2fac026804f0c0e1c14128808f094a2ebc5f38423178e2fb425884af05d62fc45f282cb06e20c941d980c9038616e40698131048208e480185f10c3d024e02c811301660044006800f00be0184087800701260b34506804d01e2013c5258a71038a0db41618501064a0bac52e808f069229d2280c6ff0e161c3453e8a7b00fa1404539436d86da184a166c00700c2017c007800d002202cc02c809305991406220860309620fee283882907fd0b365148a088437141c37393b3104107ee08984c1147103563e081fe819710540414093821e4e149c3807700f210dc28585130a3611742288093009a03bc06581c5059a086c06a81fb048e094466b421b85d62b320fdc0d503f6086c3828d23011e335a166c2bd05ca4e9a10dc7230e2e0a9466b8607273107ee663808f19e50356657808f1975032e08780cb18f631f462b8c830c0e09443828423094a12bc63f8c7706e20324069839c819304b424d4093a70a114422e807900ee4e1c0618b7116de2c9c5a18b750c0e035412887050a0212949d38b73059a02dc5ab82a527310166059809300220034007805f021e001402c8245019207ec5158b111576098c13580ef177a28bc5f741fb848a0984133826914ae28344fb8a3314f5032602c82450166024c006800f00be043c00280070436032450089ef009a03bc0278a23145a07ec1fd82af144a0964513808f067a28c20fdc3cb063a0c6438087050e0e28ec51b8a350b7215942f340c9848a043c131825d04d60324077804f068207ea523c53b026929161888309052e28fe14e82218bf607aa0fdcbbf17f628bc55e40c9952e2c2c58e8b0d055e1c14064876f0ee21cac39687d70f860c1411081fa946703bc517c2af0e0a0fea3a8c051009e281210dc05904ce4e7a02cc0b301260044006800f00c2043c0028059043628ac5888abb270a03c421b845708ba2fa45f784b30e0a1d4210dc059016600340079387140202d6027821a80b302cc008800d016a01645178a0d009a292c0e280b905ca069a517ca2f00b202d40598011001a28ca51cc4e50a4928ce05c82e514110e3627289f9071928be05a80b3002200343098a088bd31c3c1eb85e89453071452c4a0994120d044074a0f8e1e17a2504c051009e4d924fcc4bb097a0cea1b6c2f305ca0bac1b648578be61972407ca11009a29323fcc7d706091ea6293929702d5016605a80b301260044006805f021e00140038059059a0c1c18787a9141a013452582f305ca0bac507836c8f532dac02c46638b92167a02cc0b5016600440068059141a01345258613838a069a02cc0b50166024c0068005000e016403f438d87960d6c292405980b202041c68da71b523f941098209064a3fa40e28fe70472089420fca09009a291a1c6c38d0c26386a1c6c38d083d184e095841f8656012a1c6c12b1c324e4a05ad38508ae116c05a830b163e0ce42a08162825b0fb41f785f9093d02d69c2845b08ae147428d8513022a02cc049801100b2001400380b5010a4e4c021812d038a032c05d8335045b0dc41ce412da70a115c042812d274d02d69c2845b08ae147408a8059016904b615c80b88197032c028804f1661032e5b6804d18f102d6042939300863f9409683388167024c006800f00be01840878005000e044411680b5048a0c249c58105099e13a427784f309ea032c059838d147628cc5188a290e020b54348841f04be096451b8a250c6e0a94373843da76a0c1220fca3b0e0228c42528a2f144e03f403e8a24871b0c64184826104b609a440781a7021e291452f80fd1491032e0888309020a13d427784e90a12133c18e8311021e4e7c4f78a3b146628c438084ad094a032c517876d0ede1cdc39588191046141c20f843d08f228dc344868b0f5228e205ac22d00220034007861305e202d45158a2300a2086e1a08a2c816b086c30982f505e20bb4173830f06160c1c166822d02220044006805f00c2043c00280070cc613cc07f80b5068229fc5348a4b14ba0db453b87010d22135406b838d0a4a10dc3fc8a7b0c72092c54786e711361cdc3ea8877060a19d415386011c5e28fa3fcc455089e29cc2528a74871b135438083cd079229e4537859509521ba444d87370ff2215c1c685d70b0a153c51f87ab8256058a331c61305e20c2c1168011001a29645bb421b8c260bd417882ed05ce0c3c166822d0222024c008800d001e017c08780050cc628ac4f78a3b1452289c5118701055201440648a2d0eda1dbc27983cb0e6e1cac3e487d7060a092c10d8a3705121164348868d0a4a28cc25f8a388cc7184c17a82ed05ce0c3c18382cd045a04440498011001a017c08780050f56283c33184f313f203fa331c2f505e20bb4173830f06160b343314a0f93ee))) (q (q (ReplayFast.packedGroup 6 0xd5c384870b1a7a1c3c69b803b0fcd07fe384870b1a7a1c3c69b81ff025630f42c182151de107fe38787091a6e0f1c0e0810f06ae008c08c870d1a761c2c69e86ff197e0ac412887e9150207fc3e087c30e561cb43a387d70ee2019c18288070e462bd2403c70d0e161c2419180d300f2017c0798b7b01d2390a3f4c70d0e1234ec22482510e1634f4158870f1a6e0f1c0e0810f06ae008c08c86ff0a1e0c8c18781ff0f821cac3a387590fae019c04d830501de04145bd435786420c5c0c583570e121c3c69b870b1a7a1f9e61e85831de215de29f933486af1c243868d3b0e1e34dc3f3855317ea1fa44ef870b1a7a18143018cbf1a5e04ac61e83570aed1fa62908323064201d23f3c70d0e1234ec3858d3d0e1e34dc3f38cbf10b61fa40958807187a2bd42c18ef100fa180c69747e98fd214ec1908317031604ca42dc7090fce085465f48078e121f9c65f870b1a7a1c3c69b852106460c840958c3d00ea0d5c4ef47e78fd214ec38687091a761c2c69e831d061e07c430287e71de210dc3158ea50bd63bcc3f5c7eb1d091f9e384870b1a7a1c3c69b8321062e1f9a3f5c23b044e03523f4c31706421c243878d370e1634f476e87e78b06062c61e479b8f72201c0ec863b07c51b2e41785268c671ab4775462d9df21c24190830f03523a440cd8c888aef01f457a45758e5e2172222c321062e061a1abc0c302e2160c014804b1b7106ee2bb85290ae903ce319852d0c5903ae3f3887d10b50356387870d0e161c2437f8cef19d233b45048cd9078611142a880d514ce043412b80eb184e06ec2c185d910b61cb43ad809f01e6008c38480d514ce282466c852106460c8400c89f681e71c243878ce9141233641e1870d19da15443858cef01d6309c2c186ff0376176442e872f104e1f6c42d872d0eb62164395876f14563bc43028cb101aa299c12b810d1452111403e809b01e62b6a075c7090e1e33a43868ced141233642a8870b19de0c8418b86cb0c0a32c40758cdb0b023b740c3870f0e1a04bc095857681d71c243868ced01aa299c12b810d14123364222870f19d20f0c07583570046010401f8adb13ae070450087470e921d2c395872d0e5e1dbc3ad87db104e03cc04e435781d61c243868ced0e1633bc36586051962035453382570e1e33a45048cd90aa211141e18321062e063c08c812b06ae2f543f581bf02a61cd43cd46cb8e121c3467680d514ce095c515870f19d2282466c8551088a0f0c3858cef0dfe3bc433c858110fe336c39787e906ae03ae38480d514ce282466c801925f6275a06aca290e121c3c674870d19da282466c8551088a1c2c67786ff06420c5c51686cb00f601e46588adb0562094433c80eb10f2063c395811901a91b2e51487090e1a33b438586cb19dd28b65158a290e121c3c674870d19da1c2c6778c270b063bc4365c605145903ae01187090e1e33a43868ced141233642a884450e1633bc37f86cb01d616044eb803f19b528b603d8cb094571054514c7090e1e33a43868ced141233642a8870b19de337c3018339163e14f47714a258a7a0cea504c7090e1e33a43858cef1412336c2c0850f06460c8418e8317061e0d1408293a71c0e33945aa808b14cd282650487090a420c8c190831d062e0c3c5128bd500e64e9c4eb801714cd2896386870b06420c745128a291de228ac2a7816306560cb410a8632945728941ae8edc94531c243868ced0e1633bc301832b19bd03ae385870919de0adc25c870f19d20f1c0e0810f0e1a33b437f83230cf221e443d872b0e5a1dbc3a48825019e019c28380a301d6017c5aa4a258e121c2c6778a290e1a33b437f832b19be180c22084b10ec2153c33c88790e5620341ff4a098e121c34676870f19d21c2c6778321063a28242a7855317aa36540b185830b0215046138cdb02560cac65886330c0a3662080c06b0e921cb43ad809e81e71c2c3848cef0dfe143c191830f09720adc28380cf060a03cc051810116a928266ca8a2914122892514c7090e1e33a43858cef0b06309c3868ced063a09541288bd500ee32c2512c7090e1a33b466f84410e1633bc301870f19d236542c08cdb0b06309c37f8321062e19e443d872d0e92364c97d8d9913ae14dc0e086330c522804298818f142704ac2b74a01804600fc4eb810f14012826384870f19d21c2c677832b19b616046ca4a01878e01aa4fbc07513ad1b2e15b84b90cf21b2c43c8843912622421fec3fd0ff621e2414c5ef25c9203e993813e8ec30c8418e81608ea31cd43b047238972034238bcf0705063aaa2e1c885105d17062e1852f0b8105fe2fc817e8c3f17ec14a81ee8c2714b40f74501864e0daa252ceef03363a1221bc53f0be24a8a211c3e7083f000c40388510e390fee2a485ba855b0a5405c4245a62605020fdc65d1de505fe38587090d5612545d240fd86420c3c0d340b5850202ce112929a815b05ac3d0871b10664b0a049c1710f5101de0e48a1280c3018415582a7158d018656082b515d9017e187850f02050166008800d001e017c03080070166016403b8093016a02b418c80f18612069a056c25b01261d4420f880f015a01340478a4b067a293a056c0ad01270c641888245021e098c133825d04d610dc078804f03f62ef45e38bef0e0a03f45eb807917d21104303817f055a024c5d041fb84d6) (ReplayFast.packedGroup 6 0x42c129809e8c2b185431185348bb31c1c0df85550bb129be0e5807094d3167c1b592c910a5297e63292d319352976946816887b70f6c0e9807294b30b2c36a4a5787a212f429245d78e0e175a369c627098a1b4a52ac70b04ca186c3414a53856e1b22504c5090a1a0e72500c44d09d60f2c292405382120edc029877d8a0e282407c469d82160aa405480cc896f03d423c8a010ef90c8e18a851906461a7436a40d1821e00ac25b80d0881717bc20583f08e97095c22485070e96026a525c5f30d592926387870d09ff151c17fc35d09fd06ee2a681ba84ab09540a941bb8bea4b12050c01d0e161c243868d65149634b42a883230a4214742878321063a0c3c03989eb0142041454a8b9d003235e46c9804d14921c3c38682ff0375292e1a0870b0e123524525877113d61c3c191850f061e04145ce804f1bc203f42e0474d90561d32525c70b0e120074190830f0b22165c524c1af1959019e0e083c700cd291620a8338947717ac29b8a398a8a14d251bc70f0e1a148428783b30a860d042b64a3582ee3982519c1771cb120a629e88288eeb20ac3ba4a2f8bd614d2516c53d0a690ad615a8b0315de02ac55a42b5856a2da40538d1093cf38fc2e48e36939b273414382811d5d1cd639a877c939b392c1418e2a9123154c12a93590bb121ee00e870d0e1234642a98be2856b02a40528b9281df0a1c0b640758a9616ea019c075134200cc4e64075805600b4564405f9d063b9c1138ea2803b1c243878321061e0c5c18e93a715221484191805f00ea279c00e80ef002e0ad460840ef8e121c3c29083210646017c03a80ef13cd0076384870f06420c3c18b831d274e2a44290832300be01d44f382b500391cde085847b10321cdc3b680cc8f2f0c5c187857d05391dbe2a083388ebf12e43adc10b01a11d6671b86691c8d1d262fb865c8e8f217c3cb473190fa1d6a395c7d9060913fe29c856c85ff1c3c3868321063a150c2b6853b02b10ad638787090e1a143c1918321063a0c3c082816102b22e642a3853b146615b46a88341011635140278dc481df1c3c384850f06460c3c1a08d451af204140278b9880bf1c24386870f1ac21d1c54882570892008c3858d63063a0c5c02f82ff056e0ac415a8b05198a314c0698a07007604bc4f383c10202005c03b8c1080bf1c24386870f1ac21d1c54882570892008c3858d630dfe0c8c39584ff097212c425a8b051a9a04bc069807d008200f46628c5313ce18140dc805f173203bc33c854f0202005c3b08c1082030434080472d8eb621f43a440ef821a21ec440872d0e621d243ec875f00ce0c14077809a8e571c2438787471522143c191830f020a2e64517872b011628cc6a8472b8e121c343878d610e8e2a4412b8449021a008c3858d630dfe145c2878dfd013628b43ac86010e561dbc4488a250d8e2c1434480d3093e37c423a8d58945f0e545174a338e1e1c24290832306420d241a28d4500e6349c4f38019009e35e2517c7090e1e143c1878323020a2e643a38a910e1a0c8418e8723145a022c6a8834906fa14ac2978345003a15b40b04a2d8e121c343878d610e8e2a4412b8449021a008c3858d631c1e026c30186050eb23534662872b00fa1dbc5128b049457068474647c5913a1f122b1c563019d28a6415875e944b0adc06847d78e6204343af809e8f371c3c384879b0aa21f5a3cdc70f0e121e6c6934a098eee20823a5c75b10fa2092397c72f0e95280639a881c8eef22743bb49f78f6a277e443886a93af0a14970494b8e1a1c2c38485eb0cb619743158417043207c41f1885da60e076242dc6ad1ded201e20f83e28e3b1c7400147eb863a0c3c11c462d8e1a1c2c31647e98a6618a23f3cea51de60c7418787ea8faf155c60847c18a7e04d23cdc55317e51dc62908323064201ca3a7d3a701011d1e190831d062e0c3c9d3401d8e1e1c340dd87091ac22a446088d270aae00746c94723882a289238fc321063a05621abc0d3093904be384870b1a7a04bc3878d3706ae160c2228c3c86af36540978e630e120c8418e83568c5b17c495e435782b23a140a28bf483ff1cd43a7412f8e121c3469d870b1a7a1c3c69b81ff17ea154c0978c3d0266160c29d8edc825f04bc10a8722825f1c8c097835702e207c438687091a761c3c69b81ff17ea154c0df82550046252c3858d3d0c5a180c69787471dba35ac35c86c31dd61dc43e08c890f8615e429a85fb0be617e47518ee71d9601f43cd8af50e3e4d7c3d1827902d11f0e190830f03511f0638687091a761c3c69b81ff17ea154c3e085791dc206846ec47c183221c343848d3b0e1e34dc0ff8bf50aa635ac39181bf04aa0d5c011870b1a7a16f4770819f00fa4d7c57a47718e161c2429785310d5a1c6e293826d10661c6c95847478e121c3469d870b1a7a18b43018d2f0e4604bc1ab870f1a6e07fc5fa81bf04aa008c190831d061e15bc2a185450352322425286c3041201f411d8af501aa042c16b935e8c5b1c8c097870d0e1234ec3878d3703fe2fd42a98ee30ade150c31647238e1a1c2469d870f1a6e07fc5fa85530e1634f465f81350c0a14fc29d8ee283ff0d5c384870d1a761c2c69e81ff0c0a180c65f8d2f025601f402441ff86ae008c08c870d0e1234ec3858d3d03fe277c3918af5009212e415b812b197e094408593a48e47)) (q (ReplayFast.packedGroup 6 0x65e193819707ca05dc3d443e5864e39447298527106e20cc40f886f0fea20243d0816b02de05cc0bc877f0456087c18287d50fbe22743f087c9105a0a2423883e707ca4b4420e8419095e0e14283477f864e09120cbc327032e06645f481770a4e20c441b8833105e221c40f886f110a1e2c41e886b0fea20243d0877f02da2fb410f8139024a048c0039095054a0c9c3f183e708ce11c414487d10f921f8444e88a70f7e07f4334855b0c7e1c1c37447e3864e107420c863b0abe156c1e183550fc622743fe87c9074a0a24238836e97db0664981909497d30664836489b8db2117c23386b50dd209b444d816d113a05e41dbc7d5060909361268be9076d2fae0a3931497d30c9c1138ab697cf0c143f087de97cb089c0a38b30876f089c19383b704892f8e0ee816f17b34dc43dc43b7833241d2126c227064e2f6412685271062221c3c583b70282066483843b7864e149c41888870f16089c98083b717bb05940a043b7864e4c0413682270a4e20cc43787a117b205ac0cc83b720ed2f6e07080c0876f0c9c293883310de1e840b58191108e20c4443886b0f1615e41db845f0e521b643238641084219a409f85530b161adc35985ed21d91ca62bc86b10d6a1adc298858b0b8e16f21dbc199064e149c41b881f10121fd43908831110e1e2c1f392d106de10741db8389074a1ff444e8729027e000c0a5800a849b089c5ec91bd044e2f641938527260220c441b883504da09bc13c8281110e207c42891370f161c8440487b903b205041938193027e07c472d8e5f049a000c18287d910fa1e540a980051ffa034c04280bf07ea117c1f24bd9864e2ade2938831106e20d4443881f10a21e2c39087b9027e076408f800291130c9c96883e707ca0e1c20c83fe909f149c97088371066207c437880911122adc1f341b18a4e4a5442741ab83560c2c0d84bd197a23a323d7c89d0f5d2f5e20b8b6a97ab1b6c5d64a4b8e161c245254bd38d723b8a5e8cea9044e3bf25e7c6db00392f2e3858709092e17cc3554bb184da4a6a3cdc1f902451d1640f8744867f0cfc3cd417f86420c740bf854702c12e865d08e989687086413681ee963b19a4322488b8e1e2c7444585570aa6346a445c70f0e1a35042aa8d1c867f0cfc540487189260e0241ccc5f0e1a1c24648863919191e4e385870909221aaa1a5c85110e10d1e428888a867f18f45a1417f82fe152c515834b061e0c840d7854d0a8e14bc5e5833f0c661e4c773883907423b141c08bb7068d1e4e2a3854d02fe0c3c190854b035e0d2c5158bcb067e1e4c319c70d0e123a0c74a883917a618ca1a3cbcb02fe152c515830f064206bc2a68547179e1e4c1a38ee690731c3c3868bb1191a154c6454793867e2f2c0bf854b14560d2c20b830f064206bc3848a5f04324c143c987d310722f445e989210a4d2f4e387870d0c6e164c6524bd18e1a1c24648863719192f3e38687091d063a5474c86db0c670074655855317710cfe5e5817f0a9628ac1a58417061e0c840d7854d0a8e14c4297870b0e120e7c19f8b751d063b9c52f821902821e4c3c587d3110e21543cf85a326521b6c1368632979705fc2a58a2b061e0c840d785471dc20d1e1a38b7486970c842a3831d02c20d2a5dbc49717490d2e0bf854b14560d2c18783210a9606bc2a685470a6214bc3858709063a32745b88e831dc23b9c36d8a5f1dd62edc11d4b758e1a2dd258ec70f0e1a2c725e4c4970d552ede356829517492ebe94c932896eb2dd45bb8bb70aa22eba515c19914552a063868a8117912b6e0bb816c95031c345408d4f15b52f265408d230aa62faa2e1c5270b861dfa5e3c70d0e1200746ae855318152f162398d1097871c3c385801d1aae1a346854bc18c062ffa5dfc6b9177b149c34a934f10652eee437884e976b22143bf81249767117c5d6c697254e22225bac70f0e1a2dd25d5c1411747000c95a879097433abc1128e16962b1b6c437884f0b452c162938003256a20da57acd47191a16546a0417f8a9a05fa540c70f162905fe38485310a5e1c2c58286ab08be1ab4136831d061e37346f48ba502fe125c14a8dd71502152c11d8dd11bc2089c9848af50c6e337254ac70f0e1a1c2c54a4b159806353c690479b8e1a1c2400e879b162a15546954b7b865209125b8c70f0e1a2dc25bbc5530aaa320a5bacca5176a155c6404b7199362ecc2a98c9896df29ec38787091a0216546814b6d84324b823d3c7a70d2e1f4c4474b6ba61e0f9a5a1c70f0e1a2d0c6738cd50aa6335a5a1c70f0e1a2f445e98551178d2cc6989813e960b15345824b2798de1a346534b1d97f22fec2a88be6962b1c34384879b18292c4e11292e0960b152c5824b118db6168a52fc70d0e12297c58886390c6e3182588c7090e1a297c06a863b19392c2e96a816e909b221c4264b059bda37846f486db15e92c0e0cd8dcc95eb00742a38dd90b92377256dc55118092af678188291db12aee41c8526956f18f434b4a959abe303c2ab8d2495271a4434780a0952314a419b4a8f8d7219a468b4a8b8e120284651868f18e927462c989d1009e2ce2542cc190b26305a540c5210a1e152c1d94a7f985a1a346254a7da67a05b253dc5990b2e007253cce3f050e3c0253bc327253929d60278051166d29ce6998d310b0630e23a1c0e300ae000c960874294e3) (q (ReplayFast.packedGroup 6 0x1e743d1933f25be163c2e9c60903b50e160b8817b026e403c10780d3270e02021aac5ed26910b5e1c4850084f309bc13c826d240615e47408e7d0d12076416b86430db21ba435a86b1114a229c2f686b7240a07d41fb8be70f5a05cc2e9858a85af07c41fa86670c0e4814126c5ed0a7e18ba0a8c7bd0fed05361948151029a481c8ee85790bf64cbc29389df263a07cc428914b04630a5430f81b5843208720a6c151065205dc1268219265e149c95286cb104e277c964931d255620b4976882502d605b49ab819105ae0534428823103fa09b40c886890e5206d436c863e83fb477c30f914c836b2144334867103fa06d2180ce710c3e38720dac671024606d41f3846706a907f615282890f9a4e8c0fe4231a3b6187c8a4414d84da086420c8421083a18ec3f2814d275e477a0a6c4170fc60e7c435836f0a02048c23083df07060e140a6860f0e421eb43e38230849b05dc0a88329265e149c95289df263a4aac416816b02da0644136886506021914334824d23be48342fd87d9841a07b2394c5790a961ca41b5c5c508be0e7c1b74301884243f42bc841d0842106420b817706524a94955816b02da0b440c8882d26ae1b2c41292ed0a4e4b2499789df104e1a244358123036a053487985fb06aa1f64320836b073e0c0444d836e86ab0d542a982ab0b1521ae13681f121e6219e2fd81ec90cb0ca490187e50499217e0f881ec90a311c41f3466fa5920dba0a8c151240e19bc11490fa908f034c042466f86524bc496f8527263a4cbc4ef857925c2076413681f9241217b40f9821d8c8e0f9c36c845f0d6907ce21090fa82a30ca40bb87a903e60874111822902ee0ca40c8932f0a4e4a94365882713be4b2498e92ab105a4bb4412816d26ae09b40eb826f024604a40da800702a2211c1f3845f08ce19bc1aa863e8cdf4d5c34486d90dd21ca44538e8717cd0d569ab85530cd219bc1aa858c908f106420e863b21fa0dae20b87e3073e0daa0f9c177065207cc3d4472786521c9a25bc109096d06fe0df8890907b0c9c534474b8b322742086c10d0e9520ee194894a906f042c9af4835888629c2415c327259d207e3818a529037042c51247e18e1a36b233cc7050cf119de3828676819f042c06740cd82160332373c7010dcd1ba638086e88dc71c0437146e58e021b9233ac7050ce91b1638186c480d7043c035409f821a027a04dc10d01350276086809c8d8f1c0c36346c98e061b221b4c32706d10dbe193836e8bab1c1c2ea400b8fc2002a3e9c82b10351dee415877a80071f4c00147bd8fa61ef23b5c7d30ed51d5e3e987568ed3207c3b44755903e1d5239fc81f0e7d1ce640f87388fff217c3ff481590fa20523e5c8930f95206644e881890672144433476790a21d9a416c86f108d1cf6437873c904f221c41e4825910a2192411c8851075149e41b85268a0f20b42834821904e141a3eec8250a0d1f6e41185068e67208428343058fba0c12392c7db0609002e399800a80071c9400147158e2a000a1f1c32907c50f9e19483e681eb042407a40f7821203da034c10f00d103e608480f8906315f45e545d987861762369c70b0da520be3869332901b1c2c52c4809822e29ba033c10f00cd1a76256869c80ef098403b47fd8e164e723fac2611c5d1fb653d8c8680df045c037406d822e01b2039c11700e501c608b807081bf044c06f4105822204122f3c70f0bcd179638785e48bc71c3c2f145e18e1e178236bc70b0dad1a1e38686868dfb1c2437e46858e1a1a12341c70d0d051a06386868081ff044407f41038222040a37dc7090df51be638486f88def1c2437b46d58e161b52368c70b0da11b3e38586ce87b7045c1ed42c7858e281a3f1c5790fb10dae193836f06d60f7c30783548fb3152c2df834d0b8e0d3c2ac41519cfa3a040a883050fb21e5643e87948fab07745ec816c8f731adc3594355870e1f520f9c19102ee0c9c29392e1106220dc419883504da09bc13c8887103e21bc428886b1012211c3dc81d903e607e43f1824d06aa1f9621090f88fc70c9c293883510a21ee40ec81f1106e207c4048831110e21ac970826d241a17b43f183e30c8e19141f383f50db2199c22f862f0a561ad23f1c42121f90d561938527106621bc4238837103e20243fa8831110e21ac136819102ee15e4126841d083210841aa845f08c21ca436c86410e0a41140ca854b0faa16341b587df8b8e0e7c2df47d587060e1439087d1860a141c3f687de8e431c8c7474355864e149c41b881f10121fd43908831110e20f40c892d106de22241c2839f101a000c4498007023e1f941aa855d0b8e1e862a585be8f170c9c8c9918f232e149c41b8833103e21bc40487a10f1605bc0b5826d050205ec8978ff507ca0f9c22f87c981a602fa3c5d199095f12bc11490e0895f06441938527106621bc4238837103e2024418888710d64b841368165049a0f9621090e0832f065c1f292172432468419485271062221c3c59303045e44121f2c22707ca12bc5bd923f247a05dc0a38beb027600043dfcbb50f1112be1f2822716f646ba1f2c22707ca12bc91f923d02ee051c5f28001101e0492257c22706522ada1f2c19920dd093632383e70db2117c3944197864e09340cb922d234e051c9988199212d065e1938197234605dc293883310de1e840b581992125) (ReplayFast.packedGroup 6 0x4aac0b5816f02e605e40cb854706ba0d34821839f17b9065e20e8419182e1c1c2e485cb0b0a396c0cb92d0982f167431e8140982b302c193932f2516304683b887321d521960a28864981705dc19392a5255605ac0cd81990a4e087c79c4053815a014c8cc832720d643847b283a103424cbc2938741259a016402a405382ee0c9c605842100a6149c952821f25563cb4607c1a102d5014e19380531f020d740038b1f0e3a0fd470983e298170c9c87e9045180b06843d444af87920cda1f2c5010b2e163210fc0072599065e230821f028102b60cb85430af22ff40568c05095e0c9c99783e5251641b4871887383321f7e1178140895f15e43ef43e5844e21ca056c1970a8615e45fe8c05231e0f948708229095e2f8c1368281225e02b40bd8ff50f92034c22f80b907ce0384401939b012d12be2bc81970a862ff460284af231d30162bc81770fbf14e42a183270a4e4a9496492ab105a1f7c1c18c0386ba0cda5ffc22f04892fee1138be297bb0c9c29392c906de11c45fd477b8ef60c12439d32f25c24a2c5ee46718ce221ca5fec5fb0efd2fee193932f0a4e1d0494592c900ae05041b782d9044e08bc233828901ea1dec3e74bf983320502115d28f02d5087e115821f0fa11ffe3ff882097ef0d9c1f34bf587062fce1fa833a97e314e458f83370896130c2924be58ae215b4134889b889e1a0a3bfc5390a6906d60fc81d8832f15e42c883dd06ca1a240298197036a17ec193932f254a1b2c94592ab25da2f945f88bed064e4a949558527263a4cbc4ef939b0af21644344822f012e025444d877e97e310845f6d0431e8606640a59330836b2fb40da4bef869e08c61fa8338836b17ec193932f0a4e4a944ef931d255621440da8231226d06d62fd817702da09b40da81ee9137191c32283e702120b8412b81930e02226a5f6c32708422fae874904d1e9606645f4c14526612f960a381772606048c0b6821903e209b40f447b982f60e243dc845f25a12f2e0cc816a8f7305b42c7826d0f712dee98e92c906a129c62a0817114e22ade0a1813294e30e0c2c28337069e1572537c6690c1d29a63388526944b4b343dd81d8851b0a345124a598a8204da529c3d500e528961498324940f1bc42dd487990f2210c36349d1904a1eca4a5c39b06752276176810491270654182489180b600da444c17710dd221e0f8862e90df053c432c0070249217e38c871125564bb40b6812904da217a39fc73f0f491f7e0b585010b1a06443ef485d85921b5a3f1c85d07c509e602d80050e321cf401b41fd83f20764977812883e70024092414d8bda28b2029c14d04f2014c903919703e607f23e3c28111090e1e3348385a65e088e4ef864483fb0ca498783e3044607f4280839f06524cbc41389df07ea15e42a5821d10de4822111c3830652149c98e8890843b15e42a5835483fb0ca494e405384f20ca429392c9263a08740fe8053044645341a8c47125a24c8c126c3831111088e1948527263a15e41118851228617ec12643018576062a126c54126e5088e19486cb104a149c964932f104e108411192d108e2433a111c5790a960d44443405383fa0ca495292ab0a4e4c74964876904463a2c8a6847105022144968836f016205bc20c8421083a014a111c1fd0652149c98e932f13be209c126885107c60f9c233846107ea388470e85790d12152c1aa914f0cd20fdc322863f04461dbc374834f114a4c843d6424d8af20ca436588250a4e4b2499788270842152c1aa90cf21fe11c4334838525a1014e1c382dd00a507f6194932f13be028c3e38301049a477c0fe87210432082c32286692419093618087c706524bc496f8527263a4cbc4ef83e307ea43f411481d90c8a07c43338669049a48321dcc7ad11490d46334838486031f1c432857901460ca4293931d25924cbc4ef88270d12152c1aa889325a214042338461073e227433486450c7e1f8c10c870105b61ba41dc861f060222943d683511eed22768f085fb0461224e1c1889187c622261fa87cc910f0d549be91e090cb0ca497892df254a20b4293931d25924cbc4ef882707c60f9c22f8864910b076c0b6887d83e221ae0b8813690cb0fd42bc854b06aa2194280839f10d608a487f886f8cd21f8c1a7876e90d715e40ee864704da1b6435885bb0d6e171c2c4486587061f323f2c0d300911f8e31f85590db2171c2dd47cd8a820cea3e3c42121fa108419486cb104a149c964932f104e15e43e3854b06aa43cc87f87210cd20e140f8860f07be4b423e3c5790842105c19492f125be1b2c41292a52556149c964932f104e1f1c0ee816f0c7606442a587e306aa0e7c87f83850a011f1e2bc842106521b2c412852725924cbc4ef882704da152c1aa90ff0cd21f1c1c2c3830a820cec19b83f5069e0e123e3d2d108be0f7c305860f0d6e075c35886d90c811e2e0bd83890b1d0e1630585810ab108761948527263a4cbc4ef814d07ba46643c5821d225e0f94428421d8bf615e414a861f04320f9410e4279829a0ca48ca827923b6082439091490fca0e12390c5fb052a07b2338d31d07c50e16987885084f305348ca920124061f942bc83290a960d54902932f0a4e4a9497889df263a20b496f83e307ce21441fc845f08ce45241c28279045243e2321c80107490e161fa85410ede0cec1c1838502da))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac1f184211e153d0e0f88eaf03f239bc09a8143027e3a6273ec5210a1e0ecc73e438584520e12747c31d061e06ec11e4e8b86420c7418b830f1dee05dc7364e8788120ce2740c6db1df139f63e18af4983b1f0c60e4c7798ee163a738c8250d95397e09581869cb7051c09e4a95869e1c343858a950aaa15446094e5990f606ec24c4d619ac2076a729d3270279394609e8d5ba552210266ac21903e207aa604c6ad0d560a5424d4be1828633520cbc1970a0121ee5f0887b15262f1a5d4c70f0e162ea42a98c5097c31c3c386870b18122a4c3458d151a2e154c5f04c098e162f0c6ad855318121a345ef4d5b8e1a1c2c6ad868d1a19392e19492a490630c5c1878a4b10620a5a719c6690c7d1e4e2fc87929c5f038c02b4e2b82fe1c3c38483ad0b751e9e3d3816e9c430d1c3d14e1d873e35945884e1b88be124c5ea82871c85383e30492b69c0705fc29a4df1834604f262cc70d0e1631626ebc19b0279374695587f102de29ec1b74a2b945637826e2c66f02dd2c9e387870b164d36e642187da9b6f15d43b9466f8cde1e9241dc62907ea20ea57acc1d0e1e1c343848af49b5b0ca46d4c19b0489366673d8d95833605026c9c46f07cd36262378b6a992b164c6534c938c820d2c9784c6fa70a020a5dcca490e1a1c24655801d06420c742a9816117712d3e74c8f0b044e3aba531ca6301162d3a635cc6b0e1e1c246378c7498b3324c64a860518b135ae76c86db1db535960d08de498df164c6374d639dd61b6c7734d61a60e4c8a4dec05b1379357699788270abd310e5d1813e960706845814a858e1e1c2454247a983361ea261fc731013d1f5e3eb8304983b29ec387870d0e1232942c98caa950b30fc5428c1c987f29ec3878709187e1654621488b96ea29ec4454d5982ea2aec3c381f29aa335446c981471b1135460a2814f1d05353e2dc86fc9a9b097c3424303821e20843ee872f0e6201a4181809e8587037c16180829a9312ec24f4d4788a6112c1a64d458a7a10346a0c35b067134f62e48c770b1934ee1d081a1197534de2fc849507e134ce334855a99770c9c95292ab0fe22eec65d4d3183da07ac136821925212fee1408bfa9a5f380c7008324998b17b46624ce9833633a2696c19b266134ae36388430ff1349e21083e29a4b2eec3f892ab0742068465dccbb02d5348e96a816c812706640494d218ad618ba68fc227027d3476117813e8f9f0a2423c87d30f9d346e2a08171026e07c41c185870f9a0fd43084d03892a30da55bc171156d34060e4818a99ef08a40ee4cf38d6a1ab425f8c9a99e336dc6da832499df38cc718832499db4b540b54ce9844e04ea673c22703b1337e334860c99bb05ac0b8813319b3050c09e409399b2024a66dc3d3141d33660a183272661024e19380930265335e0e685e499ab07c409a4cd38c8a33461a5878e999f1b0c25587d0887b10f43744cc784c20582662c20b03d532fe22f9322997b2dec0fec7a50f761f1a01bc17b006d014e02981fd064e4a9499792ab0fe22eec9458cbd02d632ec1d0906b0fbe410a65ec19b034241aa0cbc1970fed32ee28085850b3d32e698b885487cb0d3c605405383fa014c1938177254a4aac3f8882d02d6066c0d083e50706420c6e68dcb0b8532c620483ee995f3d441408f76995b4b7c38e4c9d8bf20fc41f7842918fd0afe35a86ab057e1b5a64dc2c50dad326612f8682991717e41f74c11843e1e12121c16d17b2076a11fc243061208fa5ffc28125e52fae0a193308f7302ac02b41fd83fa2fac3dc4bed880e0ce25f5cbff0bf20c9c997928b18220c9c5f6932f251615e45f54beda65e4a2c5f6822f027e05040a581991e552fae2a5877f17d621cc8394c89829604fa5ffc053064e41c4873819917fd300e29c8c028f7307f43dc9198990f10141f847b98af2014c8c985f91c9a393c19392a525561fc441687b91fea10241f785c307e210a41cc8c7e8b8717e420483ef07e20cd4214835918fd07f60fe85c318f70d74394c409163d170e0bb83270b864a9499786cb25564a2c976816b10ca06647938c7b1e69170e19385c3064e321c94c8728990f480c4448f808e5305dc0b5819102da09b42fc83270af2152c0a68c8711124a949978f830fe220b44ef86690e521b64204863f082e0fba643cf7d240a001c09481f103f207b48ed41fd80a605dc1938c890a8e07f495286cb25564bb4643816a83fb47e487b8f7b0af22ff40a6800723b247ec11481fc991305dc19392a50d964aac976816b18ae321e0cc88651e653216134868299074b441c1833a990317e49b04c7f88fe121c2924c7d8d661b5c18386fc98f708bc9814c798b1631de99f86ca98af47d44448f7a98a7102419a4c3d880e0fba61bc5f907e530d61938b0494ef29dc2804c3387a61792614c2950f91309e1e685e4983307c40794c17a6ee4c8a60ac5790299302e2e4855c97ef02ec08980d90a492f762f685370a691ac63a287a482e708a40da40ad87ea4c8a029c0ad00a6302c0b98c14832f4c5c0b5417382e6066c193932f0a4e4a9442689df25924aac416816f04da065c28092d10742117c35885930c8e08bc82146b18b12167435b86d90d5f1ac429986ae832f066c19392a5255605ac293931d265e21342c28bf70b3d05ce3448421082e066c193932f0a4e4a94945884d2592) (ReplayFast.packedGroup 6 0x3b3c3098d891ded184e76781790a5a14ac38587090d561ab4604845f04da4c24752444582f23aec296852b0e161c2435586ad08be09b46e8419fa5e24b7c0ec411b8a823bbc73281770a72046c77e8e65033e3c0477081791d7e0c9c28b850f0e3639620cfc7090a5a3bbc0bc8ebf064e14ac38586ad04da31aa08dc5391dc23bbc387870d06420c5c2a0853d1df219a40cf811b0b0e16040c38c4e823705e475f85391dc20c9c2a08e650d96209429e8ef90cd21c343858c1319be046c2228c54833f14e47708eef0a8214f477c86690e1a1c2c0cf832d0c263c0435c8a951a51184e777817900a63afa0cfc5391dc214f477c86690a823bbc387870d0e160c8418b8d391a6a160c0c38c3a82f305e418b83210a82061a0bcc75b02f214ac7158eef033e0ca4387870d0e16184c62a8c4f0b0230ec2a0853d072a0cc47328ef91b7a31140048e0e8c2714ac71581790c2614e47704613833e14ac71581790c261d6c19485410a7a3be4534854f06420c74301815b17511d6e0bc852b1c563bbc0bb85411cc9184e0bc852b1c56067c296817f0e1a1c2420b865b1dfa10847054357946a3b720fdcbd71de5067e309852b02f238ac76941798c2607ec0bc819f0eb60d5c35c8bd31da90d5e3ad819f03f6184c1ab85c91d9614ec519435782f21d6c3098689014235ac422819f02e207ec29585170a1e0c8418e8317061e16241c1817b19e20dfc1ab804897a714fc519475b833e05e40fd852b06521d6c2e48bd3254a20b45dd934f0b120e0c1bf837d073e117c2cf81650d292f4e0bc81fb0eb6172400e86db033e1ae45e98f030a7e2f5e0bb8e6897a7172400e868b14811d6e29c875a90b70284387870b192a323a3adc179065207ec296817f0e1a1c243ad8601083a1b6c773865d04323a0c55d92a9260a37623adc19f03f63b8c29f8a34833f05e40fd875b0c2607ec0bc885b033e211429c8ecb0b92162c35c853d1da92116309884525161c340bf87090a5a197410c8d9890b7067c0bc81fb10b62904345858f105a392a520c52d02fe1c24386865b082e344242dc52b07060dfc22f83290a5a05fc384870d033e2f5c32d419f82f207ec3098689033e1de46b583290db6216c78186b90a72279e77385c918f1216e29b853f1dce39a436592ed10de36723bcc01d0b0202820cfc19f0db61d6e29c853d08391d660f883f501e5067e76c8329033d107600e80a10b922f4a0cfc6cb1a7a4cfc773858f0a6e1ae478141798a5a1c24385852b02f21aac3098edb03f60dfc1c185411d160ca429c8d3d1dd505e642d8d551832117c0fd86130a5a14ac38587090a2e143c24e86ad176e39ec1368a4102f214fc19492a5255605b40bb8e4e82f30ca413685910a724cbc97888271c2605e471b89e71c861d64699855902860d3c385870d0e1e357c1f3930d082e33040ef833e82f30ca495292ab25e2384c3b383e702de4c8c0b680b1015e108420e81a1033e12cc0bc817b01f21de49ae875a94830ca47238df71e0614e41948ee725e24a942e487671c264aac00e80b1015e4c8c0b682e109c20fe40bc817b0dce29043ad4df78a7e31ac7344d558c2614b4295870b0e12145c2878317061e216c985849c90b7306422f861310b63b6c785832925e2384c1f384211c2d306622f86130a5a05fc38687090cb6105c60c8edb1a230ca45b54c198e1a05fc384852d0cba086432d841708be14ac38586ad176e216c1368e231bee373407180b12742025a0fdc1fb1c0d18fe194870d0e161b6c9978abb25e202844ef87bd1c2618fc1f383e30c062a4c1fa8ef11832076a5e4d313260907ee3098ecf065214b438687090a3a143c71f8d111c764a3c21a8ef303f63a9442d8ef70db602846aa932f25e2277c709864707c6086430181eb041a3bc242dc52d0a561c2c3848bc883f73bcc296852b0e161c240ea81fb0fce09b436d885aa51f14b43098ecf02fe1c34384865d04320ca42c88e85265e4a2c252814083f714b40fd92e09c7f05fc3868709082e108432d8ef283f705fc3868709043208a40fd4d118c263b3c296852b0e161c243a78ef70d562edc7424a8f88422daa3a7c0a306521c2428b850f062e0c3c3448473050e127414e8d111786165495646138a5614b471f86130a561e4c1878317053a1d3c2c88321037606b454781a102de244494c46138a561e4c1878317053a184a71fc49325860cc41f84de194923baa547cddd1bda37a436d801d0142172435c8dd90a6e37923a7c74f0a5605fc387870901fa16f46f0474f8a561d3c961879307ba4ad407e830f062e0a7428781030a5605fc38787090b7a382c7808e3f251e038c54788d9252d4ad6295874f25861e4c95a52c389260dfa960c0d301751d3e296874f06e24af61a483f28d631ac402b52b582fe1c3c38480fd0b7a29e2958cb5f1696023450552a78d162da23a7c30f062e0c8418e85170a5621c494a80df08121d3a309c31d139a184c0dd8240a54706a45b74a8f9dde1c34385853f0a763be45478ee0a52f3bbc7328c6b82ee4b6a5b7cb6f18d54a561ca837ca52306840cb528f9dfa06ec76952058d861f42876c5fd196143a614192e0a043161c0b54c098bf61c2c38485170a1e30223a4c17f0e1a1c243a450039d5e4bc47098abb0f7a4cbc94581d91c2e07c4386870b1e863c1c079862b07ea)) (q (ReplayFast.packedGroup 6 0x3c2c33486391e0e18ac0f8819f065224a47478eda90533bdc06a87590af63c042e4870f0e1a25a45cf471f9d5e1d64299811b02fe1c3438481bb0cba3b6c10c83290e3e2aec78392a90f7a3d0c0ec47599dee035408d8321063a0c5c1878e2b1e0217245d28eaf0eb206ec76d83290e3e2aec952932f1e0e1ef4416882710e207c40fc88291cda156c0a1813490e33abc5d081d890533c1c77b8321063a0c5c187860503f2162c2c48a711cd91d665d28eaf1dee03547158f010b9200747858871169e18dc31c88291db60ca455d85270f7a4c74386870b07c61d640ec4b4f90e22e9477b80d51c563c042e4811b02fe1c3c38689690a6a17bc76d8b4f200521c67858317061e2e9414c8ef701aa38ac78085c9023605fc387870d1e0e19a44b48d13254a14d44e68bbb0bfe21c41cf8b78974b3bdc06a8e2b1e02046c0bf85350be217dc2fe8f071e163b6c3348329173f4a945dd8c1d16f3198c0d08dec96ef17f41f94b7582f605aa10dc4e105c2086a5b8c2e10dd12c3676984211df91f0e2c987c295e7046c31646a98d5202e2564d32f104e302a4fdcaab011227ea4f9ca9f011627ca54acaf316f2029467c4a81892a02ea539ca99165202a45924a4b809e01340cb4a418eea033251bcac9007e26823b9c0cf00ce1cbc3b94a2b8b923b4a3bcc1430abd04be3bc812e888b1c3c38584451872312c2c08c48888b05c4387870b253e1112488c5c9179d20ee0a5813c8e3f046c0bf870d0e1617ac41d463382362fca1abd34f255605b42c38694867f0a1c0b74245961a2f340458a2681ab046c387870906420c7418780fd01aa26ec2e08a3706920d040b0824504820d5c0cc8dd9067e37a21abce83067e3a5206ac0fd0e1e1c24190831d01aa2924741816114562dd420b8341048a17043198e8c81ab03540b8816b0f3e4a2c07e83170642061c08d831d06ae058409a871f1456105c09e8141048a2ee40a5863d1b391c7e0f887a325be0c8418e8317061e34bc1048ea30a4308940ec435781aa05c40b5879f2516046c0bf870f0e1a33642b740d581aa046c0bf870f0e1a1c24190831d061e069c48884170a421c7c2b78357048a09040fd8a5f067e26ec1a085c09223148406a8321061e069c38787090e3e244451589bb0b820d241a08a8094572dd41a28b7093772c0c51545218642046c18e85210265244608d817f0e1e1c34190831d06ae05642b748579de605ec6e04839a62e05b206ac11b01aa04cc190831d0a4329240b040d5823605fc387870d01aa372407e871f1c9e36142b781991cc2052c5cf40d581aa0c9c08d817f0e1e1c34290850f06420c3c07e871f020a01cc2b78d51160e26ec5cf804d1b9a35e42decc1110c90db633485c912d109160bf870d0e120c74187865f06da196a06ace7706420c5c1878dd3034e066406a8ec7048a0a6474d828312222eba122c0d51d8e39dc6e9819906420c3c0d38ebb023605fc38787090a42143c12285bd1d7e0ecc42d86b91d8217c429a424581aa374c73b819906420c3c0d3870f0e120c74299857f0b82091475981bb107205043c692ab265209b412081ee907306ec762822f1bf90916763811b02fe1c3c38685170a1e0ca41ee84991072091410c87491d8a297c19e856d1d6e2ddc99848398e1e1c2c00e8ca70d16327a06acdd31cee1c2c3848ba501aa0a542fd861f0d5e1ab410c84950af23acc75f83291791035641c8e9b1cee374c0cc8321061e069c290850f063a15e475f83b30472035241cce9b1ba639dc0cc8321061e069c0bf870f0e121484287831d0b7a3afc1d980d5043208ec5f1826d149503560bf870d0e12035442b8ec481ab1c3c113883901aa164c6314a359a1e0294580488b8e82015208dc52b0e1e1c240bf811b108b03f42de476188ea4b2a222c70f0e1629ca08dc11b088a14ec38f475ba5da049a222c76102350da60bb8ef082f311c4991411b888a211408d8369014216543ad8cbb088a211408d85c902f214e475b484586d21d6c0bc870f0e16148428783b31a851f0e2ca819686d311140bc811b0a7214f41b48eb71d821ae476387c31d8a19a473e47c38e121c2c295852d0d5a09b4355845f02f205fc386865b0cba06ec20b82191d6630249848e9a86d30da400e853d0236211444587c31e0d222e36d868b1e0606ec5208ed4908b046c22285390a7a211419386b90f862aec3c385411cde3a2c4378da0908b3b8c35c8eeb0f871c24385852b0a5a1ab413686ab08be0c9c6e892a486d314f429c875b088a05e408d852d0a561c2c38485c90b023adc77183270d723bac355845f253a0da23adc4450236222c1d085390eb617246ec475b8f8614f429c811b11160e841cf85410e1e1c346e48dd91bca1d6c19788451af11f0e08d8a7b073e1f0a519c7630fb9222e08d8a7b073e222c3e1c7c310b5222e0bc85411caa0e7c222811b0e1e1c3429c853d1d6e3b042e4875b065e3634422c14f178230323adc7c311151c6e387870b0142164c628461383622c42222c11b0c263bdc0bc8ebb064e111495246138236184c77981791d7614b428b850f0d121b6c38d875b108a12645e385391db921162968cb08eb7117c23783f31d9d1c6e08d86131de605e475d832725e20d2c36d84170c8e381c1178e848c2705e475d83270a5a05fc38687090cb619740dd84170432) (ReplayFast.packedGroup 6 0x34540d4823b18e633342ca8bd08a2f107438f81bb0e1e1c2c1908317061e3b3c76985170bd617dc76a82991d3e1ae414187179a2a16540d68c72883b06ec38f80a1083a17ac2fa8ed50d723b3a20ec0a1003a1c7c0dd8709062e0c3c20e87171d9e160c35c8ed50be20a6474f828312762aec98b928702d11c5e0dd85fd0fce0c5c18781bb0bfa0a642f7811b0e1e05fc386856d014214cc38f80d50d721c5c7818ef9157a386c316c341070110760dd871f0c5a1c9c76e8ee11d9617bc20e4727862e0c3c14c801d03761c7c38687090c6617bc3938ea51de23bcc14186691a311c9e050801d0b921c6e35c8ef88c6728ac767462d83761c7c2fe85f11d9e107476945a38db63ab228bcd6b1da5111651a8b9086ef0ca477e884f1d510da60538aec8377035408d817f037615ec29a41bf9c761c7c38485170a1e3b3c24e8bc4837706ec252837706d206ec777871f1ada1c2437f8321061e168c136827d04ea07bc10c81a91d0a2bd441484450d1a248464883bb037e4c522d1c377037605bc3cf928b1d0a381c0a08219045e1d2477943bf956e05a21bbc36903763bbc38f8321062e0c3c752829905064a8a1b9cc7318ea1a2c63641b18362168a1b4c0d5023605fc29a837703761c7c385837326561294650891f15260da21b9c1bb01aa046c0bf853506ee1c7c1b9836926561294136868d15150dce06a837706e6046c1948ecf07e60cf419b436983764a6474293291bb906ee38f80d5023605fc0dd83690a6a15ec1df86b90c5a3be21dfc3bf0376046c0bf853506420c5c319818710e21c6c1c187268e37035438f871b06f6117c34a8839111d1c6e08d8341066d18ce1df81bb01aa0da4319871b02e21e5c1bd80d5023605fc29a857b25b60ca495e8ed28f2f0da41df871b02e20e0c2c7883910911c9e385890b18ed1c6e08d92be8c6706ec06a811b02fe14d42bd83bf0e3e117c1ba8695111a4d3c98e871b0f2e124c769863326451c6e385893925490efe0dd811b02fe0da429a871f06420c5c13681ed077e1c6c10481868e3709b406a811b02fe14d42bd8a790e3e2a4c385871b02ca4cac650837518351c6e05081ed01aa046c0bf85350af61c7c3858a7f06ea124c76981f101aa046c0bf85350af62bcc77c8633086f1844991931d10d10efe54980d50af61c2419083170d721a3477c801d025e10dc4b24369823605fc29a871f03760c5c187829901aa046c387870d0e1615ec7548283077e1ae477c862b03e20da449b92e286d306ec06a857b0e3e0efc35c8ef91d520a0c18b830f05320da438485810e3630c4615868b06ea30b238dc70d02361c2c31581f1037603542bd871f050605fc3878321062e061c095856f1dc221ec0ed837525be24c497843bf837603542bd871f1d520a0c18b830f05320da43858321127230bc0c38bbd0e161c7c1418c2f0e1a345c49c870f1a2a028406a857b1ade046c37f845f09aa1c6c67e84a9077e1c9c43d85d1157604ac98b862b196a05a477c81f503ee0b7c33987d08e4f1c2c3878d15014203542bd8d6f023605fc3868ee10ade04ac9958e8d0c5632d463981931df207d40fb82df26b51c6e3858939070631da1b4c0d506d215ec75482830e361c2c06a857b265626ec639471b81aa1c3c2c18587003a33ec345837517850da608d8e028377046c0bf85350e3e06ec1b4868b003a160c06a812f06e604bc2c880d506420c5c18781a9150a0e540c543698e3e06ec549859101aa1c2c190830f160606a4222891f06e6306c0b88ba68377164406a811b02fe1c3c386870b0e120c8418789110a6a273438d865b0cba105c10c81a906d210dc0dd844506ee32842ca8d56888b1fb442d41bb8e3e1ae4748819b02821c9c0dd43698b220c8418789110e3606a4386817f0e12197410c865b082e1c7c08d8535139a0c5c0c38445150a05dc727819b0282216c35c868d0e4e0da238dc71f1222046c0bf8535139a1b6c190831714f6061c0fd84450e361ae43168f028e371c2c38d8c4094f71c7c4e686db0b220354387870b06420c3c21b8f030d7229ec6ab83770fda06a442d4a7b8b2203543858321061e16542c981a9191e0ddc65049cd8b2203543848321061e04bc1b983751a7e29ec0d48ca292cb061c2c18b2692231c7c48886b901421b6c18b830f053203540bf870d0e161c245a78283139a3ab432d865d082e2dbc2e485951d462de4194896509263a7a5bcc11b0e1e05fc386856f02861c7c141821915764aa409d8e7296df1c7c35c80d5023605fc387870b178625ac24985270a6a3a7c98e83750c660f825a7c6b90e1624e45df4b2786ea3132488c317061e0a6408d870d0e162c9c5a7862b03e21c7c4888283157a2dba488cead122229247514abd8e120ca449d86db15792dbe38f8bd515763ab43de81da969f0c5c18782990e3e1c2478187170db624ec5ea41bb83763b52593c70d02fe4bfa414cb2700390da608d817f0a6a0c5c19081870e1a1c2c222882910e22dbc0ef862b06d2399a438c0d50af64aba414c0d5023605fc29a857b0e1a1c2c5428ed31df218a431583e903be30b2222c0d506e60ddc222475981aa15ec715471f9bc203543ac857b1e0220a438f8af31e0e19a478581bb0e923b6c74c82191b591c7e4148ef701aa1d642bd8f010b920074299811b0e1e1c343858eaf0e3e))) (q (q (ReplayFast.packedGroup 6 0x130c1f84275809201140e5807283f710140f2c0850102098c9c2401d803a170a0f0c01d17e106fe00e8bf68377007464e417f803a31fa0b4c01d0519046e00e8a5681fb007450040d5803a0e32050c01d0a49017e00e8324807f0a7c18382a0803b007405085ed007e017c75580d50afa20c478187591df21c2c3848e91176e066c1138bb10d5d017e18e803f01aa00742be8831061e08ec02f817f037619a40b4875901aa00742be803f10621c3c38680fd194a046c63241bb83760ca401f816901aa00742be8831265e21343ac8efd0cc60e7c74a8bb7070105fe3ac89ba823717245e8405f8eb226ec0dd832901aa00742be803f1062046c0bf870f0e1a017c74a8ee717d615ba02fc0d5003a15f401f883103760ca497892df0a4e4c7438580fd14be105c5248ea31d06017c1f18ce70c12319a0b4c1e11cc606fc0dd803f1d4a1d64194811b25e24a9496f92ab03b612940f8886b02d107860df81bb007e3a9400e80a10bda3bc419492ea837f00fc752801d01aa1c2c384826d05021abc24b8e3a8377035400e857d0f2602842f68ed51d9e00fc41881bb265e213476c8a491d9619a43ac8ed3183a4a1433141bb81aa00742be8793007e20c476c80a10bda3b545248ecb0cd21c3c38689690eb218ca097c1770f35028601f80d5003a15f43858709062e0c3c35586ad092e0a5a01fc0d5003a15f408d817f271100760dd85330e1e1c240bf884503761c7c20e8329037e17ac2f8801d1dfa3aa414193011d1900760df81fb003a06ec2f8871f03360a0c739401d8e3e107419481bb037e17c40f080a1003a0794952934f03f61af435f8583025e0c5c18782990e120c846188697031600fc02084730342008c4ee877315dd07960dd81bf0bd610741948ef315761ef40f241fb837606fc2f5841d06524a9455d92ab0f7a07ec0f28ef283f70784050801d0b0605aa0f2c317061e06ec0df85f10532078420e871f0e1a1c2475282830c7e077431d8d18837f0784050841d06521c7c0dd853301aa0c5c18781e5037e09b414c85f703f61ae477984a517aa184c22f839f070107ee06a830f062e06fc0dd82990bee09b438f81e10142079420e83290a663c0c5ea92a508be2eec70e8380837f1c7c0f080a103ca007420e8329037e3bc42c192a5255635940b541bf8e3e078405081e5037e06ec190830f0d720a0c75285f71de607ec0d4871f03c202840f286b9083a0ca40dd853301aa046c0bf870f0e1a1c2465586030cd2184c64b8edd073e15b4195837c83f70784050871f0d7212920f2c71b1ddd06fe0f0870906420c3c0df81a91d22066c63a41bf8e1a1c240f08d19014210741ee83290e3e1ae43018605037e341c65b807d176602fa0f0c41d0e3e06ec386870b062e0c3c0f085eb0bee0a6413a8ea51de20a0c0f282750e3e06ec0f085f71d4a0a0c20e85eb1de207ec18b830f05321c3c38683210d164c7c6898595035231c213ac41d06524c3c20e81bb03c217dc2f5871f04ea1ae4755868b0d1a0ca4386870907ce105c5b6865e84eb0ddc20b82750e3e2a4c688841c86ef0784384870d0cbe06ec2fb87ea84eb07ec18b830f037607842fb82990e1e1c2c190871683f70c5c18781bb03c217dc14c85eb083a1c7c386870b1dde3be475486b90506079668b83290e1a1c249708abb04321ef432f81db082e181c53441e1883a1c7c0dd853301aa046c0bf870f0e1a078477e81e503f617c43cb82750cd2117c770862d0ad907ee0f08efd03ca18e41bb841d06521c7c97085a283cb0ddc0f081bb0e1a1c2c18b830f03ca3be42f8829903f6345a0f2c37703c23bf4777841d07ba1c7c0dd870d0e16147428786010d7217fc68b81e519d618f421a8d5286ef1c7c0f08efd083a2a4c346827506ed0fe6738860c86ef10741ee870d0e160ddc6a98b0d1c150dde28e850f086909d6194863716d507ee0f08eef083a06ec38f868b0d720ddc2f88ef883c31c7c36d81e103363a520f0c71f0db60784781827502e215dc0fd42758e3e107419486db0376078478185f10b460a0c5d341e18e3e1b6c779841d07ba0ca4387870b06420c3c35c874f1c8e145c13681e104ea0fe46288165035220a21fccef3023605fc387870d06420c5c0b881871426279a13ac0d51de61c7c35c8321062e09d40c5839501a61dc4022427582361c3c3858c51026e07ea0f0c71f0a2e09d413681bb083a0f7430085ff0db63bcc36f86dd0652046c0bf870f0e1a16542e585cd0e924cbc365856f251620940a181e103ce086409d8e9483c306ec1ee86010bfe3bcc38f86b901aa35c408d870b0dfe0c8418b81f103c2184430683f508820fe43e893250496062c42b8c248a2f06ec20e83dd0c0217fc38f86db1de61ae4387870b06420c3c28b81e30e2d145e20e871f0db60f740dd83291de61ae430085ff0a2e1c9c386870b06420c3c3f385950352316c62c860719511f9e387870d0e16357c66186071a951c9e08d870f02fe1c342b68ef3065206ec299871f01aa0cac1bf845f177d145e38f86db1de606ec08d870f0e161d244f38d1502e207ec0f18136883b06ec38f841d0a2e17bc2fa87970e4e3bbc36d8ef28f2f3a047814727883a06ec28b85f50e3e17f42d182830d721c9a3a4c5c91ac5168e2d18ea88e4f0c5c18781bb0a2e17f414c85f5083a1c3c3858321063a) (ReplayFast.packedGroup 6 0x1d441db873300ca027213fc11102261aea13bc3030a320c5434486d50222044c13b827f0d7702ac054868f156509fe3448511061a1be431a86fb022e044c575827f0d760dcc0538995078e0ef457485ab15c11aee17e844904ae146418a86890daa0da4381846d08ca045c08381130a460c7c22287ad0a9e220450786750d761f444fa80a7132a070457449f5822e04444d481c116c509fe28c83150d121b541b482fd0a220c3437d85910df218d44fa827e95d704440898b65014e2baa1b4c11102260da24fac11702260dcc05382dd132a2b2c1e385ad15d10dce08b811113520f1c1de8b630b562d6a17ec111022604544fa80a7141509fe17d82f905fa11b42328111020e044c291831f089211143d6854f1102218450786750d7217545b180a715d109de3448511061a0c0c37d85910df218d428c83150daa045c08881070a460c7c08a8373141e2ea413b8b6113b2343c5368d0d1a161c0c15b8257089207041e38ba10ea22f9c072809a84ef045c088810704ee09fc2b380a5171e2e444d98ba517192ea608b8107022604545738b0115fe266c4fe8afd04ee09fc5d2c70304ae11240e083c717ce2e8644188630cea1ae42ea43738d12144418683030df218d437d8519062a1b542a7828706e529fe2c881170226266c43883bd15fa16ac57b46eb814a12e45c845678222044c08a8a17014a27f2222c70504ae1124519867686e7164408b8111020e044c08a8b6113b2343c5738a6d1a1a1c0c25c8257089219dc43f88810aea21c468585ab19fe137c1de87ac8607146418a86890daa045c08881130a460c7c08a82b50e0211145d08b6113b2343c5738a6d09c212e45d286eb037207040de81b714fe342c5ef837319ae283c2b385690b5e343467a8cff089200641e2804f06051bae0898ae70a320c5434486d51a1e12e415b811116c21384170811514da045c4ec8701020e148c18f8ba9060a2f9c45386eb0c6a2ebc6858a0f176234342b28cf5078a111c3e84bb182262b9c28c83150d121b5468784b902222d84270811514da045c4ec8701020e18dc2248d090f5a0f141de8cf5067a33fa5d7c10717ce218c08a8a6d022e276428f831b078e21c43e8854f08921a146864ba982222d8427082e1022a29b408b89d90e02147c18d810704a6092412b824f17be33246868cb3174e342c1e38ba90d0a104431a86511a0a1bac684843907712ea62a7856b0bae33d443084470f592e9e291831f0ace283a5d2c519062a1a2436a811102260ad42228ba10a460c7c2c885e51a1616541b9877b863e0c340d4472580d21cbc39240f9811209243bd80f8888b044408986910d1a11125d0c11102261a2c1b4c36916cd2e7e7168da7071238e25c5c19b17f52e261ca929506fe035419b4b7985e616dc0d74b6f851607b25b6c1750249110622086030ce92dae26080de969f1be428286fc882309943108686881b103420880a0964f4acc09446b18d6205ba586c37f07920e02581c4bd07392bd6413878095e7150496c4aef864e0e8496b4abd8f6e20140ed932303e20fd40424793897a1dbc1e88792952714cc295862904ca18c2548c39506f52a362be82be8dbb0b8c09b86dd0f81170e1e485f9051a17e461b85c307e12a2e2bd838085230a4411b81ee951315143bf4a85a54a2eec3314a7b86524c4253cc54706ba14e42b841f382fa07ca1fdc6ed07f5297e088811519c22e240448a8894af044408a8ce51716022454644378d7210da524c11302220c541868632945f045c08980429457045c0898044942719ec3154a018d7231da4f3c0cd01ea1ddc3b649cd81361cc439549bb856e1b1a4c1c5f103d5259665681dc92630fd40434911809a368a446c209148d21ee4d880891305063673a822f1bf506260c48313031904c618c831104b2062c098487183820f1c2eb472d84ae112404e872d00d121ae02682dd01f121a612d81c502c11af612b8674820717f4081937f03dd040e2fe82ed0d7a040c27483f290b711cc9914857872a2a420c0c1810306017a427c2ef09da196437e46d3858a1b4a3b8c33d0ee20cdc261876e9093113c340484587b201ca418c0d3017120a61e685e085eb0bd427a81028fdb14fc51747eb88b211543b747e78d5e1ad42f686d68fc316ec3cdc5c50f2f071c507479389c60284226844b0edd1dc607e84eb0ede112c05047598a821f341bf833708a6139425d83cb01411c2e271870a8e9f36e4363474988de4c8a39fc76b0fed0f5e1eb85e68e4f130c05040db8426036a38fc3c907651c6e32e8665089e1a1a38bc4f10df51c3e2788d4e8e1b124461b470b889a046a384c3a106dd1bfe9bb83e68dbf0e4c1ad80a08dbb096c15d46bd85da13bc08242bb83920aec02f463f822604549c84633853202e2316c113022a020230bc5fd07dd184e1eb85e081ff13bc07f45c38896168e27580a08ac31524376865a8a4b0c9c95041e9841607a228ec2251885145e22786848a1f112c1f484348a0b15e42a18bdc894b13f428185050d1a0b54695441d84d21f82123c2cf048e1fe2128c2510c0a19d2202c4ed05de196437c438d85921b521bbc14b0abe356c09f43258b4e1792190ca0f0bca1b542b08579063b2f7436b40db81b601fa18bc17b006e1cfc0b5430f8c2e0b1429a85790da90a86248837e853f17cc9b6428d897a)) (q (ReplayFast.packedGroup 6 0x2e3438383c704ee0b3c5a6827b171e154c0808253037a005c0888113062a0c7c011802914e6027c0c7875d02321d1c12a427784a609da17cc117022226cc0838523063e17942d5832516fa2cdc1de8a7505a2359c39242718ace094c08b8111014a26cc15481070e020b5413b40d18222027405281171366159c032810702260c5428c827101a20be41248257049e2d345c78b49174e2e341e3827b056a0ee431a8651170e136437388a50f5a1bac213c61b0dad0ee60888113014a09ec15a811713660f1c154851f0636041c52a868519321bac5c886af0a9e180478486c7112a225c2ba87ad0dc221c213dc51f0a220c6c186864f0d0a2d3c64c40d184f6034211dc51106360c3437c823b0bf61aca0adc51106360c5428c831f061a1b5436b869b037211040ad86fd0cae0d52192c523063e16b42f240d1813a02941388117022226cc032810702260c542918519063e03440db81c1166e2e3419285e5076e16442d785ad16e62df415a87e7078a137436a86e90dd60ee2068c09d014a09c408b811113660aa42b380650a3e041c5f3872b11321cc41538b7301a22d242138b8f083a180430d86eb08cb1b1c5c84427813a029408880d11692159c08b89b3020e09c4154872b0e620a9c5b983b7171a2f9c4088899062a146421386d70c02189c5c284b307fd0346083809d014a09c4154872b0e62159c068809e884f027415480a500ca04440898315063e1bac5c8881f0d8e18142c18b491cbe29ca1dbc523063e15a450742a78032027a138c1110e0e1c145c68ba7171d0346088809d014a045c4d98567062a148c28c831f00322dcc06887070e062e341908b9081a3027408880a50ace045c4d9801916e607c4154810702260c143ba80d1152a09c41958b8484e3044c08a8930813b044c18a8519022a027458086d704e209fe30d8619010d09de00b81bd0fad09c628c83150226027458086d70c02044455682d3022e266c2b38523063e2bfc12b844904ee283c57e81c1078e09fc1db82a7054a09c45628ad3084e2afc00b85530cf23a8443f820b0e5e063c011806a884f0c5418f8e5e876f044c08b899b078e070422482570e0a18042888107061a2f9c1db83051106218c3bb87af0e9a19e435e85510aa618d457886fd0b221754213811302222ab426f84db15ee0cf457d4427822623542138aba88830c6c18f85b706aa056a213c511061a18d437e85910226045c4cd81c102222ab49549317084e2b3c0b5870f02f62bdc0278066884f21ac0268d1d034909fe089811713360c7c291809d1602159c57f8257089209dc5078afd03821c1428c83150daa1b5c2f6860102222ab41698065020e1ad415a857d09c209cc5f388a711061ba433c85c90b26149475c427782262bfc3828519062a1b5436b85ed0c02044455682d3022e266c0838523063e153c28285370cf217944418afd03822f9c15382a5158a2b4c0dc86b50a5e397c2b741b98a220c3434d8a3b169d02760888113155a0b4c08b899b0ace148c35b82ab013a2bfc12b844904fe1abc13b854f084e06e40db81c1158a2b3c57e85ad19ad109e35b86af0892095c3818113022e266c0888aad0a22041c1868be71106200443186770c6a1bf42c88a7f26b62bf42d58af709be013c1d242778d6e095c224827f0d5e1c0c0898117133614440838523063e0c345078afd03820f1c5f38305110628a413b867726b618d42c886fc84ef2264089831f0a46283c57e80650222154457882770d8a1b2430184b515f20cac54a427782260c7c2918a0f15fa1544578811713360f1c22482570e06044455681070b022a5413b850706e7039c04d4277822612c413b4303875a2a2a13fc7030226045c4cd8111155a019428881070a460c7c1868ef504fe1be415a84e10606153c5078afd0382172421e43038222044c55684e10e06045c4cd810706062bf40e083c717ce1f4444186c10cf10c0e0888113155a138438181171336041c291831f0bca164437488a1114a229c3b18be70cf206dc3608acf0f5a16bc1de8af684ff1c0c08981171336019408881070a4618d413f854f0cee21dc44193b317ce06e40db81c1158a2b3c57e8cd70b5a164437282b484ff18d40328ef50e06044c08b899b0222041c291831f141e3ba457e81c10aa216045f38af1152a220c220827786562be204ec2ab0e061adc0888113155a0b4c08b899b0ace019428f831b020e148c18f809d0d5e0ad477a8277141e1a143438ee915fa18d430085c903821b9444f88a710862f9c363824f09622b4c3108af884ef019408981171336367c00c801715e215ac55f4233802e367a04ec6b70a3e144418d830d013a1bf437c86830af217b4359409d85561c0c0888113155a0b4c08b899b0ace01940838523063e18d43278ad90112092470a86ed0bca2bf40e08281076e1f1411940658a220c3434483030df209dc327864d00ca0a1c08881150a320c5434486d5022e041c0898523063e2d844ec8d0f15ce29b46848cc90e0612e415b808f087e136c12482d91c0a1ae4706867b141e342c0e083c70fa101963448511061a1be431a86fb0a320c5436a8111020e0454232847308da09fc17e83690e060194053837325622d7c21f87dd102a109a032c7030222045c08381131542265456a8ae50112092416c843f084e381440b88130d7e) (q (ReplayFast.packedGroup 6 0x27436a80610fce15f4295852f0dae180408b811300ce029c4ca806915d20f1c08882b50e02135c17e8257089203a4080855115ba02940898067014e01a457484d70222018415a8701022e26541e382fd0892234c03281070f5a229455d80ed262e16540b74101820e3ad433c8463146503a633381170226265457483c7020e153c2b6867911021eb4052c4a9094e2b7c1958ae2813b029408b811300ce029c4ca806915d20f1c0e0811100c20ad4380809d09ae0bf4032810706d21abc2558ef51dfe172477480e915d6095c22487d10f5a1b0c440867881d3045c08989951b3e006400b8add0ad62ae2052c1170226019c053899500d22ba41e381c10222018415a8701013a135c17e80650a3e0c6c08383150a32164437488a3114a15d42eb854f01ca1b541b484ab0f5a112457580a50d0d039618a85190af21f9a052c601113e210c4528107022612ac36387ad0562110c568862115c501a6088811300c20ad4380809d022e019c053899509ae0bf40328523063e179450785910a9e031437483690d5e228445288a709563bd43b1806915d62e9c1198ab880d3045c0898995020e095c22486790f5a1b0c1de8be715c206dc2d78aca80c3027408b811300ce029c4ca84d700ca147c18d81070a460c7c0308ae90bca283c19285a90b5616940628acb15c203941b481b7009a0ef46ed8deb0e061bb42828de70d06378c575866b0cda4812030c09d0226019c05382fd00ca147c288831b061a0294030806915d609ec56a80891c2a1bb413840698b22045c08980a7132a2b2c02683c703821c1c46984d705fa041c22480e90f5a1ccc28387b110c21ddc0ff81a50bae21ac0348553011204fc0068ba281d3044c18a851909562bb436a869b0a960392030c067014e044c0528acb013a045c4ca84d705fa144418a8519061a1bf437d80e90c6a2bac224806109562bb436b869b0c02039435e86550cae21dc5728ad50eee023c43540a5813a019c053851102260c7c18680a50dfa1bec31a80e915d601842558aed0d362de4072406180ce0bf42248257022e044c0538995078e0704383809d09ae041c18a8519063e11143e887ad0aa6220455c86750c021b5c1b480610562397c56840e98a220c3437e81170226029c4ca83c703821c1c26b82fd0636041c18a8519063e09ec13b8ad515ca02241248e05087e38242e48d2f0cf61b5c7068ccf06d1029608b8113014e26541e3870709ae0bf408385910b6616dc2dc8ae1009e03940528aeb04f609dc56a8ae5011210fc3be40a588920292072c113062a146425584a715da2b8c068c6150dad029608b8113132a0f1c38381070e664d141d2409d822e044c03380a7132a234c17e806502220bec17080e901ca0b7416c82b515962b54192827b15d22bac1e3872d002e00349668ab90f22056c09d877b1d2e16cc376823a80cf0444089809d16c2019c68580a505c20b7415a832518d90296089809d15ce04445b08523063e019c68585e5141e031451a82b70972164408a8a6d014a3434224825701a2045c4ec8065020e040415a84e10dd2229445387ad17ce0ef40db8cff0b5e31b2080c523063e179408b89d902222d8408383250b5631b467f81b709be0ef43e840ed89c22dc2063c8790cf1031618a85190daa026e28286d680cf045404e8a6d014a3434224825701a2044c573811713b204445b08107062a146418f81c1078e043451a86d50dae026c03382af056603146598c2d0202005c72f8bde81370454536811713b204445b0811305c203a407282dd05b20ad43968c6d199206e400b886917bd019e07683c703821f4418280c70e9a28a403380e3013503b60e080ec821b07042248257056e0434076c0ed01ce2732086c2b709720f1c0e0844904ae1f44072810c814b034404e811514da044c573811713b204445b080650a3e0c6c08383150a320be405282530492093c5ef8cc919662e9c13d8d0b056a0f1c27082550dae1a0c20e8a350c6a33d425c84470435095608a8a6d02262b9c0888b61020e1804310861b1a0a28d425984430e9d034604e811116c2019408983150a46146418f87070e021c0c6b98d0b056a28d434d85e5141e16a418e40a5813a0dcc17c80a5022a29b40898ae7022e27640888b6100ca147c18d8107062a146418f83050ff21cac3a68a29037a210c3ca8cf504aa2f7c00b88351a0a034436b8687146a153c2b284b9103e054c6858119078e160c0358c2d0046063a12ac09d06e60be4052811713b201945d38255078e342a1b9c11116c2044c17082d9056a09ec66442f982260274573811116c20c5428c82af056e32cc2138a3484ab0454536811315ce045c4ec811116c2147c08383050ff228a442181bd19ea10740688d050966110c1b987d0837b28a422382a681a3180430c8a3509721b1a052c11713b206f40e08bdf174e342a04ec065022e044408381130ace027405282a91366034427c850309fa110c21f844708922e145c38b73171e095413b82b505f20ee45f381bd03822c641db8b8c8773147c0888253049e2c645a4862108390be628f831b0222229c44c86e70c6a1a0c300861908c909de28f851106360c3432682718d0a2d3c34142558222044c16782d5169a09ec15a40d182220274052811713660aa42b381070226034458c8017037a094c13882b505f2) (ReplayFast.packedGroup 6 0x44c03380610156045c08880a9131a01a455783c703821c1c08a89ed00ca147c18d83150a321b5c0358ab30d660ad425582ab1dea3bfc16a85c901d23ba422485450d062ac2052c09d0226019c03080ab022e0444054898d00d22abc1e381c10e0e04544f68065062a146405286d7156612ac155806b056a1abc16a8ef50b022a940748443088e2aa41958aa281d3044408a811313da147c08387330fa24ecc12482570dce2a7c5588635193101ae089806700c202ac08880a901d22a7428c83150dae2acc15584ab013a045c4c68069155e0f1c0e08707022a27b40328511020e148c18f830d0dfa1bec07685f30d661f6c410857d10861cbc36485810b062a94539839d030e008c095806b002e2a5a074c0610222019c05580a90226146418a86d715660aac255809d022e26340348aaf078e0704383811513da1444083830d049e03a437e863501da1f743e88763059e094454f827b156103b60898111022a27b421f8449155609dc55840e980ce01840558111022a044c05489ed049e146418a86d715660aac255809d022e26340348aaf078e070438388d100ca041c15a86af05aa3bd477f8f05060a1f442c085930c121f4c21f8a6914ee11da052c09d0226019c03080ab022e0444054898d00d22abc1e381c10e0e04544f68065020e18040528ab309560aac36388970f5a110c21f844915522aac558862104ee2a7415a824f0949029604e811300ce01840558117022202a44c68069155e0f1c0e08707022a27b408383150a321b542f680a50c36189c3128ab1155214d412b8449094e1a6c3d682b505aa09cc18240a5813a044c03380610156045c08880a9131a01a455781c10e0e04544f68065020e0c7c1868a9d054a093c05282b505aa2f9c45386e90b2a06b454d40a58226146418a86d5022a1a6c043c615010d027603380610156044c08880a9022a144418a8519061a134426a846b08d22aac15a809d0dfa1bec329865501d215f429a86b30dae188c3128086813b044c0338061015202ac08884d3154e135415a83150a3216d404e82ab054a2acc54e86d7013f1894187409d80c2019c05580a90222044c26a82b509a62a9c2dc8a9b05a2164408a89ed09a22aac13b8ab104ae045c4c68069155e0f1c0e0810726b6154419e8aa280d3019c03080a9015604440898523063e179403484d509a60ad42d58aa680d3019c03080ab0152029403481110226148c18f85e5141e031455982ab09561c0c08b898d022a27b4032851f0636041c3d68507112e1d443638601013a2a8c00c809f15621a0c6cf86ed0d5d027e0888115022627b412b809e813b02940888113022e263408a89ed013a0edc5588a9704ae005c04f40a58222045408989ed088e1124551809d156101a6030811100ce02ac05481130a460c7c2f28a0f018a2acc15587030b22045c4c6811513da019408384fb077a0f145538aa3014e16bc04e82b515362ac416a81b704ae10f2030c06700ca045c088810702260c542918519063e0bf40308aa1135203b40348aeb04ae029427d83c7077a0f145b18b5b16ae179405385af0642164415a8b2f06d20b7c0db82b708790296088811700c226a403382fd02262a840348aeb04ae112407684ad020e029415a84d50202141a052c11100c203b403382fd00d22bac2248113154212b408380a50a0e095c08b89a902032364080810d801a2c12080c751013d0296033806915d604440898061154212b417e84d108d611a42698b5f16b6029c5b180a50202044419e83ad16ae154475a41018892044428883150a320c3437e86fb0c6a195432980e90afa1acc29a86d70c02188c35e83fd16b903a62188eb0814b0184088806709a62d6c05384d116be0bf40348aeb0892095c08b89a90a220c342a780a50dfa18d433b8881037a0cf45ab40c794761b5c35940a58a9e01840888b6300ce0bf40348aeb0892095c0898aa1095a045c4d480650b22150c062887106d2218442c82b70eea210c063881f0c0618142c0858316ba2d045ac80a514e5029e291831f0b561792034c0ed022201840338113014e03a403484d109aa2d7c13b82b481db0444030806502260c542918519063e1c1c38087031ae62d8c15a8b67141e06e436b40e9822201840898aa100ce0bf428f831b088610fc2238b5d16be2d5c13b82b5013a27d407480ed0d0a1a1c20886510c322d045a583690562093c16d883681db02744fa811116c6029c08b89a9063e0c342a7856b161e005c035874d10c2175c2c8859503522cba074c111022e26a40898aa100560cac5ac409d8a460c7c04e40a78222045c4d48523063e0f1c1e28b6316ae02762b28a0e80d3019c088811300c22a84256811713520bf40838523063e1eb43ed8507112e1e649ae87fb0ea201a45b18a0f174e15945878b5704a60a9a034c0670222044c0308aa1095a045c4d482fd00ca147c18d83150a32171c0e080690c021b5c343868306d2153c2a2881f0b02160c5ac8a73013a2d740528b41049e0a9c1958b56814b04440898aa1056e0294011875e814b0c5418f818f0a7604ac1958570813b044408b89a902262a8418a831f0c12206c5a08023031e04640958b0f002e094c0a940698222044c55083150a3226ec5b386d70c320ffc5ae406180ce044c18a8519022a027436b806104fe2baa030c519062a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16042fc85ed16b233bc341839d08ce2d9401184490ac50276032811116c212b408b89a900d601a40338113017a018471c85110a4614641868e3d0dfa172471a809b0afa1a6c7168b67056e16042c18b5910560e741d080230ee5026e2f983150a32031a035c111022602f4030806700d2039471e83150a321f9c2be831f061a01ac0d68111167e021e0d08dc680d738b471c8e3d0b2a164c65d406980c2044408980bd0a220c34724806900d61bec043868f0d1a2e4a043d2a716c101ae0888113017a01847248e3900d21ae472080670b06144418a831f061a01ac04d8b61164a2cbc345808716d1026e2888111062a0c7c186868f0d1a2ca459b8b93010f1be42db85b3010d01ae0888113017a01847248e3900d21ae472080670b06144408b8315063e0c3404e868f0d1a26cc5948b9300d61be404d8b7c813b044408980bd00c2392471c80690d72390403385830a22045c18a831f061a2d844d48b250d1601ac5b48b5b0df2026e2da85b1010f17ac29a853f030d01a60888113017a018471c8e490a320c5436a806700ca35a45c88b67095a1a441548b9d00d209f40888117137207044718107060a1dd40678029005631da034c11502222874124825716a609ec5cd406780c2044408980bd022e0c542918519063e019c36a8e4900d217940438b9116ce26e43488b9d064a02ac0358b3c810f0c7c29181110a320c5403386d500c2044c05e8e4900d2283c2f28e390a220c3435c8e4101362d84345808716d1026e2888111061a1a3c3468b93010f1be42d28a3a80d32d8c5c6868f172d019e0328111022602f40308e39061a01a404386d900ce06441928b7f0b721c3c71e809b0be61adc2d086b310a621542be92c9262e38b4810850080cf021c034811100ce2ccc0538b3880cf021c034806500c2044408983150a32045404e8579015202ac5bf8b970b6a019c36b40ab8222148c18f8a0f0b5603145c140a98af21bb40888113017a35a428f831b022e041c08a86b709720adc35985ed0d0602ac2d58b5b142226bc0548b8081570adc25c81170222041c08a8a1916c626d45ca80a985a206dc12b80a594820c1204ec08700d201940308111022602f42888523063e0c342f286fd16fe17cc04d86b70d6615f41d9409b9c7238f408881170a460c7c2f289b50db2044c2cd884b267e16242c58383005605c40258da6810f01a40888511062a148c28c831f01ca1f9c2f2857d07662dfa034c06500c2044408980bd0a460c7c1868069010e03942f28e3d173216640d68b38810f045c0888523063e021c2f28a0f064a371c04d89b900a22cf204dc3150a32026a043c117022226d45cb869b010e01ac59c40878a320c540888b970dae045c4da8b8d022a1b6471c81130322021c71e85b700cd021e1cf811702261674425933f0b12162c1c1802b06ce05c41bc804b1fd501a60308111022602f4288830d0d6e1abc0348e3d0dfa17cc359857d014a38b2034c6b70d5e01840888113017a147c18d86ed0af21acc2f686831b8e044408980bd00c201946b48117010e01a44d48b6300a20c945974087822e04444d98b8d064a29d2034c2b709720444083811509a601a404383bd01520c94502809d167502a615b84b90222041c08a8a19172a027622487db26ba0332043c1170222269c19289b480d30adc08b8111020e04541688051136e25dc12b869d0eea224a032c0610222044c05e81170a460c7c5508aad131a019455785e5141e0314559868f1c921abc19285ab010d01960888113155a2a8405e80610a220c340328e3d00d22acc3478e490d5e1bf42f986b30afa38b404e80a58742371a04ec5110222044c29183b3154d01a60888113017a018471c80651c7a172471a83150a321b5436b81b9156a1f9c2ca85930afa32ec71640658226045c088898d00c202f418a851900ca2acc36a80e500d216dc2da808795362a9c035c0511b8d01a628c83150daa15e436b8113022a019e04f808680cb171c0888113155a2a8405e80611c72147c18d86b70d1e160c7248a990d5e1bb42bc86b31c8a14c429685fb0bda1a0c7208ab10c0a19a454e8e350fea15ba030c51f0636045c088810702260c5428c811500ca019c03080ab015227b44c68069155e1c1c0e083c7013a01ac2c880a5056a039416a86d50dd22acc44f88a3276612ac15588430aea1ccc36385d7089218042a78687156102960358591013a044c03380610156045c08880a9131a01a455783c70e0e041c18a851901da152c052887110c21eb425584a715662aa436a86d70d361852052c06700c202ac05480ed00d602740898117022226340348aaf078e1c1c032851f0636041c18a8519063e153c05286350dda1b5477a8ab309560aac2c187db0fba29cc42187630d8e18043438ab10aa6094454b87ab153902962a7854b0226044408a89ed0a3e144418d83150a320c3437c86850af22ac412b80a501d212ac2538ab301a22aa2074c0ed0226045c088898d078e1c1c08a89ed020e30fc3ee40a58226045c088898d022a27b4468810c80d70444089806700c202ac0548069155e04544f68511061a0294297806b01d21bf432a8a3b0cae2aac54f808d1c1238142e48e0081d30294297811300ce01840558111015201a45578065062a14643f38ef51dfe17242a38ee880d70294298852f013a) (ReplayFast.packedGroup 6 0x245b6413184b604c20aec0051121056e2bc829e80d7151403541538a7a2912095c15f06320572086c57907f50406271850e81f315f415040f58be61582076c5fd271d039608a936e810f0ba404340d188aa1042067c45908390336264838c817b17f40f740ab8a820cda054c5fd03d9029e266880c813b128c28484a08137070c0d340878d4a139c37d40658a861dfa030c6990efd01762fa843107e5012e0438e3c806717c43ec402b8226017408b802b02e2010a015c05d015601745158315063e00cc0c3802b00c2044408980bd022e146402586d51c92019404d809d0d1e1a2c4ee409d93b61a444f5409b80ca01840888113017a392428c83150daa00ac71c8511061a1bec37c809b022e17dc2f58e271c820a0c35c89da8137152401580610222044c05e8e39022e026c72086b913b60a0c054409b86360c5418f830d0a7e14d42bd8e2d08de33bc203862904ee0faa032c0610222044c05e8e490a320c5436a802b1c72045c4ec89e305061a3435c8e2713ca39042f8853f041607a413d862a8097012c032809d0056045c0888113017a018471c8511061a15f41c080a713c20eb471e86fd0b92026c71a409d8096044408980bd00c238b496887f7262e371c5e58e1e80cb00ac0308111022602f408b83150a46146418f80e50fce27942f28e3d0afa03344f0404b80660c5418f81870056044408980bd00c20194025809c819b1f0c716409d822e044c4ca8e3902da1e7499f809d056e163a04ec1170226265425681151302135c04e80a98c7e389a04ec7d505b202244f3404b80ca135c344805d004600ac0308111022602f428f85110636045c186811505a6012c4ba84ad0552033c3b6877726c6206407b80f5051211ec23c80e903aa0f7471e80e50dda391421a823d1479012e02e80610222044c05e811700964e54716404b862a0c7c0198187005601840888113017a0c6c08b8519061a012c054809d0956129c230899f132e33bc20386d68153045c08983150a3209bc15582a51c4e267c4c8820b0dad0276025806505a6135c344805d00560184089831b022e0c3404e84b708f21f3c0458089103a1f4c0ea899913261cd4452823d01ee18d432c80e90dc628da04ec06505a600ac0308111022602f471c8d690a22045c0838523063e0c341ee809d0eee02a42f28e3d133a03a43e185cb0b9a03e44d0873313261bf421f8659133102a60158111022602f4030806501ca1bb46f7851f0a22045c089808b086a266204ec02b00c2044408980bd00ca147c288811701ee03d4074808b1c7a02744cc404b80ca0b4c26b868900ba008c01580610222044c05e851f0a220c6c08b830d095a0aa4067876d0eee4d8c40c80f701ea0a2423c80e9011602240ea83dd1c7a03943768435047a2752019c05d004600ac0308111022602f4032851f0a22045c08a804b12f6270c4e4898f07060b4c26b8033095a0aa406786890eda1ddc40c80f701ea11ec23c80e901160f7471e89c7013b0394376843480bb00ac0308111022602f471c8117062a148c28c831f1b4e062c0bd805d073a2e7c4e2405d8222044c05e806100560c7c18a818b1c72369c0bd8117138627240198689131e0aa4256806509ae0d9439b4033822e0c5428c86d51c921a3c4e5402b80c2044408980bd00ba02747168383062a1464186837f06f615f42bd86d51c921c5c5158e39022e044c18a831f1b4e062c015817b00662b143458ac6813b0e0c08b811306ca01145cf405d8222044c05e80611c72045c05480610222044c05e806500ba38b45258dc680bb044c08b831f062a01749ca818a80bb044408980bd00c201945178da7013a017447f816d15821e9401292cc813b28bc6d38113158a00944828dc7009a33b202ec111022602f40308dc700c2044408980bd1b4e019426b83651c72013402e816b0f4a1e7498e933f0b1e1a3c04e857d1c9102760888113017a39246b4831b020e0c5418f830d0d6e12ac359847b0bda17e42f988191c8233bc722873307ee10641f1406b8a6e19ec2b64069909a1672033c6ff25a10196032806b00d2019c0888113017a018404e40ab870628aa04ec519062a1b5c04e869b015502a60b8817b0086369a04ec6990d3638e4288830d1c7a1bf42e48a891c690196032809d055201ac03480670222044c05e80611c72144418680a91c7a1bf42f986b30afa38b406680d10b02371c074c3a125210346288811702220c54291831f172226e459584ad0316008c3b983a107662e0a066c111063e0c342c18165035a2cf2054c065013a0aa403586d900d2019c0888113017a018471c8d690a3e0c6c0838315063e0c3408a85910dda15e472286b30a6214b42fd85f90bda33bc3418e41065202a471a86690ba2173c5c78a1b095a4cbc4ef86411c660b3c12484d1087e1f42054c30d062a0c6c18f8cef0652390415485c7022e04442a7856d01a202a45c789b7095a21c46db80cc81a3389c0f88e1f018f089c0cf40a9822e04440548b91137221c443087750d3902a608885810c0a180c5a2832b168d02760548069013a15e41d68380815301a404e83150a3202a436b80c58af202ae2a5814c815301840888113017a38b4034809d0af201ac3768067022e26a41e3806516c212b408a8a0b1c7235a428f831b020e0c542918519063e0c345b386b3056e)) (q (ReplayFast.packedGroup 6 0x168c7684793862a0c7c0c346a78a22044408985190936126435380b8837f147c2888111062a148c186802b037e0a5a3bec29700551dee3ba894b1a8202823bac40f082602823b9c5f703d51dc6134876d83920582067c7eb019e0d741b987128ec714e42b947378bfa0b9c39b4071839e01c23afc287050644c216ec541026500ee01d8808807b0f5401e84cb073903de16e80f68ebb0ca49664235846a080c0f545678ace05aa3adc5f103d91d662a385348ea312ec27380a08e9f001c0a28e53024d1d363a69141226a11bc899474d950e11d423991ae8c4b18948ff914708ea479a312c62508e611bc8a246258c4a454a393c5fd07e10ace15987268e8f1fbc4268b108e8717142e08543141d1cfe05c873785da07ba39ac5fd03d5070e2f8820b03d6070c0f647318bde0fbc29e87048e5f1164340472d8a960ec4503472b808a0f3c13a472788960c1217ec57905f91c9625d844b09c60282382c70506711c5e14c82e701751c3e385839301fa0e02382c33b0e160fc2381c339066e112c39346ff872a0cda37bc199034247e2375c17708f51ba61418f628dcf08543e046e581a60e3223cc32908f1108e194842283d31c040f440f98afa03e2362c7930f9914de29b86c488b709b4060423b88b608ea1afc35f02351b8e1368bda853f06642d441d9812a0a7c0ec46e181a601fa32bc1370cae04ca164c1c90592062a36fc54d0ba10a7e0f8829e8dbb030c364c1f101091b1e2d5908e8d8b17ac50946c3844e2fe234fc3810d3e16ea283c57d0a0d119e2be84668d7f27dc322431d84da0c7235ec54515051aee33385728d634aac96f88848d4b066c1dfc69d03e2076c3da87b725164aac1df813c8d3b04d409b814302e2297409e469987a619e2346c5730cf307442f246778bd616b696f834703b616b434a46758af61792338c6cd0d5d19b60e780728cd713b437b46598db61e9a208c4110d2d195e0f8814325ed194e11484210fc519465d193048c9f0a0411384d28c5718ac3d2461b88420f8c112861a8c83126c01540b181c602c2315d31d10b5189e0d0816e89a3089414184d08b4311bc1418dc485370a0c2d04249861a146418a829b0491189623891f28c470a1c99445af845216ba310c28519ed13ee07184fb0e390bbe177865a84fb1f7c210827c85b34cbc94582d88c37200c405928b0f7a04fc5f08ce68c33199c44346158afa0e0218ec421063a33da308d1ed0af247ca2ebd19d0bd6466a2eac19b259a1e443d28cdc8ba315f454140d981b209d22d8c8050b62202a2e7c19b19b917362fd93608b9711d496845b98afa4e222dbd3130b6d0ba617486fc8b6f08940cf8be1027d16d6318862904ca145a127c57d049d16ce9528abb0b634aac3de87c68b5f437411291508b5b1adc0f886308b570a0411292928b5308945d545a3a5aa4a22290c1470a41168696a93288b3708944b2459983321d0a2bac0e3050206843584567a68216322b2c17702d5158e0bb88648ac32bd46054521974637c2236d2d10e7e02c20eec46d03b9143e9898bf88a130e842924507892e0dfa224d2cd08910ade0bb8502849f093c2458483056d140e0d08cec89fb0a0c0ee44fb8ece02c227cc421045219c458e424f8702093c1bf44e185d6069a26fc66908420e1226dca6b2645135e210821a89ab089498244d383324a6a1d1c7ff074513460cd929a85df1984177871684bf097c34344cd8a8246ca1fdc10d07f6177c2f444b982ee0a042218bd925d112de141816e896b15047ff44b382f605b2256c53d0a82470a255c00902ea4ada254c53d24dd129629c902e80731cf401c44a38dda1ad20afc14702bd12862a091a688f7051c3df8e5a88f311cc1428bbe88ef09dc97c844088db02c43b487ba88d71eec0ed40b3844a2fe204cc1990165024604c809088d317240a58e510ab9119e24b838088cb08940a28463901e049a1fec00707f911263d28bca80af4da402b444782ee111614092da8883051c2204443850205b2220c225027d10fe141816c886f46940a5918e884f0fd453d441d905a162220cc28525d510463de888e87ff051c0a78f7a87fb4ae444443fb8a5614a4376879b02190fde0cd8cec878b283c2df43b9838a06b21dbc4e51a910e962388c1725a10e5e06980808723051495d41d3839a074c023424f8756093a1c6c04314a60122160c2c1030d0dce132868686d3098c228938486cf030c057432588de10da190c6b90d290c7698383e2861f08640cf424f8722093a182c381161a168a17ec6ed0d550bc6178810485f70454089807e85f312fc36742e18172127a16fc9d10c210b6e23892d085b3066c3ef42d38502424a168c19b1cb50ade0508391074e0df215ac28725110ace25d84c306fd0ac60a382a8855f05140a38f34855711c41b742a9845e04fc6688b1c854f10a41f742a183f2339a14fc099010500860418099004103e624880f90b860e0213fc417043509f69bc83e284f711c4965427783f21482139c1d9028a1d6c3d9427188620fba12bc45f259509562378a7a84a705dc5938ada84a30eb41be424f872e0282124c49d0055091e9c29387047711441a64233833634c210dc32914d107fe2a6871a813f027c64d41e98212086a0e1c53f0db907062a08770837b0a9412341b986b21b7a0dbc75906f906962f78c3c82bf) (ReplayFast.packedGroup 6 0x6342ca804a8b47147c18d8685061a144437e82fb0b46295c6308ce3179a16542a98ede8b47147c18d8685061a144437e81110b462cb45aa8b510b2a18dc77d45a38a3e0c6c34282fb022a022c3e78633144e154c772416385f6044408a816314c6297a24dc523063e1792025c2fb0222045402587fa831b0bec0c68e8884930bec088811514ae023c0468a1e802b0c3428880250dfa0c6c120851f086a0bec00a81a10b2a379c6ea842114ad00566dd8e3d1d1200546ef418d845e3bea0b1c2fb0222045452f808f011a2862025c2fb022204540c6402b8a8e1dfa012c7b5061e00942fb800d022e044c0b18e31065200ac9ca857d1b4e2a2471a854d1afe16e42a092cd1c3238e43c2817d10dd00ae0b1830f0a22146424d861b005609b47188329001a012c5854163861e003428885190c5a058c3cd849b0056186c13685a282c718b418780250bee0bec18d811702220c7c1b2857d04922a24764854d1b1e16e46ea854101c6016c72b8163029e268a316c329001a2c1230dc3150a32056c17e853d0dad0c3e18a830d0f6a1faa124c31b022e044c18a831f061a3ac49ca8cf0804f11bc9684025804e0092017c7b50491009e18d8541062a14f43cc40258f6a009a00ac31f061a06a417d81170222044c0718199134e2a6c0148b228027144428c80118f6a126a006c113022e1edc0068011002600244014013802220346d5401186360c5418f830d0f6a18fc0098db119e20d7405580110ede0fd429c82fb1b7e186c6d740138c7e1ed400a835d002500560028d8f1b160bec28f851106360c3411e84351b361084114802e802702ac31f87b500231514008400d9012003400982fb0a3e144418d81170222044c18681150f6a18fc00a823d086a009200ac63f0f6a150400a80278a9a1902012c027005e022c4f9802512fd00560028014805f045c0898ad7004a2752013c2fb022e04440898115011e27ec012887a802b0454089808107ea01fc0f8863f0f6a044405d80b908be09b46c78d611b15004e40481190fb636c46ba82fb06360c7c1868daf047205841128012801b2024013800d0ede0fd405582fb1b221ed431f84151b1e362c6cb84f91b361534008c02f0f2500360888115002a00340088a0c805f150429185190ba20e72013c8090232000417d851f0636044c18a831f061a04544008417004e18b43ed87b5082a36c46788687084236fc2a6807f03e21e4c18787c4804f1efc08b8111022600bc4c68027154900be08b8111005e00944d64801901e0d14400480f868a045c0888115136228540068d7490132024004880d800e35d2404c31b062a0c7c18693ab100700146c14801822e044408989b1004a2aaa3ffc199258e2f2a3fdcb350112293a3fcc46f25b913ee23a84fa8feb0c5418687eb853a1f623eec1711a4509462bd82508fb718fc6d547d98056144408881130a3202e424e47d380b622ba17dc2fb0fa636923ebc3a114ed1f4e08b81130f6d0bee3e987d705f607c43da8dff0652000c966880b0f764c8c22f802b04da076c6fc863f095637ca3ebc3f50c591f4e0028d7a883f0444089841f01751f4624980e68f9f29940458ce28f8b17cc3304015822e044408a89ab002a25da091c14702451f0e5d1813c8a87150c2e647958f861e5473f47c3828a052c72e47c18c7e395a0dfc1bf265104ee0cc813a8f7f044c08a832b0101107e24984970f250f8620f83e08f6f4e540058a2e8f6b044c08a840901011ec602a936b02790e4600383908f5f0c6c18a82fb0a82085a3d6d2e9000e32b2320c2490ba219023d5c35d163d1e4e52482488e9705342be86408493144412446a98a9219742d2856c8d4f066499842e182b618fc17046a3893202ea321c5411d0d18ce5328a610c6e299a009c117022a004c4df800d144d004e08b81150026003c4bf43778cd20dda1aac38314f908ae5e581bfa51a2fe20c6c08d011e2812073c111022602ea04dc54b0b99002e1aa809b037e19042fc800b0a9615e4351400b86360c3404d8239062a0a5c015845f063e062c011818d0f2604640b881170222148c08a8ebd1d123a9c71e8e090bca0c9c2218281044a1e944e98a5b1696332c96492cd078e003407180e706de002c32141bf8a220c5428c830d0d51026e3c9863f031a144418d81170222148c186822b013606fc7448ea70766066411c8e09044a317c4e7804f165906fe31981be845718cc0c68ddf037f152c28881110226146405d84990d4e06fa0c6c171031a0d5411546418a220c5428c830d0c8108ae6e58dcf1b86066c112822a8c6704440898315061a2a0431946a9853a127c01543558c7e1e4a0c6c7930c7e0b8428885230b220ecc0c6854d0be60c6c186823906aa10c40df46a3a6ce1e4a0dfc79326ce14440888113062a146418f818b037e1aa424d43558be615343c9851f06360d34332866106ba1a1c1aa86a30d4200aa0c6c5230b22335c0c642e18a22044408983150a320c3414c82e10055063618685110b221bf40d0852307660c7c0d487930a3e0c6c0888115048206345268b331922317c0448e111bea18e436d8227191a38546fc8cc50d05063618d830d0482045c08883a10e963b0c0c68c688cdf19bc0b547a7833211ea3cdc329064e3ac2320c2970c811e6610b82fa85fb17cc17e4795829e052c72645a39cf2))) (q (q (ReplayFast.packedGroup 6 0x4d54299852d06fe0ce419583f107da14cc0c2426b8be214f43178153010609ac9c340f1838a03c40ac4731838a069c18481608e4b19a46ae406d839e01b2387c2150aee17ac06686308e17099c0b0470580b60e2418b470380b60c5a362c33706720f240e0422b82e208aa173c0bb05ce02fa34fc0d30f920b9c05d46858b7e0bcc03a4641844e0dda31fc3130632085a0dcc52d092606e41f9463387321f92307ce710c1d09c620482708c5b102469b42c38586020230dc369010106e6296852b092606e41f845c381a61caa2d1c327071228022ccc2cb01090d7e2be835e876713941d942f385e61be22b4c403067614b464343d783a215a41eb459586c62c7a2b0c52b0fd11176135845d27090b9e17381048a47130c1e8805e8a3f193444d422d879208b228cc6f72105144623792ca89734b7c709834703b64c8c3048694895f100402f44a38a5614bc5f2449b82f61e2c347816c88db053c2b08888886f0df4031837e884715ec20fc39501ed06be20381ae8837480c0a79198881b3ddc7c181f91ec90fae21b8145029e476a0cbc177032d0f861d4805e878b11c4140846c876f10bc02f436f82ea0024676435f89060dfa191c7a50ed202ba132c265042d0c7e20482308637139425d840100be018c257431582824cb404b430f87421d1c1b740698b9201a4997430d829a1b5a182cf551f363da47cf84b91f110bee2f9857909450b861e482bb86c20cda159c3ef076e0fca127cc5d02d9039e29c83370732039a124c46f0a49091603f808103e20fd43f1423184620fba0e1c48300bd002e00581c28463002c38241e180161c0a0e0c00b0ee906ee005877a8373002c15941b780160c120d7c00b0e6106b60058750831b002c392418580161c3a0c0c00b06bd05fe005824e81f3002c07c4169801610320b1c00b171104e600581808237002c385411780161b1208ac00b0381044e00585c28223002c15d40fd801606e207bc00b036d0076005801c81cf002c0f040d5801606ea050c00b02fd022e0058168810f002c08d4067801603f2031c00b01a9017e00580a08097002c02f402f801600a41be838106561c941a64025801600a4012810680530e3c1be40258e4a0e02008c46f00cd0036118821a8017002c22f80e68017009417d80630116004408b800d06360444089831f061a002c0d3813902c20b74021824513462c2446b8a97160e000c01487f71b4601440174011882e03dc08982fb0116105c0088111063e0c340d78087009602ea043c31f063605840898117272a00440888315017602e4043811503160b7208ac523063e179c18d8161022e04440898315048a06144d18b0916422a5c58d8249160d018e031800b0272002c18f830d034e045209cc1170226148c28c853906ba010c1ce8336822b045408b831b02260c7c0b0804305ba09144f789791442288c9cb80291221041e2a3934c80c7105c0088111022603dc03180b881ef148c18f830d0a960eb42bd834d06ba069c1e2406384da00443e88113022e4e5408a80a3001a0bec0888107063e0c340d68139092e021c0b188c513fe27b44ba89f10e02136402680031aee37546f580f71b46202c447806308361a543bb932309621cca0b1c087063e0c340d6826d0226045c9ca8111062a148c08a8323031617940c681631432280c5028a1f049300a42ca8dba831b148c18f85e5022e04544c3897b131625f44c485950b063bb20b1c3150226045c9ca831f0316003408a81630052231c691416380221f440898117272a003418d8315063e0c346d18cf1009a0ca458541398226045c9ca8111062a0c7c08a8985142e27f4528818b009a04e4521404b8a72151c025402f86de36ca012c011005e1f440898117272a009417081630492016c20f801105f6045c0888113062a0c7c08a82ad0fb206343e0807f0c7e05d40ef8185138202244d24163801a058a170c0110fa2044c08b9395001a0c6c18a831f061a108c678424980221f44012805b022e0454008800d130a125c21180110fa21f641368115022e22a400687dd12f605ec766402f8f6a1e6c00581170226045403f8081008607c41fa802f1baa36d412484ab0f81092675881150226020420a807f03e21e6c00682fb06360c543d782171d3a2bbc5128ed104520b8476b423d8862340a0c6c00d0845058e2118d8e827300a46d140e781ce0042017c00d07c1009600684231ba900560f88a58802717e41f5401182720c54186877d0a2214640088013004a147c288831b063e0c3c2488435005e00542a3816103190056009830f0a22147c0128491086a00bc124852d002a012e1ae833706e20d3200ac5110a3e009424884350226045c9ca830d063604e411e83150a460c7c2f38163035a062c0b080150096168a124c013061e124409c874b0f5e14d2017c523063e152c1d6834d06ba0df4507832d0d3e14d2009c139002615f401741398c7e04e2122c7951b22360c0a38d868273144428f80250f6a10d400682fb0636148c18f830d0fea17ec1208159031a15e42a58065034e283c2df839f075a1e6c09c82450f2a35fc6bb85991b0d091617d8111022a091209cc31f0636056417d804b02720924047808d272d04e609c87951b0d092617d8111022a28c40448b16831b0c6c18682410a220c7c37e81a9093629e40b185a30492) (ReplayFast.packedGroup 6 0x182c35c81030f81148e0299010893b17d418f442da5520eb698b88c6848f0214123808085d70fd40ec4251a23e49cc85891f7013248920c0c48510f500be12883ad0af60df401783ad0a9615ec175834d07a22a2c24281810a4610ac179c2f30fc10bae01783ad0a9615ec218842f08522a2c41083d30d0909461d68a8b04a200bc1d6854b0af612f4175848d00521ecc07e805f0fc20d3421682f385e61be42df830b19b50266141809885d7094425e802f0a96127427387b305d5191e11786470fbd23461178d1d0c8f3344323461582960aa2241c54b0a360f4c1e8810d25f900be1d6857b06fa0e54017423b9e5e06647bb402f8a960eb411d824708ce00bc30a84830585091e131824684770eb42a5823b062200bc12380828fc71bc402f402f8a960eb42bd802e84770eb42a5857b005e0eb4233857b0106021411d817f01be2dac26583788f670d7429c83390d0315ec1d68024896b048497142cb81c6066418a42a78db601a2081c103096906e60a58f1282071ecc2a782cb0a5a14ac468901d0c0206e47f888d506520c9c7f09031205200a47e8810301c6244481e866911c21a043f182a69223017421888d9890a11f4257861691ab3f4446a87b283733f443d981b920520c9c46a41b98f6606e4818832911ab4044353c1470d4d1ece29c9038861b0c9c96642cb85963c7c00384b485970c341658c3520510c3618684b5000223443d68f1e861b0c343d992ed11a212d40fc8539024e40e40a78f1e861b234497484b4859714b4295852904da0a041418ff1207e141c24b86b3017e0b2c264830c91a7066441d48d18a7a40ea135c20d04d5231e9948b4317f123161038b6e9153089c14181be848707e412148a787320cd2452c45110411f0e1ea806e8e3714b412e826303d50d560cc87c28087010c022817106a91386296852909c21c6c0d348a382f6159a450cf6b20e217247fd806f000a016c45e8b04913f19a4649414d8afa053244cc6070c8909e6193838902f609e244bc14b1bad22561ca83348c0b22543028c450c123152302c6070c0a311a44acc231842180c60f4893800e002478b46bf8cd2108411486bf02e51c6e184871a91230ca455d424382ee090a0dac2270369223e14080b0910f11c428447759cb64a2c3ba46638742198a0dad2f5036909ce0fc827291070e0c1d24881873e21a234cc54100f6083c9c383388adb15cc34c856c90ff052c6f8468d8d1a15b230dc61b010921ee23e805e90f307e441b487788a606b243acfcf02ea41c216fc2830d720b7a438c1ed02221dca435c0d30d3e02ec28684f304ea0cac1a64837829e001c093430d8a560c32354c52b0d51137e19484de8b5f16bc41b441b8232106a387c53f0e1d13ee19384fa84d71054135473f851e1cfa0c2c493030908b625e822c85c314e4170472d8af21cb23bbc4bd0eed148e22985228cc31984276865c90d30c9c96b466d87b219b2431c04b0272055416e48078652201a3fcd159044a45222ecc4ef03c10f0e1ec806e86a70ca41c487f881d70f0c2aa85d901d60d4a167c2cf1ed90c8e140832302dd1ee63dc817502ee3f42430c4eb09da171242cc19b218121561408b0a909b089c11490fc909710b402f484382ee3fea41fc63f27010b3e0bb8fb0837b0b3c0de483d833206849014837a19e089c86e483586521d74293482b814230da14bc2e50e660a5a174c4ed05d1179e0e685e6904312f4271805e903f0ca454741df83be0ae49c6481d89ca120c1d3805e82bb05ec0ae481b8a9a10c41a642df85be076a3ecc7d91033122402f461b8c360fba208c41119ed1ee67e3817b20e91c261d087b90e11018634d8060902f0eac1d3805f08aa10aa40ac5c9069e184c4798ac890271b2c2e4933687970cec19b83cb03811fee41f8a71107909ee1c1827a85d714342bd87fa8353071417581a8902315042db480f81a6010a406cdd710134a3498d48038a8e0d7429c856d100311543d547fd87560e9c0e086c501fa0cea331c1a1181e32e4331459982a60cd42648c9b0b321ff23fdc3af0fc11fd62948338887b1c0421e441b8fea106c7c047f5828a051c7d943f983f20fe23f5d02902ee3fe2043c087091628223f4c38f00bd1cbe397868108020ce23a3c57d252a1bfc99283cb0e8d1f8e22a80d11a9a07aa035c67b0a5614bc03587dd8ae607440ac47db86521dc60d18a8480530e9c014462f842a15dc37387710c5d128e18c889b0a5e14ac25181d10ae51f661f983f10fa310bc201805e8f9f39c453747cb8a82082408881ea8ba717e429e831e85fb1adc70992df0af217cc37682fd0d5a117c13685d326451f161e981e08f8317f418f47bf8bf20c7a3dbc53d17d91ed699283950a560df23d7c3390f3714b41f74799871e07023cac1430e250f861d883e08f27130c02f477f841a260a0e3c579021a17140e384e08efb0824561477b83d61dec0f6475b841a1d6c0f5877b84da08640df47578eae21d2152c4e3093d02e617182ed0171090e1418242851308bc18a41bd854a075c0de87cb05111dde27283c900bd116622c86828eeb0ca438a475189d607823a5c35d0a8e14e421885f5069a1eac18d83f283b31d4c96f81d882230b8c09b813504b604423a3c57d02d20cac245837e8e670c1c18981a6885717d41f883ef08fa10ac02f41858812)) (q (ReplayFast.packedGroup 6 0x1abc05d829685d30ca4193814d01060ac492282170a9615e403a91e7247e0314921923d05d204542a087e1013613b490b81e1069e19047cb42e9864e0ca491e91e7235e051c85082bf82ee1ffa158c2170af2020c1948327029a479c91f85f302b62a242a0923d235e42840cc81e8842f01d40418329064e05348f3923f2482085c21983451f2e078429c8541247a178409585c9029623ca10bc0c5042e151c29c860306ba226c18c82690bca15c210bc329064e05340419245248248fc0629243247a21242f0836c83d30004375407581060ca4193814d23ce031410b8075248207a40d190a080eb17cc2a686ed0af2056c03283a900ea17142ef84e083d30c9c1948083029a085c88885f30a9a18d41da923f018a490c344841724823e5c85082b1247a172443f814b0f121e34411933f1776156c2ce86670ce61b6432e8219062a038c0f491650d82162c2c48171071618cc81242b1829a020c1ac853908da0cda10bc51b0a1a10d4041c417018a05342188083085210bc37c805f08120ea42bc85f90a9614d4193835900561504424812b066a0f4c03a87a10db2064412c82172225096612c89691282155447a425984b223b42a888f284b3155c2a9893e842f0c9c927864723d1063e0bb824e810717e432180830a561efa06fc3590671020e21784310bf2031415f83e90106213c17486fd275e0c1c18480df022e085a06fc083085e10c437e80c5061217e415f83e9085231ba041c0c50bf210bc21882bf06be1ab40158429082e03140a6843107d2045c424842f00be0d64453818f270a12540418359114e17e415c80df0c35063e19383190622178c0c784a9089a096413082b12226493c22891e9045e23f2158c32709d60ac48dc919121ca18547b442b18a2e05f492a91eb0562445228bcfdd205a0ac480544eb920e24242a988e689530c4418c818f0bc60c9c929924d24b246dc81585c902fa241a226c3270c0a1134228866924aa46e40be902c88a349248d8817d204d11364ad89230c1225ba1afc0c50bf210bc21882bf0852017c1f483590b310afe22682be829b03142be802f029a0d7c2fc842f08621244546844d85d231f21afc14d0afa00a42b0814d06be15f40148655005e03142e98603089a112c22888950bc20ca403784eb095224fc46588bd00323eb43348faa89d70ca493390af205e3e9402d85168953193425485c90cd249ba254d2750cd249921afc57d029a174c194802f0052180c2f0896906be017c27584ed09de119c4aa897111c2164c859912101c645c21afc329005e15f401480c5029a174c30185e112d219543268417089a112c228876f12822334254835f02c601bc45f80191f4e17247d244a9865249d4932912123820ac48fc435f865212a488e91bd215e47d47d2814506bd12a62e485550952447c15491f68cab10cc425464da4e249dc2e492688c07151c1ae85390d19174e014844f0ac3017c27181b68a2f22dc30386031162326c460435f9be208bc669420b86ce02120a6c39306bd046e19d811b06710316062814d02df0d743db414d8bda05bc06286cd086213b40a686fd0af228b20a6c5ed02de031436684310612145c29e85350d36101c2b040c5829a05bc27685ed064e0ca491f80c52482213c10586550a8e1bf4174924523ce48f418585c90bc624a411381ef242d082e0b7814d018a0ca419392410a7a13b42f685350d36174c0b4846d0415174e2b08a930c9a145c165c35d02a505be2e980c502dd070e29e874682df35140b781c304da0b2c0a6c6cd02990fe693190af205e3e9441e8702859710cc193832907f244448f390a1037f08bc0df41c382de13bc27184330bda0c9c19484170d6a15f41fc9111064e0ca406091e72142459411782ca82df17b4193832902de070c920820b08da017c410867088db0ca4193924107320f548f381ab0a46066c457420b864e0ca491f853d041605a4199c359066d082e19483271f2e0ccc3e6834f06ba46bc236923c838715f435a8029038505be0b7847b04151a762a38bdc88f70e4c3f4420b870609b41938329000248fc92091e7041646bc0cd8177049e159c23d81430b8e29e491e420b84da14f4193832903360efc34e820b242d05be136832706521aac9208f9723ce0c9c194819b02de1e7c9458dd71076051491e91af06ba02aa366c34302a51aae2f6857d0e4e0de435583a70d9a017a393c57d103a0df219fc26d0c4d02c6143833f270602c237cc5f90c8711fc6434523864e0ca48128f9700b6428221fc56900bd025604a87570c890fe62179244817b02f421f900d07f2402480a84df1fb10fe605e843f201a405419383f92032149c98e82090e26050c392834f0ede0fd43a443f9817a10fc806901507f210847ec40bd817a148c80c43f9864e149c98e838710a2086430f8fe6817b3fd480a8669064e4a94365934f104a190c29681030d72337c1fc81f1201207b405e826d201a11bc34a4643864e4054293931d2592190c80480bd201a11bc991846f07ea320a321c327202a2aec3c38ff510f23c5221fd015017a402419385410d0a406455d9317087e050c392834f0c8510fe0998171087d1a162a087be817b17f405e8541063d02f62fe83270a464064978834b0d0a0fd4393861708be105c58e8219017a09b45df810304611a1636588250cd2) (q (ReplayFast.packedGroup 6 0x164c0b443ff88120fb21f4c0e311550ee62a685f5102e0bba1b6c6db06da258431d892e876b130c1f6438b917a22cc2a888be829b0ca49368fa924ea40cc0a690b286e320043014345875600bc1b883c9036e0e5407e847b068a0e2c3b78b1f073e0ca441483a3215e40bc93291f51f4a46f40d1805b028a1ec21d1c12b00de0ee4194806f02560e8c7d390b123ee0ed481843b986523ea48fc903321660ed602d814b11590e8e19488a10b920ffc479438b87561e621b6c97112be18f44954349865249cc93c926b24fa0db493d434588020fb219cc0e311c50cc6345838b12c50aa61d1896a83c3212412c41b7871e020a0c7c14b23cd06360848168812b0b740c74083868a00660368327065206dc22584c30032020c1ca87d10caa48f48f39245222208bc04a82591a9a24a4492855511d502561938329222249148f3822f19b61e5c1858319214209040cc890e810706dc261839d00320e0c32a802f0bc2112c3e88329005e01b400083f904b2054c4244019836e130c225805f09da0cc43a8818d070601b403a84170fa2151c53c86550ec6171c1ed866700321a0401285e502a6128a00cc3270652491c91f91e71f2e4914888822f012a191400c808310da1a2c20e41b7963e06dc3b7806d05522c0c504833907e214b40f04339864e0ca48d7923f247a479c812814702fa062447342a9836e1dbc03a83270652105c1cd83390caa14b429e834907e246bc91e91e7248a490c88883ff05510d262718499085220820dbc349072a0e4c0db83b50926229416141b7963e0e4c3b783b9104206dc29583388773113c0368075065200bc32a866b0bc209649358fa5237a499493491f50db6051447c40718a560cda036c06d066601c21dac3f10a660e021afc52b06bd0e8e4b9859312ad0e2e345859312a1006645d80191279020e041894486f314a4298831e86bf14cc18f43138b260c4a19ec581120d0cce214842f08f60cf4164852b06650cf6217842908f60e9c19e87d106690cce217842908f60ccc217842908f606041bd42c9805206041bc407180da01c408bc349068a4a5429586fe80e301c40c48329031e045c036802f065206ac47d824f833614620c7c125206205d48df412582f6210a08bc06d065200bc0a1800124da40cc8e0817b024a1e0c955816b022b00bc37b90b280e304540368329005e050c08b8071206605ec85987ff23f1045e036811b022e15041368075065249cc143916f018213bc1a281e080e3045403a832900e205c40bd8a59206e0a0c104901a80e301b408d8329005e19e408b8541022a09b403a818f050e093c2e48071205e3fb41ae85d9018101c608d8329005e050c4068071210606ac37b87d31ef5093e483896305921a3c4b5418f82860ca40c7411580da0ca4017814300ea045493c9273206e05ec0c7c80d23fd046e1ac838f0155045603681430652000408a835f022e093c0c7811b02f63fea08bc4e3022e112c0c6847b06b202aa08dc143031e04541af84e308be01b4194816d0f460d1c19084ad0236112c0c6847b066504560368329005e050c00083a7022a0624127818f23823fec838817b034223fc47d82e50771093e81891bf02ea093a1afc06d06f601b4194802f028601d420b838307260e3c32a86790cd60d7c180838b074605ec7ef903520661b6c468900c874749b4938911f062a23448fb438b82da4d041948907121a2414481868b0b26163c936435f865224d449b89331276164c345926d206624e40bd80cd11fd0c060e48300868742cc02d8fa8862b49c436d9272831f00040c743138b2e2482174c2e505310ac629c87c082d30c9c1d1406d80da10240b44097864e01d47d18f9b0d723e8442480971f3105a6036842f085205a419e83590686017c15884cb048d053635c814c856305a4036842f08520a5e1ac805f06860cf419d852d07e2130412342738a7a17bc2da84bf0815085e92892490d7249320b4c76f163e04aa0a6c05b1181039e1cc80aa812f19a44b740898806252a041c019118501b60a18075064e0ca420b924700da490404192450db6444446891e68107020c1ae80750866039c193832906ba14e491f924702a60cdc92187ab09861f0c35c8523012d01b6194832701060d7429c923f00ea491c044843301ce148c0368153066e490c3d584c30d72025e36788c081130c9c194808306ba428429c923f0286105c92280890b8e176c1ed911123ce0cdc0f0822f1a3a0e0c50487910f121d5499f80970b1a038c0b8880f22c90226041835d0a8e0bfc13481531135020e1a28329064e020c922923d247e01d492381532486212435c866912de1b3c262808881070c9c1948083247a050c7cb81530a7a0c9c194843300ea0d3c1ac81690caa0cec2f584c90c5218c433381f10abe21043c388370e1e46ba062d2410b9222f2041c327065210cc91f8075248e490c35c8083069205848508313038a073c368891f118201444ab408989920cd2041c327065248fc92392430d724444184831104b6099c368892d119e022408288e280eb05340418327018a0ca4921800123ce085c2bc854b056249141748bfd1f2e485c113807504e646ba03ac329064e053404182b1248a479c10b854b0af20ba45fe9217044e0d7429c8075018a1eac055865703c20404261839d0082217427684ef10c2) (ReplayFast.packedGroup 6 0xd0419a413d8afa00041be83ab074e0702096c00100e904562c2891a821f17d4215848507e104260008109021e160c2c38946821f00044a4858512d503f614281da80cf03f4204806706690426000890b067a2402009c0010106004c194809e810703f40418409085e0a5c19a40ffa1063ccc0a590ae81fb10243cd833a818b06840cd908080eb020c03a409f8b22093a026c1c10669007e23e8568803314c429985be80270064000808300260d6400f852d065e0fbc1f8842f00be130430d401f8812000419d401380020cdc00080ab010601d400f819100260c9c294852b0a5a14f419a812b012e01342df834d10360784925404d864e0f3c1d4804d24b1025e20187d110561f64159834c810710041ad833480eb01d401482c903020eac21f4075866614cc1f7807106b201d200fc0130032007c0178333010620a4309834c81070ccc297853100520fbc03ac10907e5007e00c8013003d0136193924b1f3a47b40a59117214e46d40958477115a4874026805111ae23c427987370209013e1178376803f0c9c00f81d1009e428c0cc91e8809f0f6c0008327003e07340e982dd009e01d40a7814b232101d679881991ef1013e000832711de22b4473802d0fd5007e00085e918a500661938329003242840cc91e680330ca408a4013980600061938329009e004c85091e70332013c19383290026000403a835d020e14e400c924107621b1200cc327009e004c19480750002479c083839f00324da43a2878d10a604f42cf81430b8e29e200cc04f064e0ca4009800100ea1eac04181070b220ecc2a39111073e428402a8e2f0a4621ac8b240018026013c1938329247a4284000839b247e006400f814323ce04ac04b854b0e6206643ff891b02e2160c52c809f123d025e009804f064e0ca491e8019247e479c8509241034617240d5891a803f004c02783270652479c02783270652004c91f8f97031e0c9c0278329002642840cc87ff03d205c416e91ae80330c9c027832900263e5c91e80832142283c3cb81d123ce063c0cc88e880030c9c027832900263e5c91e87c30a46006400081d119b5006602783270652004c00c4001812e050c009804f064e0ca491e834f1f2e148c000801f0e721e4485088d323cd025e3e18013009e148c45e8327065248f4459838b0aaa22b409582690a821dbc0b080d1039204da041c075009e0c9c194801307920e641e883d307aa041c1a6923f247a152c29180c480eb013c1938329002601b4041839907a60f5453c923d1f2e148c00cc18f1159004e009801907a2020c04b401980ea013c193801900da10c4041839907a60f5453c80ff215240ac42480fc81ff14f420380de81fb49347cf805b071501d60098075012e006203ac06d00e9025e08783d106560d6c40c83ec80eb1804027832700ea10c4041809707a20f4c53c884904b2085a064c10f07da0fbc244852d01be350402f40978c02013c21880830a2a0f441e983d50d9e250c53c88c101fa025a00cc4090f5d004e009801907a2020a00cc04f002603fc218806d00ea0c9c00c851507a629e43db88490d9e096485191672226085c19c4013809e004c1ff8409097a139406440138026102421a4013820e0d3c1e8832d06560d6c0098617009e069408783ef07da04b429885330bea139c11f872f064e1b3c3f085e1029a497492d926124aa1ae4154414d864e0534154836d042e48848f9925f0c823e8a0a6d24b1f3a487492c864123d9028626184ae80270284009410f897a0ed207ec01b11ed013e1a281b706520e541c7802f020e178407e832b069a14bc2a6838100de0424207847b035a13a4245848d021e0534027896d02d2113a027c3290c9a112c02789590db60c542e4926a809f164c02788e4829b22d445e85931185043e1949033216645c4890834307d10426200818081fb0d140db80fd021212141f64109836e0d141ca80fd020e00bc1c783830212133c2f0832900020fe403781ab029a08e40c684e909ea043a11cc32921623f3c84185c90336228a0c6c32902d217247d391f72062066c3e9416992a6237c02788bc829b0ca4936903321663ea48fc817b02961ffa087c96712ba25844ac896d1186129c21c83bd0e0e0c4c0878168821306dc1a280fd021213a41c0838f036e0d1421a8395065200bc08385e101fa0424274800107060fe41d1806f0db20cb41c9852f0a6615f4066814d0cca196c17681310472002c067414d8a6605340678a93105d053636c84510c520d24198814c821306dc1a280fd0db213dc2458375086a0cb428584cf071e0ca401781070bc20e4c1ca838300020fe403783a3031a042422880cd819a1b541628a58831b1b6419486350a9a4d1c3f682f908a2063484190b32172412c2689092831b1c0422683c7116e22d445e88ab096210e41dd859303190f1e3808329021e10744a9894d078e12c421c842482130ca4084844e88a30ca415488c1068640ca084c44d0212253420e88b682131134258843902111076087804f11b6237c25884390839113645c894f009e2372084c10912a622d4087844c8213114445e88ab02121072228c10f009e113446f444fa16642e436d90b6889b0ca4326841d129e18f431b89271a9a255220ec70107761072225d0b10b9242ba21ac7f5069903f623d80fd069a14a46a0441d89ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac146916d1576051c9548d1d21a90a362fe808308124d541468617085e127a17fc27d00d60bfc0d7916d0546455a17fc5f1035e0bb2035c2ff00d50ce60a186ba80d70d74165872922e6455c7ab806b21a90bfe1588f57028a06b411790d485db0ddc7ab42b3844e07a2154c01722820a9623792cb04e70e0c60141a594f20bfc4018c848223101c0d2840b04e60a92063c3490566031c8be8111028e14f460a9187230617240cd81770aca159c3cf8383104e0f9419b40c78692005c1548381018d0aa62f68c1506fa0bb41bd426184c20c4c0db82a885db0004997928b06710ace1a482b323060bb4088d1891ec20dcc8b081f9022243721b9c5fb06ed0bb660a918702ee4c6c3ce92ed10ca3d82164c00107210ace1a4801705920aca063c3750002031c17642c986ba054c1c0826106e60b247a942619ebe09848af43818bf60df61bb837b80a63d6a1bbc00115761e1c0a2800703523354093437580a646021b9c145000e07840da90d08567005c159836d8a721efa1a5c0df01a909a6134913e869344fc1348016868b00047ac86a71e510d0e0f881e704da2eb431c863d180e2124600433d80022aec98b92a906723d747a9819b096d0ce600081451a3e4cc40cd915c86530ca489841b18002066c95685250d2206c2198d32f2516110486e432da6063d62194c8a920ad0c9e141831b80024baa18ad18121b209dc8ad4313844e08bc86842f9962a1e32176c05322b50b2611381b6858b089c0a640c783f2031a159c05322dd0aa68ac90d10043051c01042a3844e0a5e0a381ac84fb4334000822f0a1e415a134c053227109860a28227035908e600082830f59005e00080170472097c8aa8541228a16dc869425f8bee1f2c3be42598002051455d81ad0f0e086441b81f10ee5093e0008b0480d707e408840618a8a17ac33d8a3b00d61d8c184825b04c2198432e86a90a6e018437d4239a2663d5410bc001000e2c120b0c0011575008611781ac802f45ac8a28f55004205848aa8227002e459c0f4c14b0359058600b82090e2629640e4816106120c4412d8a3f03cd005e8a280170f560fd4869827d03324172010cf552266001c8a2814522d607a48aa8d1f0f221e3c39c92df19ce07c40fc9169082a054c1a7802083d33d548998007228a051400b916b04d645a486981e1884208bc68e84630f221e3c98e834b1132349a0e9c219035906de0fc818c833f00040d68be1033d06ce1889380835b000459841a980020514598418f8a7628e20c6c001033d06262a087c0829b00046d4412d8002183a00bd16506f245940969145029a150400b9155027a434a00bc0010a8206240d7916922ce185c5bb80a907ea100418d81f106e60d343e78359002e45aa0a6c12d22ce45948a28189226606340a69154831b459409690ed03130004218916b21a608bc20b916703120e1c8b44189886210bc214853d080e09cc06f805e830308240544169800219420acc00121d105360d2916908ee434a09ec0010b6d04b663d91648223001c23240a98e6a0444054411b80021ea208bc001086201747a7912f20ae045c0a581a5023644cc017913b03464cc208dc54f08be14b41f7852b0a520d94284913b01ca3524159850d0de61f8208bc539226d045600092f081ff4d1c350801281d70d3c0a940e58a921bb407a8455002503460d080bd80024ab2053c3c90f250256807900b017a405a046c17500121e9a03cd21f01324982036c001266101360bb8175203900ee00084b925e1006e000850e8027196c12f86648003004c0008082802f15342fa865b10ee4d4a009c017064e0ca400090a100363e5c91f8013180648f2009c017064e0ca4009818f00da46bc01d82dc8037005c1938329002600040a1801b18060d3c7cb923d009a171c2ae8841255220ec8f3404d802e0c9c194804d247d01b62b292b3111101360008017064e0ca460181432142004c8f387310ffe045448a403b82e21ffc8f3401b8002300c055812a802f0004016801700de01cc0e7803b0a5214bc21b8856802f006c000802d005e004c026801700da041c0d5812b121e02ac3e6835b00260ca401783d7123601b448c8917025a0004072837b119221dc04683132241005e026802f002603440d588af11d2005c09681890129005e0098001065200bc0d5802d025a045c13a87b5020e042403c801711910136000802d07560d04026402d86b2029a00dc00101d602ac2a0801b0a5e058c1e1802d01a103ae01781ab025a004c194801b0a5214bc2a38163005204ac03788e9115e03fc084805b201a052c817401b805e06ac0758013115e00b447480d1065204b40008c030212006c00b8913119209749c341099ef63e940a38f6a81a30ca4017812d002600043e682dd02361c4c60181ab0bce034403d88e9115e246c48e88c90aa6005c7d2402d827a00bc00980010352096c48a88af0782300c0b0812b0366072408c87cd14b223ec369802d0546247a075c0010076096c33681cf0156056201dc02f000206ac01d806f0786029e03880288077045c1ed800118060ca4017812d002623a448d803b122e0dec3da834d08a60d6442281ad03960c4c16e841b238100ee1ed80131236045c48c813d00020e9c1a0872b122600ec053843b021203aa04ac0130652025447d413d800215f41be813d0002) (ReplayFast.packedGroup 6 0x449438680e300ba105c940883d0511074e08b80ad090e0b4413e854b092502b600b82c503a6164412c80ad22a509a60f8883683a70b1400b8259090e045c134854d03a64634237850920cd074e176814706264a2c6f8859120d211bc1c0826d067a051c29881d303dd0bb68bf846f22fe066c187906084d30de412c8487022e14c43a6826922821b6c89b819b0652196413681ef0066086421d913c858b0de489a848722da045c8a381470a9a0584954853105da122a134c54d227d096608b825904d20a8e2a5914c84d3096408b8269092a045c12c82c505a2152c2a682a3230d12562a5915c85a3152c89d42c5890e045c13ec54b22f1096608b854d002e0964168915084b30b1413e8258891745d4674915684b316442438258858b045c2a6912f227e0b14134c269022e15348a8801705a3014c8a5426984d2122c08b854b06264a2c16884938892418a245c487022e14c413483771eb109a600b81170a9a09a21bcc379022d121e2a38116890b0b343d2447f844e006a162c2c522610df60ba837c88fb0a0c18a446d84520b2a235c22902b111361fa8000888b10846c944418012093a196c46f103d0c862378aee862b05841279317088a05b2111c2cd0f75064e14180bc825f088c189411780d644bc198821f1ea103ae0b68e21064102b6237914d0a12416204ec3ef0c3a03d2035c0eb013a01ac0568017025e045c1a292ed0326113418d88790dd1064e2318f52825f02b4035809d022e44c4189928b1e9e322411290cc81d71a24035809d015a045c0c98147089a0d1408a92ed25be0c5409780ea832744c4189928b219a08945fc9056822f44dc8bd915903f206343fc90d681d738a4712819322b502760358117015a04ac1ee801701d60274196846d06260d1494592ed08d61124220904088db00fc04e8f4f22821d340a5875f17bd0cb601f91371eb245fc8ac814508de0a0c5ef40eb982a09640758313068a4a2c976846b08823d0444b90da81d73d3c89c913b029603ac1c842f587f60cd212cd13722ee45e4047c177023501ae0358117015a04ac1ee801708da11fc23e809d04d60c4c08a928b1c26051c2fb823504b23d8c7a0832d08de08641f381ff011e0bd458c447d88fe1a2423e8d811afa064c7ad447f9eb211f62fb837688db44dc7a7814b00da066482b445390f21e1c0b0411780d6005c08b845308c63d5a229c0ad00d6114c232c1af086217d402e83ef08020aa46a4445380d617d4218801700ba0fbc22f848708fe100402f835910360e7c2924117a26a045c24e42a989ce004a13bc7f106e502b605684530552005c035827708c911ae8ad85631ea5119623282a522c606a47b14455907205820f0c2cd08d502b622982a9002e01ac13b83dd0e9a44c413b91410ebe02b401d913c815b44c429c85eb015a0e0c0f042778a72056c22a8061022a4b7c13b8463800e30d2154c45300d6005c23182a90bee005c15283771ec5119615290de88c714e40ad84630bee0d7429c833707060ddc53b8f5d07423ca2231c53902b6115689d91391a76415a229c06b08a61d2c22a406186ba018222ad16f068a4bb40bb88651ead114e3a5913488a34c5c0b041a9844a06a2056c75f25a21fcc70980ad0b5909de7a08f5f04ee3d4a0dec2cd0f21064e0a38177068a0d0c03681ad25da4aac0c98123037a05b2227c17706f911368bd844920c9000600087ce889700046ac444980021a9a223c0010b790a9e00082a6888b000425a435580020d5221fc001257510ee000889e887300043b8443580022fa2215c00126250e1e0008386884b000442a441d8002301220dc00110251066000841888170004408440380022efa1ffc0010e490ff60008bc880d30004034436f80020dba1fcc00116150fde00085a887e7000458943f18002111214fc001053d0fa6000859a87cb00042d942d980020b621ebc00108910f560008520879f00042ea43c78002111a14dc00105350f0e0008502856f000415b43c18002275a1dec001256d0eee00084aa876b00041fe43b380020fda1d3c00114010e8e000851c87230004564438580020e121c5c0011a790e060008bd4843f000410f437d8002217a1bdc0010e290dd6000871086e7000438c434980021c721a2c0010d950d0e00092a486630004293431380024cba166c0012599000e00080028597000497042b180024c02150c6670c1509f600081471a59098640482d0824f05dc0cc856525662192035c06b024e3d420b7c3f50f55049e0358217225d031e22f83fe80d70004063806b227e049c8b0816f066245f20b7d161002e05bc8ba82a52319078620a82cc82df05bc8c481f905923d82093c017018e01ac8c6913f04d64624093917d051a45d42378f6100022aec3c392a5269e20dc0d481f104320782093c017056245d47b0800108de05140038abb25e206a43c383470432049c0f881e183ce09b4986869480d709f4035826100022aec3de81e11ebe0a847a94261859607847ac82a31ea5078618981a880d709f4130834504fa0984063806b04d604ac0008007028a0f7404e801703c22aec23781a90f0e08641a1812685ff14445fa825484c301ac13e800104c24bc470987ab1e820fd46934261800205140d49331045e066482041e1800e05148c581e121bd01ae13e806b05fe0984000827d018e)) (q (ReplayFast.packedGroup 6 0x27c030836d0012001c2fc831f0812007406a839902063c720afcf190227102400e839901a9027e04f811282770f8440d4113859a01841b6815f0276044a0afc06106da0dec945815f1f1a08ec72d415f80560b3c1eb413b828a0dec94582c903e2088410c813a812f151c2fc85390e960d741a584070802069404b83d31805049e88982bf22290186127800700c2049c7994141844a06b2093c4ab00c2093c00380291e5e3cc413584711e7600e41578f352596149453d842507060e7c1fa8f3906760cd41a783fb07fe3cf2030c061049e001c0938199016a3d22093c061049e001c09385791f16152c5fe82d0824f00a41278061000e3e5c7c58fa9033217ec254874525921c2405e411d823a01b2061c00700123c7478784771e4501860308355049e001c0938471018611247c6412780c200e660180390f55030e0cc828106464ca406192ab157901860308355049e001c05180290a963054182406186aa093c0038029028201840af812680c3001c0148061110e059c7dc4061800e028c030830482830504127415f910e057a0a0c007005206a444381411f7106a600384351f35049e21a812682cf122c3d292c904e60b6a0afc4491f6505060298fbc824f1124924411f8af2019207ac2a101e900ae166802a822706643c887a5095900ae3c8802a82130ddc79c409f850206641fc402b828e00aa046ccf303d901360a2810880730fd4441402b827e0b4c21f402981f200a4026802b093e047c89a4029809a00ac8388ffb0052013401581991ed600141fb90e68053013401591a3005200e489a404d81f200ac026802f2166027c176404d80560234026811f005e057c8b8404d805605042338507092e044c249802b0282049c24b84670a0e044c2be8199009a40c42b2879f2516396c3618491094a1af481a404d805605040268127892e119c28381130072049a026c0090099057e1948f568283023401580f920be0dbc7f6411f88ce125c1d5869e805705fc01540578cce197a015c02b023e119c283839f0792015c7e384af1ffe00bc1d5843908f60dc47fe4057823e125c01581410606015a0a0c4950971015e015811f08ce0e7c2be8057000a00947b78f710fb63db208fc02b097a3f9412780051e9d015e233839f092e06641fc86e300ad023e0c6811f035900e624b84670afa1302015c4bd0056050401c8009000e00bc78f808f1e4100e601c802f02be3f0c0d48f0c82bf0a7c7f183291e1d00e6283838308ce125c1d582e7018605d401c8372828309840a08fd7053e3f120a0c02f02ea12fc026c175059a06643c887a50282059c0eb83bc805715f40158467092e0e7c260802f11260ecc7e5901f009a0f0a015c4bd0afa00bc015815f04c300240038f1082bf06642be877502be3fa41ef8fee80573f1482d906302ea17ec130802b20c10ece0ba845b07664262260c5fb052a130427886b488b70b340cc80570f4a038422d81668983187c14a889d0181015e0cc805706e512fe08d9062897b0f7424fc029097a05fe24f817e897b023411984af097202341d6802f239912e60179076895f00bc80043eb800a4012031c005049d00a6046857d005200bc83b84af097241ca014c029011a15f41aa802f2352018c8d29295073e10e48d343ad82f60a221aac5fb00df0c4c0b0928b075900a6253808d0afa0d548de90711ff600a4017819903563dac095806f029626f21aac4a7011a0fac8368ff706aa00147b343eb805e02341f5907320ee12e60cd84b582c24aa441d8f2a87d717ec046802f07d612d40028ffd200212de0a58424896b00bc0468f71033212c62fd84b087d71d74254435586aa0fac7b344b1829a2d0c05e44afa0da0f7e2a38bfc84170fd41ef820a895b396c2b2922c852317ec1484491a05e17e424844ab85020c52248d02f09224d52254c7910f4a231a249c875088e3cca169c1f105a50236046849302fe15f41ca835b06fe109e19a845f084d018e2be8062893f0e541ad840f0669124e046849f0012001c2538f0d1e3a066424944a78afa009629c87ab0ffa009208ec11d0511127e41a808c892b1ee408d44939cb64aa4448448b8332159215fc147057d10d60bb828880c70e5494a837f0a72018c19b4425833601b21b7c19906dd0e060a3833d82ee2ed41a242d384320882119c2810243066c05e408d824203e4046415f82ea0f5a046c15f0a9614c419e82d3011a066c13081751e3608cc3a742d38a9a151c2a5902f24ca49a40ba931b03361e7c94587df2239057e2a3854b0a9a0cf4169815e811b40cc04690b285a700240038f1a82bf0e041698425206649dc0af92ef17fd10961ea8b8b216d0e069119227203605d4130433d8afa14a40b142d3a4ca2e2c934423383e208ca13ec14706a9048613e80f9024216e42e882d3171616ac89142d3a4520b6488341218a720482093d093244a049c7c5412184fa03e409085d10b72066c19e80bd08920b4a19ed26917f6488a194c007028a06f46f8412183360484176c4351e6504860cd852d05da07c43bd832904c204841ea4329a4463e94003842485db066c3a782d182120afc7d34103828e023415f810284fb09f407c802f216614e42e885b924ee193c91342c582ee0f5a13ec27d005e03e485981991cb61e34955856524d90a262288bca84fb00bc93290bd0922) (q (ReplayFast.packedGroup 6 0x49e872801d21e902de1cf8574814343d409390e4810706bc09880a10bfa152c3e0840901064d54146852b0c2e186c1168a0905e60f4c05b85bb080a07ba00dc01b0bfa020c9aa838304ad039e1ac80e6822717f4089840901064d541468617072e0e6445240d788ea0a1c201401b8036035c2fc86f90c5a10249aa8c8b0c360b0c2148b6b06224e1206bc1130035032636b86ae8113411c84e909905b241fa00dc365003601762a6874b08ca153421881af0e9617d402e83ef09021224200829f00260d6440d83e10df60bbc184868681033d8c4548f608057089c0cf401b803600ac0b282b3208900ae015801b01020594205909d03d23cba040c02b0102059400d908f211a41fc11483c1036d020600d8c351e5a00147e4402b803630d41b2804f0042102404180c90f560e0c1bc81110102001c157802b1e5d02063b0907c8043008461a404f84763cac0028fc6804341ac0038f2c803730d4010801b009e443c7a380051fb62bcc06483830ec2434202cc64f21bd013e01082bf009d0146113822b0cad013e027801b004205940d791010a821cbc04486cf047e440c87d90f921fe1ae43348ceb15e6032406b85ae809f006c0108c350a8200f45798051009e0e0c32b82270b5e1d84896404f8a82020201ecf45000a3f6200dc01b004230d41b2803d24763e540029023081203243d5876f02224794918834f009e48e201ec021057e006c0108c35064615040448165035e1b3c39791db23c60d947bb91dd23c2016435c81150cd220cc4f4860d08122bcc01e86c8864730d40a4cf77000a402200dc149044a006a17cc657010310245798051058e4b9c34c8080829300840a482f90a820d0c08a92ab01924b7c3e3915285f330d40eecf87000a40620a4c021029205941b281dd241603248a8811101c60a1423a937b2425077611481dd036f0d94064914902222bcc8a782cb08760e0c34892ca82cb06bc0508270829330d42358f85000a405a08ecf51000a3f9a010cc350042047487180071e8d047608e814921e222a48774149800e3d34047c227011d047687080071e89008661a8021036e052408e91a9235a46ac1d081a305f21f7a0a4c165029247440ecc42b09a905261b2822503ba05240e940c98812020c423839706d203220a4c4090106032420b81d90229008661a81af014206dc0a480212356469411781ad02963d9a010c1af0142001c7c980211f1905260d780a10b22059404c8e6b23aa474c0a491ca863f401c0028f74836f30d40db918f000e3dda0dbc1b7233e11ac8ce42d788ea02c20dbcc35035e001c23e8fc1045206dc7df41dd81c60a1423a81dc8567411c829904d05663c9a120c7910f4a173a0f4d095045e07a207fc4310a9a17e45bb86170016025c2a0840101fd02762fc8579031e027209dc1350eda04da098c74b027503b60c085fd041203b40f582e304820c4438d829d0dc204c2162c1f10f290afe2a0809281cb083c523409d8a9632042fc8431013a039209dc54d027612720d8c3a1036109c616281a505a609c4083413b8bea10c402e83ef08ca1204200832f027509c61e682be814306943d580a10bb609c2050c1a50bb6028206fc1f10899035e1c1876080a3102404180d71a82037c1db80c8806f0b5c1c48b7500a200da18ad07b00a641d2072c5f501ca0fba00ac7bb0f4a0a0c0b681db02e20052187c50923310c0e0aa86e485f7484c310921485db0ea424142e7805e0ee216dc54f10290b562f8875a82171bb408540d78a26035a026c119009903962f980e485a7146c1b842d18bee21c20d2c547034909c620087d0819b132406642358bea09c200fc393003d00b61c7802c838f17dc11a401d82320072085c549038d029608580a4859f14fc31742c98662087c7c342c58e96151c0d781a5085e0d7429c87c518050afe2a381a50c06309c18c86828143041c60183b101421eaa150c2730b9507ee0d0830e81af035c0fd429f80be12041f684c705cd07de14384fa83eb3dac0028ffa8293089c0c682cb070e10ec0d681f703ea0b5426c8149087902ce00e829f234641c400e8313251602cc873429f803a17ec0379070811b17ec046421184224e1a13ec47104c329ec5fa92ca82cb08940474123890a110a00ec165003a093c00381bd1e6a0abc09141658052093c0de8539000e3cc479b817700a6046c79e815b1e71048e18a806d068a06b40eb816525da048a0dec24f023b066408e4141855e112c7864103837a1b0a06ac4471e6900760818007003a3cbc081801d000e050200ec1030052007412c80d50c3e0a540d4823b800e002478641a9985220c4094c48f1139040e08181290352425c1c09094836b15e42a486ed06d60bea0d4c27d020604a40148c35243104a6014801d04b21c840f880d5035200a400e82590e4207c414a861f214642ec0948053033642fc85e85490dda0bec0e3845f110106a60a3843e82cf08bc00d4141886a3e3a05fc0d7017d040e61a810281ab007401480d504b104a62b28177164d040e014801d04b2040c84885fb0e42187c0f88219214a05dc09487812516365408f90a6820700a400e825901aa0b1490d40d58c3e086400d409f87421402030c147028100ae79d81b51e79007610b801d00c200ac00481131e1900ae00e80610052025c1578f351e4e00ac1d18f2e803b) (ReplayFast.packedGroup 6 0x4dd211ec1ef04da06fa11dc421022a0cc4709821f07ce3cfc2378f3083b700147fb40af850202bc36e81da839f073c407423588de21a2108c41502a6211c10883968463061c372422d8dca06ce0c382c1036508ae18c883e844f211c22b86e084473dbc0028ffe82cb05947b441598742056210ec1770b1d07a6003875c83bb05d481c41bf82ee115204cd247013248aa0dcc2bd270106de1168570835f146c33e83630d1902c623980b083133fe40bd91b282fb0d0421341699fea3d940a2919682cf0e6415d4165800a3fe202bc0570c1904a630f8c2902520ab20afc3eb1ee50566002805b11160dea0a6c28108e237120a3c451096505162598005090904be0bd8c0e823b12140b640d9a516225a047c39501a6170c9ca8275252a0f6403840618736036202cc08f00c2016404c811d000e044e001880b0fee300c3d5838307ea044a090c417020d047600e82a51f81018602c808f042e3ed40308f4c811f023c02c411387c6140420b811280b3118c02c8f8482270e7c083405988c602647a281131efa016435f8f871f06045e237853d04c1044e0ea835d0f56054c1fa840d0ca5016621086bf1f0617b429e841500b1044600282cc8133006c088919321ce41c404c80b3238d0446231801b1ef6007423e8fae821f135c87a40ff845210841a482eb100d023e047824e815b045c05682a281db06640c940c783320efa061cd3b229502a60ba841c806f000c18683750fee1e9439d803680630e8420e803114ed02861f29190813b027c9648240811317244514083827a412a040c1b91ff901e60bd85a280eb052c036405d82c24aa41178d1d067204ba02cc229031a18641c2405182f6046a00dc2350142006c07680828037006c087805d00b2006c017805120c6017402c805120b6017402c805120b216bc0a6405d80b2006c017808900b2006c017805d21922134050829e80bb016402e828500ea414c158904480eb0a1423684d12119017602c805d20a62e2c822405d80b202843634059803600bc041818500b201748a6915d0816436a02ec0590036043c0c2805d22c2450c0f490d080bb016400d833300ea043c0c285af072a1c3403c805d013a05a40028080813b047412740598036043c1998075072a1c340178059013a02a4886923523be0a1c0df40a98152026414640a99f02404c87e920f000a088a04ed283242211fc91b4059803601d41ca8059013a02a4143812081530524115409d850a034202cc01b066601d408783950e1a0614041854100b247948118f95000a0f3a02cc0970b560164896409783ba093a03cc05121ba437c86888a9219d01767f38fe901323fca028c1850037020c0c4801b00a2424402e90ad0506014400d909120920fcc840405d80a2006c02e90ab20924244041809d047a429c00b85ab21010176028801b2092014400d909104520acc00d8051212208a4041805d0a96087464090a90a76428c1c382cb082e0a0404b405d8036014485382d921010146041801b0a8201e402891050bfa06bc054805d046244640f8911b02ca0fd4000911280a301e400d8051046a446a028c0790106150400d805121e901e604185410f8201e202ec08301fe017203cc01b01420174061807923e1030e00d80c302c24aa443991d6818702840418541003608a417c815923e502863428082812f340c00b40698db201a2041c083012e01d41ca804f049d025e63d801b010604c402e90ab20de428c840814702c24aa468e90488107020c0508097030a00bc03a810f018e0e5406190ef239e07648d540c38186438c11390ea818700a411783fd227647448d484af1ee2001411d40978142006c04b82352371025e63d80968143020c050802f00ea043c0638395036e06bc08880c3246a224c1ea922e822301d41ca80c7005e00740d7811108fe4434885910f2212068c1534111805e030c44981e90289030e061824e8143020c00e801b00ba0284088921f0bfa0ddc7d0411198f6007402e801b249e06bc88d847724b90286041801d00ba059404bc0830036059c0504083812e031c0888097018e020c00d823523e1031e016833311b22dda041c63502ca057c04b80c70226020a063c01b02be025c8f68161262e006c8f986db23d217f415f8219087606bc8f74097812e031c088810f2339031e04b817d030a00bc199870d2332463c8cf912f21c21b6c14280c7082105f604b81118036464204bc111012e01d41ca817d021f0ccc03a870d072600b4173881b0656043a0bec441202d025e088809700360174930921f035e497411c8fa0812f006c04b91d723d206bc8f7817388a63de2088c63502220614017833300ea0e0c1ca870d02fa05cc0dbc1af04e105ce0d7817282fb453490891df202643f400481b682e7045496f817323b640248ee817d071505ce0b99103219e106487f41738c6a05cc17d914e8223044400d81af0c5a475c8f9832723dd04461bc82ef18f61a2431a801b02220a1c8eb831b23dd0bce143862685df006c8f9815f8036093c003800902bd0b0e1bb8f30857f0cfc0f742b382b242b2115c1a104550a7e0ac90ca851b44a4454912a828b0b343c88d1d028a3e4212bc4d12085089e11383fc836f0a140db423b850a0fa2116c4590add08ae14383f884470a0c0db41e9845e0ff20dbc22319ed04c6840801d20dd)))) (q (q (ReplayFast.packedGroup 6 0x166181813280ab150465e4053801e15042a3835d0f56300c0a9840f08264e1411f85ff034a1a0c3ac83d30ae615b42d3839d037607441f085a501b60d34025810109de0bdc960803e809f15140d7403b8036026201bc01b05d900a608c805880230854065400f82ae0392006c549000605dc245836f088e1e943ce92c9263a4cfc007800d1f4a06641b2846f0e9219bc1fa839f048e3c747a580d305ae01aa006c2730019003e7db854906ba300c3d58f250986103c1cc83e10caa0d32006c21d25a21ae42378faa8007000c006801b20e10036006800f0a7a000c83580290262054c83a83151e560d740ad9073025641dc0a582da801f000c835800d0052003c836813102c20cc4127876b0f7a4c7402780dd20ae11c40bc83f5015d003e001800d001e41dc001906b033612c2007c00d0bf6000c8358029026215e408f83150dda02f40429056801b000c83e906b001a41b400781531e560d3c1ae9073022e41bc25c819b08d241d2007c00320fa41ac007906f04ae12e2007c00320f20a0c237803a801b000c83e906b04d6003483b819b001e41bc83a834325560ad45ba9057011e3f1a007c00320d6003483b819b20fa000c83582a5096a41ca006c00320fa00bc837800d20f6000c08a8e13088a410a006c00320fa00bc837846f20f20f740e39075049e100c0278287001e415a001c01b0006464c059801b000600348d791c70006006c8c9834325560494311808f22690036001801b001a470469d91be801b006c00191931ed600440fa81990019004600d8003238e464c00881b12381004600d8003232606648df87051ff6003600d80032326439c0068075237900362a5853906ba300c3d584c30732103c1f08107082e195402e91c48007000c0068011006e46442be802f0d3a46640d091950e46070c1c1919701123fd201bc53d232e014c0ad8d3b233100460068003002246440179199034215f40b0817d262e3fd45ba9196802300341b28003233600448c78f65186a00147fa80dd03b202b48ca828108e2221c8cc90e101c6137c1e284db26a246741c183f5073e0bd40ad4011801a30d402a800d00060d9405a81d9015a221c8cc808500a5000e006919f000600448c8826b231e0a0c391839502d100468cf846f0c0214f41358723082a463c1c1828325a200443f992df068e16b427e86970c7a175a001c00d000646448cf90e1001a00bc8cc81a1049e00dc058912e806f3d9404780051fe9000e006919f08de0c3c006919f08de466c001918f050600ea001c00d0a96467c23783652336006c8708003011a465c03086b9006e02b2046c32d233901868cf919b232e071c00780559fea00147b24037850e0902007c54b06ca034c9c081f1064a0fd412383a90762018424c869e8007465c87081f7006e000c11a912f1fea202c1cf80d30e920fd4123400d801a040c04680290e46054c1c1835d0242068c09383a1013e04a43f78741251601546f8800f1a763dba093c15306ba049a094c723070609dc04f41219ee204848e441278346054c1a78f69236211a48d941038a96023460a802f011a006c08191bb0252074c3a686230f4a1e8c3b4931d25be216c1fa8127015e4682094c02f23760b548d0829b04220592081c02f011a093c08181d304f61c8a093c0330efe0834171829d062206e2081c26b042204a418f828311524ca429e841508de057c33b87a2816b187c14a81a8811b02340068029016a46d41aa91a10466096406e8188816b003404680b500523fe41aa82a3234246e40b28102816b003404680290332037412c8355234202d4093412983b63d9a046c129011a088a094c08d001a00a460187ab07ea042c09441df800a044a094c02914121c7c13f810682171eac2098c030a72056c0d285db073902360068029011a037412c810b08e214941a183a10eca43ac44791a882170d5400640dd81a604a4116408d801a00a40ec824904b211c42bc854b0a4a4b2c53d839f07060fd419a824706b20d6c06e87e30fc1021637685f308e215e40e3808d03fe09b40ef810b073e0ea41d882ab03821fcc042876706cd09260068355045b034c115822c83b3300c1cd87ab081e0e6402f83f507060d7429c854703b215b422e8249074a0962124c48f0dc21f2461482b904c90766601839b0f56103c1cc805f07ea0e0c2a3857907c21bc439681070b8a17741d284e3034e096414987c88243058495488d2817b0a5404640818caa041a006c0811eea06640b092a900da093c198874511a6003c8e5805506ba14e41cf81210019020605e8081049214440b083a107064aa47b888d318064722040c0bd0a960204124839f02c24c5c1b2825507ea091c069862303a50206288838308de300c0b0824f04c20a7c040852d085a128205ec1d9054e46840cc8161017a4aa41368bf9043207bc87285f704e106260c48288854f0a9c158c1151c2601c61ca817d0a5601c4992834107ea32fc54842a7844614e41ae800d082e1ff4083422382c2000c111808182c24c5c0cc8b75010201b2138c7df237105f61ca929502fa0dfa0ecc27101da47440ec90f084e300bc13840f5822a086c41982fd082e03d2151c02902b60eb4266429f81da0c7a146c5f715110a161c7839304eb07042ca805e824b46fc092828884e303b48dd4053a33a014c8cb424181c6) (ReplayFast.packedGroup 6 0xd0c143847506ae1d82049c28f03dd024614081e0811b20c437080e10121022628584e30551020e1a4837305061ac203ac0d3270101be10480d30dc21c6c9c0406b822a058496f93171109018606987170f9101661098183026d013e0bc820b10a1010610482d0805704e4099401d801e14ec09c8058801b006c006801d00060104015800d009a1504027802f0105013e00684a70083013c006804d00561504020806101ce06ec04185790a9601d2030c06b00c2020c00c8fca80a7123c07d80ba809f003402b804f0216300c1c187ab07ea01342a08085005628240538107082e086c029404f809e01ba042c40f1a8101d61d880518de21f82015c02b00a215040cf822500c2414a015c541005501be1ae8547001e1eac20786830ec605549c28c03034a0f4c0e084130a82036c2b686d710c615e41f086f1020e1d0c08082e50d5d014600680510a821b7a028c00d0a8217cc02b805100de153407381bb0a1610cc377801280df00340288057009f15142a0815b009e003c2f987ab01ce06ec209938501b619543778863020e199427282e301910146006854102b60144037813d01264142028c00d0a82056c03080508033058498b84b304da2dd40c88579068620b40bd8389259629dc3c5858d08be0e7c35b85c700321aca033c57d083d015e2f6805700cd01be1a1831325564a2c2e74051a14a429c0288fcc80cf105416740578a8210540a986e7042a3482026c5fb00c900fe1cb8699108d00ee5798541026e0b1c97340258b96054407e401f803e0d7c012400d80360032012c39500ce4a52006c00d0232015c01f400d80060094006803b005e0ac4026806f084a49b2006c00d004a000c04280890892085c03a4089a45a42ec076927e810b0d149768177086a219403acf3f08fa3cba01dc03b00ea0abc2258fd080eb0a2422481dc80770d149768177086a21940a0400d804a000c01d800d21621124931406f809a10d419e80071e6500ee001800d007606f4827823b218500ee2fb806f06ee3cda006c003004a00340bb8161086a1e1c95482af10ca04fc793822f1e79003600181770bee00ec006811b086a042201dc435058500362fb800302ee003414b821904790036001802504d6003406a40258a720d740a9803b005a1ff4012805d020e069425186748077300c1c187ab07ea0d740a9800300ea02241168487007609441d2830524ae494c11c921a8077121c0bb8085007603bc3d2879d25924bb415088651f2d02263d5841306ba054c601853914120e7436283d3020e13fc53c80f1034a19fc324851f151217042bf408582ee121c1d28447060901d63d58413081e0d740a98c030a8e01d418483190622080c0e381a7030e06941e983db186609d41ce880f07c20a7408381ed0a66218203acc030a8e14e4042934700ea15fc17083d3020e13fc53c851f01e21702042c54706ba14e40d286830fb901d62a38539268e19542bf83e1020d01060309090807f00fc020802f0a8202140358283077e031c42c404180820232032c20900c900fe01f8541011a01d4042d127027a48ca01fc03f0109014e8499227013a485a01fc35d02a601043d5841307ea300c007854104a2014c01f839d14120b841e98499020e13fc20b86490a3e063c2bf85c105e21ccc17480c1054a0f8c90d85b1002d00fe00787ab081e4e1420985470a82039c0dd80db0caa218c08386f50762139427986030afe06ac4358759007e192c17b40858082300c1c187ab07ea15041289127218a495c9198fbb074a0894089918509a60014136903f1062039c3e484e90375020e189806125163cbc84c8897212901d62a0807500c242c203ac541010a0184852406b80c2425a02bc06b000601d402b808d010600bc04480af08160c4c82680d91e4d022684a8f2f096e4262032c7cb03d9015e03a808300ae42e485a85410686045404492ab25be424c05e87c71f9e023c82f405780ea020c020809900ae150479d909b05061a940a290c708463f5202bc0750106010404c854106864aac0588479033e015c059806520c502ce1a192ab0a82023c05980bd850612ca059cfd300cb0a0c352405780ea0d144128343269e020c03285ff00ae117c2bd80f715160ebc14240b1816242640cd82b516ea416c0478fca8163108c2bd8fcb02f60e9c1c180f68083097c020407580ea004202bc21906624c7435c840307ce1a4c0eb84170db2015a04fd2c9263a4b4412687488107150404f80b1011a020c84940b1813e15043d58041217242d482583f504be424c141822505be21f43ea409f813e0234058854101660bfc205904881670bfc84840b1811a026204fc7ab0082103c209825f0132027c3d583f50a820a0c1df819b015e0f84083841707c64c7400a40af8816414204fc2a52121026684f840b20a900462bb86e700220724385408d8a82082409b87130276072412d826706120c440c581e70dc20a72032c57b00c902262a08209111a04dc0a18171035a0e9c10c838303d602ac2998436808301d400787ab18060104207838f005e1a0c301404180ea003c2a087ab1806069420983d3073a014c104813700824e02035c06b000501f603e838c810b150417f4081800a0d4a03ac41502a61b9c391821500db15ac06680f280d71504030c19905122adc036405d8f56104c01687fd0101)) (q (ReplayFast.packedGroup 6 0x21400980c500d1005e03e900b0036479c7bc90f5009e001400b91d701fe47c203ec53b0176059c00d91e700fa031c00b90f4810f107401040178a7601f43d591ed0826008402791d7002a1d642bf80872016059c0718655002e02dc0834087a3ae006c8f38f790a761a2400280a10eb218448f5817b0786008202bc03300ae4642019c01b23ce02ec805817501ba036c3d291e902da09b405d826b02a61c8c01991d707a20d8c8f98281010e005c05f839c81bb02ec80581111ef1036e05d900b1ef205d443781e90f09015e7bc80bb2016001408c800b00ae475a05dc04f23ae47ac0089191078e084400b40b9848647aa059d1d7014343d400acf790a5a005400b80a1000e048c0bb91ea802b3de400a9191000e03fc8f885eb0be647bc11c91f2802b3de4296801507ea1eac01f91e9201602cc06e91f2802b00542f685f3016647a4007807d017500560ea8f790a5a47cc00a80dd263a402c06d9322816717b42f991ef09be47c2027c04f00df006c8f3404fa3d609ac8f7806f23e202cc8f490f508420e1c10c804f23e64ebc136804d037e4642059c06f23e21eac1fa810e80df097c037403384da0a0c01991d680fb006c8f387ab06ba02ac261838307ea14ec042841523d60f848f78107082e0f8c402873d105a01f40b8858d0b1e171c35c81a5021a47ca03ec0211ef20b740aa806d02ba402a036c07d14b1013e0369191009e47c400d91e721ea3de421083b5000e201c0b791e880db006c8f7806d0412019452c80b30e25013e12f804f232101b6344862500d901be8c8804f23d5004629f801080af4644166801500ae47ca008c057002101b600b828701d605c40bb933923210196069820900de04d4370813704ce04e414780b903cd014e031900a809f17dc7bc8007089d009e0068f7a802300443738215082a0cec036815280434114010816f009e008429c805304d60384072805d2101008679680210036420c029826b01c24214198931d00e23f240b08787004e423412f800301e207cc843402180a609ac070904500424202029d07f00a614e41ae87ab02a60fd4032908100ba03b2029d07f01be014c840801b2106045470980711f92018c79640dfa10a03840088f2d0006001c0a7833d210d0086010908502de0394027c0e721190086013908d00a641fc12f8020804f006c8418635068619a406f811502c20d143b287f121023cb470987871046014c83f80f10abe0d3c0138003106e07c4079908f0e42219c82c826d009d03ce00d9083088a4112013c01b210602ac0268383004e423a078c143029e000c104871281bf4234300802f211203b48428669068a208c79680df069e15642e4908681bf0d1441190870b9234cc0a1814f00061dbc06f871281db00b401780c681cf006c26b908281cb3cb40b7835d0a72014c83f801b210617dc020833700060e0c00383a520b2038c1be8fc880a7014c0b7806586ba14e400d9083066e41141c183a520b203940b380e300ca0c7484640e59e5a006c84181df1f91038e1ae8b1f082614e419b80850a8e059c32a81070eee21aa029c1d5210a014c1fa8f2d0036420c198845325924c74001835120b200fc0888fc880a741fc796860100a6018c7e44053a10a038400d908308a629ec001845f08e21504029905881c3003484540dd800a020a06dc45f01b30164030409183e2024206ac26304ce04d2066c15b1f01031e0d286030bca0c64169868281530ebc2468a8a813f0054237809e81170f948a340298ef21c4a00ec01b21ee00a4870801d21ea00bc87e8331263a01c47ec80a9208900a601490f5003b075400e4029805e43f487d802902c2440c98b80671fb204bc82240298506022c01490f48117006c87b8331028e4c740388fd8807b00045f783fe805300f40144065837620c427487c8807b14b42a085390a7a438487d90f921fe05843c3801b21ee11bc201826d003a07b41348f448053006c17f90f6803b3d1400d90f721e6007487c8029022a0cc42298e13259243841a88541219e098422f830d007a014e3e4826d00d500a600e90f921fe3d1400890e1000e053c19e90fa803b14e41ae8f45208a007487a802f018e43f47ec803d0342016c19b8383062e43ea00ec54706ba14e400d90f7003a014c88185790b9a056c28290f30052069408990e10bb6177401e80ab0ede015426190cf0376003c02c86f1091e022c3f3405380360a9487b401d86ca411400d90f721fa0e840d0801d220611bc2d081fb21e644042bf828c803b411487e81a107420d7429c801d21e617ec87d83370706065c03290e0803b41140d083a11e8a14e400d90f702260534003803d219e438407381bb01a6014c00e408d811a085c7bf408d82ee033406a80d9011a43f206cc0cd02ee03541e1808f186a420206ac0071f02107479640cd82ee035400380cd0246453206ac17707e23d42046c177077a0d2408e81f103ae1d4c136808c819b048c1e19058819747bc19092148193002461a40c7872a300a023c3950dfe19b4023402583e20e0c01240c18a822964389813b0622340205dc54718060694619853b02aa04cc0e681b68167340418083070622029e56681e6812715042fb82d1014e08040498862816327e424c40af87120d141a192cb267e4aac24d40a7840a2dba04ec287028d024e11b80928133) (q (ReplayFast.packedGroup 6 0x303c0b88a5905ba011c0f881430012480401e920a8013003435c817b1a36106c80740018022014c0068015001202ac3e68c03069e0fd400e8019000201348ed805500da0172000c00d002a300c055834f0f9a0fd400e80530a82000401a802705ba05c400b809b010e483a00bc00d1f0a3a4c00a80530a82478c02a806b14f606341a1812d22a209bc230824b0e7a4aac012816b0042005c04a4027801a0054055834f0f9a0fd40008c03003a15040a18027198e07140e8920b0722483c39683cb0055009e2a0800d004d00d62a0800d03e21c4c013c13b04b608848f1805522a20094060401d803600348fe91f50003000416283fe8033003402587cd07ea0954029400f806a451a004c009034a0f4c3d585470706014c53b839f020e003c0e0889b00b22822004c00d00420e0c0278027001a0024026801c8013014c1c18a770742150413e800d049e00247c0806300d10026029838314ee0e7c2a0800d002a152c04d803700be014404a814900320024905405f8a82351c6a0402780360034010838300a615040138a770fae0e7c8fc854b006e021402880630129013e00d800d002a014c025805f25961894027807923ed017e288804a80a30e6c028805e8087006c2a0800d009e022a01ccf8500c6405a009c00d22860094021900880130cc498e842104520e1469386070319001e0048331000e07a47bf4009803647dc003c01302ee0cc422a824f043e00240038cae8027006c03b801304d600540bb802100de14e4601838301d200e48fc8543074e012a01cc177004201dc009806f18060e0c07485470232018401c8f81015a09e4032406f803605843c38c57066201dc00980211a7605843c3807506864aac2b2819102ee1154136931d2592087c7a280c900de03bc428804b084206d47c2407782ee00bc010833106864aac6078075843e3e02030c539054a17340254007800e0182039c20510c501b67be802104f2480202bc05706ba054c076403f8036003412f91d9002214e40ad803f07061f34055836123ee07041c480a9002500fe00d804b002a00fc8fb40358036001401a91d880b31504039850b001e0164431830b004a1eac1ae8c0300da1d8c9c28077058e01fa039c16704ea07044a5407181122a42028c57900a101be02e886f00c23d42034c065229900a6014860a80cf00348ef4065804a404a030c0251e29017680780252291016e8a3804f804a4032025c01b0093013c00991ff009601248a9404f8036013a02bc53900b900de286803680a70034009404fa3fe4c647098071012d012e012809680930b248cf80458a8209f2021c0631eed007600e90f2807f1ae40bd933b017900ee0319012806b00d40b88122806b15040488136804b00ec319880f004a00d401f8073042218fa01fc03b0c66203c370822700e60c649c2403b804a00d40698211009100ae2bc87a0804b150402c803b007e142c24787c905260094370820f0272012c0e7802a807f034c02181c1007d010e1cc804507b202aa01dc08f006a150402c801b00760a6418580d300c202c4286807304da117c00680430025012611581b2806b00d41838311040e0a2c0534035806a0194069800d00260e54024403580ca0d9401a8721009e014c01d828b0461014e02780350dc2034c2fe8735118a1cfc12e804a809f00d418c8074806b0d940698203040e013c029873f006a012a029c5fb03c600ea01ac30b009e0d9406980350a1604142858513055a1a8a01ac03500f6034c0f2404f806a01ec06985fd0c3500d601a8409072d00d61cb83f500690126024804f030d00d60328003001a0d94106801503e202d401d826d006a47dc7bd800704a500d601a8253000e0c947c3404f81a601140e587e48077034c3e4883109d2126428984bb03c900d661a80071efd005e002805b032a06740528034802b006c7c1803b242a47ec00a920d002e453c904804f233600bc009809f23c202040329014807747ec00b914f2412013c8cd8541002a48340ad809b242647847c1802f002643fc0108421045209e480a808501a60914012c0d52709005e00a920d00a64824027919b0a820054906801723f62dec0fe91e10136026490a4017802e013c342919a802f485405180170026013c8cd854103022bcc01d802523c1014e0178012809f085c7c14015802a466c0108f83000e0adc9044015802a004c0199208803f00840d08158802b007c0338021002a1072019cd3b0041007e010801f003647ea00fd2150a823e0c00f83c3019605c416e80470029007e2a08005202a482469d8013011e4c948a783f50c560bca00bc0f9003e061490a9209202a02748a74015a02a05ec904401380de013c8eb8013002e464400a91ef03f200cc1dd900a8067004c0198053009e475c00b808d2321014e00a91ef0026005c8c8804f23ae047c05c91f28067013c05940158026005c01991908027004c02b91ee8027013c8eb91e90026150400a4013a3d2013c8eb8013002b05cc8c84013a3d2180402791d7068a208c00983f50f9a1dbc1e88029031a086487a84df002a47c42a680cf0cc23de40dd805280530fd43b7834f03e2181c0144013a3d2013c8eb801323e213e487a401394f6117c1ee80130c4a47cc02791d71ef2036404180052015004e02791d70436105c8f4860101ea17cc8f6854d23d6) (ReplayFast.packedGroup 4 0x1a001c00680210036000c0058005001a003c78a80010a82002402982ff049e012401880cc801f006c000800b0012000c00280530a82003400782ff00c601240ad806900664042007c0090006001402280528017006c001800d004200042a08009000a014c13e82ff0092056c0028053001a008c01280c300d10026008801b00060034007900d23ee002400280530a820004168800b0402024c0398015228e0a4406b804a8023006c001800d23b2010c007c01b001a003c8fc8f7b000a007c029400f8036000c0068541000200247bd8041007e003a004c01b00060034000854123ee00240ad804b003600340028053015e026402d40098036000c00691f723ea001402991f90b92002469286630dee0e843fd4009801a0082002c0570006004400480050006003401081a10a82000436f804b0082064c06882870025002601680010a9a000c2a081630dfe06ec299834100e10016001800d000215040178f810dbe012c8098005010601040334001800600340008011002a03b4004817f002e00647be8063201d006600680210a8210740b88a5905ba07c40a1803d0071005e017803b1f01002601780ed001a0054025834306260454955882710660024901920f240e19a435c80290c19002600680210a82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35487 : (runProg 6 (evenMask 217) (s35487,get4 s35487 0) p35487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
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
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h34 h50 h51 h53 h57 h67 h74 h85 h98 h99 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s35487 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3688,Z6955,(R u1 Z7 1)⟩,⟨Z1335,Z4921,(R (R Z7618 u83 83) u118 118),Z1335⟩,⟨(R u98 Z2164 98),Z5403,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2946,(R Z6270 u75 75),Z2946,Z2946⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3863,(R (R Z7099 u71 71) u83 83),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u21 Z1483 21),Z5028,Z7838,(R u21 Z1483 21)⟩,⟨Z2328,Z5547,Z2328,Z2328⟩,⟨Z3099,(R Z6427 u83 83),Z3099,Z3099⟩⟩,⟨⟨(R Z773 u75 75),Z4335,(R (R Z7330 u75 75) u83 83),(R Z773 u75 75)⟩,⟨(R u32 Z1634 32),Z5185,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2463 48),Z5728,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6700,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1133,Z4740,(R Z7480 u118 118),Z1133⟩,⟨(R (R Z1923 u69 69) u97 97),Z5289,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2748,(R Z5971 u68 68),Z2748,Z2748⟩,⟨Z3489,(R (R Z6814 u68 68) u83 83),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3758,Z6990,(R Z165 u3 3)⟩,⟨Z1372,Z4937,Z7711,Z1372⟩,⟨Z2205,Z5440,Z2205,Z2205⟩,⟨Z2988,(R Z6299 u83 83),Z2988,Z2988⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z3883,(R Z7145 u71 71),(R (R Z616 u68 68) u75 75)⟩,⟨(R Z1518 u85 85),Z5062,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2346,Z5579,Z2346,Z2346⟩,⟨Z3145,Z6510,Z3145,Z3145⟩⟩,⟨⟨Z900,Z4419,(R Z7379 u75 75),Z900⟩,⟨(R u96 Z1656 96),Z5207,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2484 112),Z5775,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3325,(R Z6727 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u21 Z1164 21),Z4767,Z7514,(R u21 Z1164 21)⟩,⟨Z1993,Z5317,Z1993,Z1993⟩,⟨(R Z2811 u53 53),(R Z6028 u68 68),(R Z2811 u53 53),(R Z2811 u53 53)⟩,⟨Z3521,(R Z6861 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z293,Z3800,(R (R Z7053 u71 71) u75 75),Z293⟩,⟨(R (R Z1411 u75 75) u83 83),Z4958,Z7799,(R (R Z1411 u75 75) u83 83)⟩,⟨(R u48 Z2254 48),Z5486,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6338,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4043,(R (R Z7163 u71 71) u118 118),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),Z5091,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),Z5647,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3175,Z6620,Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4579,Z7410,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u99 (R u67 Z1798 67) 99),Z5236,(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z5832,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3384,(R (R Z6764 u68 68) u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u32 Z1221 32),Z4801,Z7548,(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z5345,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2837,Z6096,Z2837,Z2837⟩,⟨Z3564,(R Z6883 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z360,Z3831,(R Z7076 u71 71),Z360⟩,⟨(R u96 Z1450 96),Z4996,Z7817,(R u96 Z1450 96)⟩,⟨Z2300,Z5526,Z2300,Z2300⟩,⟨Z3049,Z6380,Z3049,Z3049⟩⟩,⟨⟨Z724,Z4243,(R (R Z7307 u75 75) u83 83),Z724⟩,⟨(R u32 Z1582 32),Z5140,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),Z5694,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3228,Z6660,Z3228,Z3228⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z4691,Z7442,(R (R Z1040 u68 68) u83 83)⟩,⟨(R u98 Z1856 98),Z5263,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2660,Z5870,Z2660,Z2660⟩,⟨Z3439,(R Z6791 u68 68),Z3439,Z3439⟩⟩,⟨⟨Z1284,Z4894,(R Z7585 u83 83),Z1284⟩,⟨(R Z2105 u9 9),Z5371,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2887 u118 118),(R Z6156 u71 71),(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z3620,(R (R Z6927 u75 75) u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3704,(R Z6960 u83 83),(R u1 Z41 1)⟩,⟨(R u74 Z1341 74),Z4925,(R (R Z7624 u83 83) u118 118),(R u74 Z1341 74)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z5410,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z2965,(R Z6278 u75 75),Z2965,Z2965⟩⟩,⟨⟨Z518,Z3869,(R (R Z7103 u71 71) u83 83),Z518⟩,⟨Z1489,Z5043,Z1489,Z1489⟩,⟨Z2334,Z5558,Z2334,Z2334⟩,⟨Z3105,(R Z6434 u83 83),Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4359,(R Z7347 u75 75),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5194,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2472 112),Z5738,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6710,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4749,Z7486,(R (R Z1144 u85 85) u118 118)⟩,⟨Z1934,Z5299,Z1934,Z1934⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z5980 u68 68) u83 83),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3498,(R Z6831 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z261,Z3762,(R Z7011 u118 118),Z261⟩,⟨Z1376,Z4941,Z7716,Z1376⟩,⟨(R u99 Z2217 99),Z5454,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2993,Z6307,Z2993,Z2993⟩⟩,⟨⟨Z628,Z3975,(R Z7149 u71 71),Z628⟩,⟨(R u32 Z1522 32),Z5066,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2350 48),Z5584,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3151,Z6520,Z3151,Z3151⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4499,(R Z7393 u75 75),(R (R Z908 u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5217,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z5786,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3329,(R (R Z6733 u68 68) u71 71),Z3329,Z3329⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4773,Z7518,(R (R Z1196 u83 83) u85 85)⟩,⟨(R u99 Z2009 99),Z5325,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2818,Z6044,Z2818,Z2818⟩,⟨Z3530,(R Z6865 u68 68),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3817,(R (R Z7060 u71 71) u75 75),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),Z4968,(R Z7803 u118 118),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),Z5499,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3028,Z6346,Z3028,Z3028⟩⟩,⟨⟨(R Z692 u10 10),Z4067,(R Z7168 u71 71),(R Z692 u10 10)⟩,⟨(R u96 Z1560 96),Z5101,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),Z5658,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3182,Z6630,Z3182,Z3182⟩⟩,⟨⟨Z996,Z4615,(R Z7417 u83 83),Z996⟩,⟨(R u99 (R u67 Z1809 67) 99),Z5242,(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R u113 Z2612 113),Z5837,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3394,(R (R Z6772 u68 68) u75 75),Z3394,Z3394⟩⟩,⟨⟨(R u96 Z1238 96),Z4808,Z7553,(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z5355,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2841,(R Z6116 u71 71),Z2841,Z2841⟩,⟨Z3589,(R (R Z6888 u71 71) u83 83),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z378,Z3848,(R Z7081 u71 71),Z378⟩,⟨(R u96 Z1457 96),Z5002,Z7821,(R u96 Z1457 96)⟩,⟨Z2308,Z5531,Z2308,Z2308⟩,⟨Z3054,Z6396,Z3054,Z3054⟩⟩,⟨⟨Z738,Z4259,(R Z7314 u75 75),Z738⟩,⟨(R u96 Z1602 96),Z5144,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),Z5704,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3235,Z6670,Z3235,Z3235⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4711,Z7465,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1892 u53 53),Z5267,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨Z2673,Z5895,Z2673,Z2673⟩,⟨Z3447,(R Z6798 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R Z1302 u81 81),Z4901,(R Z7606 u83 83),(R Z1302 u81 81)⟩,⟨Z2110,Z5375,Z2110,Z2110⟩,⟨(R Z2892 u118 118),(R Z6164 u71 71),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3656,Z6935,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3715,(R (R Z6966 u83 83) u118 118),Z154⟩,⟨(R u74 Z1349 74),Z4929,(R Z7629 u83 83),(R u74 Z1349 74)⟩,⟨(R u98 Z2179 98),Z5414,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6286 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3874,(R Z7120 u71 71),(R (R Z533 u3 3) u9 9)⟩,⟨Z1505,Z5053,Z1505,Z1505⟩,⟨Z2338,Z5565,Z2338,Z2338⟩,⟨Z3121,(R Z6440 u83 83),Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4379,(R Z7370 u75 75),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5198,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2476 112),Z5746,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3317,(R Z6716 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z1148,Z4755,(R Z7493 u83 83),Z1148⟩,⟨Z1954,Z5305,Z1954,Z1954⟩,⟨Z2787,(R Z6006 u68 68),Z2787,Z2787⟩,⟨Z3505,(R Z6835 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z266,Z3767,(R Z7017 u118 118),Z266⟩,⟨Z1381,Z4946,Z7722,Z1381⟩,⟨(R u99 Z2229 99),Z5463,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2997,Z6322,Z2997,Z2997⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3999,(R (R Z7153 u71 71) u118 118),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5070,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),Z5597,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3155,Z6602,Z3155,Z3155⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4519,Z7400,(R (R Z930 u66 66) u81 81)⟩,⟨(R u98 Z1755 98),Z5225,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2512 113),Z5807,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,(R (R Z6740 u68 68) u71 71),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z4778,Z7540,(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨(R u99 Z2020 99),Z5332,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z2827,Z6058,Z2827,Z2827⟩,⟨Z3542,(R (R Z6869 u68 68) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z310,Z3823,(R (R Z7064 u71 71) u75 75),Z310⟩,⟨(R u32 Z1426 32),Z4974,Z7807,(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),Z5504,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3035,Z6357,Z3035,Z3035⟩⟩,⟨⟨(R Z697 u10 10),Z4123,(R Z7296 u75 75),(R Z697 u10 10)⟩,⟨(R u32 Z1574 32),Z5116,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),Z5666,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3206 u118 118),Z6638,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1014,Z4631,(R Z7421 u83 83),Z1014⟩,⟨Z1838,Z5255,Z1838,Z1838⟩,⟨Z2645,Z5859,Z2645,Z2645⟩,⟨Z3424,(R (R Z6780 u68 68) u83 83),Z3424,Z3424⟩⟩,⟨⟨(R u96 Z1245 96),Z4822,Z7563,(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),Z5359,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2853,(R Z6128 u71 71),Z2853,Z2853⟩,⟨Z3596,(R (R Z6896 u71 71) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z403 u71 71),Z3855,(R Z7088 u71 71),(R Z403 u71 71)⟩,⟨Z1472,Z5013,(R Z7825 u118 118),Z1472⟩,⟨Z2313,Z5539,Z2313,Z2313⟩,⟨Z3061,(R Z6405 u83 83),Z3061,Z3061⟩⟩,⟨⟨Z742,Z4283,(R Z7319 u75 75),Z742⟩,⟨(R u96 Z1606 96),Z5152,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),Z5710,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3251,(R Z6680 u118 118),Z3251,Z3251⟩⟩,⟨⟨Z1095,Z4727,Z7470,Z1095⟩,⟨Z1899,Z5271,Z1899,Z1899⟩,⟨Z2677,Z5946,Z2677,Z2677⟩,⟨Z3454,(R Z6802 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z1307,Z4907,(R Z7610 u83 83),Z1307⟩,⟨(R (R Z2134 u73 73) u97 97),Z5380,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2928 113),(R Z6236 u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3665,(R Z6941 u118 118),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3733,(R Z6970 u83 83),Z159⟩,⟨Z1360,Z4933,Z7706,Z1360⟩,⟨Z2192,Z5427,Z2192,Z2192⟩,⟨Z2984,Z6294,Z2984,Z2984⟩⟩,⟨⟨Z565,Z3879,(R Z7124 u71 71),Z565⟩,⟨(R Z1514 u85 85),Z5058,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2342,Z5573,Z2342,Z2342⟩,⟨Z3132,(R Z6448 u83 83),Z3132,Z3132⟩⟩,⟨⟨Z883,Z4399,(R Z7374 u75 75),Z883⟩,⟨(R u96 Z1652 96),Z5203,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2480 112),Z5751,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3321,(R Z6723 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u21 Z1160 21),Z4762,(R Z7497 u83 83),(R u21 Z1160 21)⟩,⟨(R u98 Z1963 98),Z5309,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2807,(R Z6020 u68 68),Z2807,Z2807⟩,⟨Z3514,(R Z6857 u68 68),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3774,(R Z7022 u118 118),(R Z272 u5 5)⟩,⟨(R (R Z1407 u75 75) u83 83),Z4950,Z7731,(R (R Z1407 u75 75) u83 83)⟩,⟨(R u48 Z2243 48),Z5476,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3006,(R Z6330 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4027,(R Z7157 u71 71),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5077,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),Z5610,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3163,(R Z6610 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z941,Z4547,(R Z7406 u118 118),Z941⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5231,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z5814,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3357,(R (R Z6744 u68 68) u71 71),Z3357,Z3357⟩⟩,⟨⟨(R u32 Z1215 32),Z4782,Z7544,(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),Z5339,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2833,(R Z6084 u118 118),Z2833,Z2833⟩,⟨Z3559,(R (R Z6874 u68 68) u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z353,Z3827,(R (R Z7069 u71 71) u83 83),Z353⟩,⟨(R u96 Z1440 96),Z4983,Z7812,(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),Z5514,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3044,Z6376,Z3044,Z3044⟩⟩,⟨⟨Z706,Z4211,(R (R Z7302 u75 75) u118 118),Z706⟩,⟨(R u32 Z1578 32),Z5133,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),Z5671,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3211,Z6648,Z3211,Z3211⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z4647,Z7438,(R (R Z1036 u68 68) u83 83)⟩,⟨(R u99 (R u98 Z1845 98) 99),Z5259,(R u99 (R u98 Z1845 98) 99),(R u99 (R u98 Z1845 98) 99)⟩,⟨(R (R Z2649 u50 50) u51 51),Z5865,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3433,(R Z6787 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4854,(R Z7581 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z5365,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2866,(R Z6148 u71 71),Z2866,Z2866⟩,⟨Z3616,(R (R Z6919 u75 75) u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u74 Z498 74),Z3859,(R Z7092 u71 71),(R u74 Z498 74)⟩,⟨(R u21 Z1477 21),Z5017,Z7829,(R u21 Z1477 21)⟩,⟨Z2318,Z5543,Z2318,Z2318⟩,⟨Z3078,(R Z6422 u83 83),Z3078,Z3078⟩⟩,⟨⟨Z749,Z4311,(R (R Z7326 u75 75) u83 83),Z749⟩,⟨(R u32 Z1628 32),Z5173,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2457 48),Z5720,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3260,Z6692,Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1104 21),Z4735,Z7475,(R u21 Z1104 21)⟩,⟨(R Z1918 u97 97),Z5280,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2718 113),(R (R Z5960 u68 68) u71 71),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3462,(R (R Z6810 u68 68) u83 83),Z3462,Z3462⟩⟩,⟨⟨Z1316,Z4913,(R Z7614 u83 83),Z1316⟩,⟨Z2142,Z5393,Z2142,Z2142⟩,⟨(R u113 Z2936 113),(R Z6250 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3671,Z6951,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z3699,Z6956,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u74 Z1336 74),Z4922,(R Z7619 u83 83),(R u74 Z1336 74)⟩,⟨(R u98 Z2167 98),Z5404,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2958,(R Z6272 u75 75),Z2958,Z2958⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3864,(R (R Z7100 u71 71) u83 83),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u21 Z1484 21),Z5031,Z7851,(R u21 Z1484 21)⟩,⟨Z2329,Z5548,Z2329,Z2329⟩,⟨Z3101,(R Z6428 u83 83),Z3101,Z3101⟩⟩,⟨⟨(R Z774 u71 71),Z4339,(R (R Z7331 u75 75) u83 83),(R Z774 u71 71)⟩,⟨(R u32 Z1636 32),Z5186,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2466 48),Z5731,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6704,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1138,Z4745,(R Z7481 u118 118),Z1138⟩,⟨Z1924,Z5290,Z1924,Z1924⟩,⟨Z2749,(R Z5974 u68 68),Z2749,Z2749⟩,⟨Z3491,(R (R Z6815 u68 68) u83 83),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z247,Z3759,Z6991,Z247⟩,⟨Z1373,Z4938,Z7712,Z1373⟩,⟨Z2208,Z5441,Z2208,Z2208⟩,⟨Z2989,(R Z6300 u83 83),Z2989,Z2989⟩⟩,⟨⟨Z618,Z3884,(R Z7146 u71 71),Z618⟩,⟨Z1519,Z5063,Z1519,Z1519⟩,⟨Z2347,Z5580,Z2347,Z2347⟩,⟨Z3146,Z6512,Z3146,Z3146⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4459,(R Z7381 u75 75),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5208,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2485 112),Z5776,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3326,(R Z6728 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z1167,Z4768,Z7515,Z1167⟩,⟨(R Z1998 u35 35),Z5319,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6030 u71 71),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3522,(R Z6862 u68 68),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3810,(R (R Z7054 u71 71) u75 75),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1412 u75 75) u83 83),Z4961,Z7800,(R (R Z1412 u75 75) u83 83)⟩,⟨(R u48 Z2255 48),Z5487,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3022 u57 57),Z6340,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z671,Z4047,(R (R Z7165 u71 71) u118 118),Z671⟩,⟨(R u96 Z1557 96),Z5092,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),Z5648,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3176,Z6622,Z3176,Z3176⟩⟩,⟨⟨Z989,Z4583,(R Z7412 u83 83),Z989⟩,⟨(R u99 Z1799 99),Z5237,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2602 113),Z5833,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3385,(R (R Z6765 u68 68) u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u96 Z1229 96),Z4802,Z7549,(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z5346,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2838,(R (R Z6106 u71 71) u75 75),Z2838,Z2838⟩,⟨Z3566,(R (R Z6885 u71 71) u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z366,Z3832,(R Z7078 u71 71),Z366⟩,⟨(R u96 Z1451 96),Z4998,(R Z7818 u118 118),(R u96 Z1451 96)⟩,⟨Z2304,Z5528,Z2304,Z2304⟩,⟨Z3050,(R Z6384 u118 118),Z3050,Z3050⟩⟩,⟨⟨Z735,Z4247,(R Z7309 u75 75),Z735⟩,⟨(R u96 Z1599 96),Z5141,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),Z5695,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3232,Z6664,Z3232,Z3232⟩⟩,⟨⟨(R Z1041 u68 68),Z4695,Z7443,(R Z1041 u68 68)⟩,⟨(R u98 Z1858 98),Z5264,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2670,Z5871,Z2670,Z2670⟩,⟨Z3443,(R Z6792 u68 68),Z3443,Z3443⟩⟩,⟨⟨Z1287,Z4896,(R Z7586 u83 83),Z1287⟩,⟨(R (R Z2107 u9 9) u57 57),Z5372,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2888 u118 118),(R Z6158 u71 71),(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨Z3652,(R Z6928 u75 75),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z3706,(R Z6963 u83 83),(R (R Z61 u10 10) u34 34)⟩,⟨Z1342,Z4926,(R (R Z7625 u83 83) u118 118),Z1342⟩,⟨(R u74 Z2172 74),Z5411,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6280 u75 75),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z519,Z3870,(R (R Z7104 u71 71) u83 83),Z519⟩,⟨Z1498,Z5044,Z1498,Z1498⟩,⟨Z2335,Z5562,Z2335,Z2335⟩,⟨Z3108,(R Z6435 u83 83),Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4363,(R (R Z7348 u75 75) u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5195,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),Z5743,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6712,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4750,Z7487,(R (R Z1145 u85 85) u118 118)⟩,⟨Z1944,Z5302,Z1944,Z1944⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z5986 u68 68),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3500,(R Z6832 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z262,Z3763,Z7013,Z262⟩,⟨Z1378,Z4942,Z7717,Z1378⟩,⟨Z2218,Z5455,Z2218,Z2218⟩,⟨Z2994,Z6308,Z2994,Z2994⟩⟩,⟨⟨Z634,Z3983,(R Z7150 u71 71),Z634⟩,⟨(R u32 Z1523 32),Z5067,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2351 48),Z5585,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3152,Z6524,Z3152,Z3152⟩⟩,⟨⟨Z920,Z4503,(R Z7394 u75 75),Z920⟩,⟨(R u98 Z1749 98),Z5220,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2507 113),Z5787,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3331,(R (R Z6734 u68 68) u71 71),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z4774,Z7520,(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R u99 Z2014 99),Z5327,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2821,Z6046,Z2821,Z2821⟩,⟨Z3531,(R Z6866 u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3818,(R (R Z7061 u71 71) u75 75),(R Z299 u66 66)⟩,⟨(R u32 Z1420 32),Z4969,Z7804,(R u32 Z1420 32)⟩,⟨(R u112 Z2269 112),Z5501,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3029,Z6348,Z3029,Z3029⟩⟩,⟨⟨(R Z693 u10 10),Z4107,(R Z7169 u71 71),(R Z693 u10 10)⟩,⟨(R u96 Z1561 96),Z5104,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2389 112),Z5659,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3184,Z6632,Z3184,Z3184⟩⟩,⟨⟨Z999,Z4619,(R (R Z7418 u83 83) u118 118),Z999⟩,⟨(R u99 (R u67 Z1811 67) 99),Z5247,(R u99 (R u67 Z1811 67) 99),(R u99 (R u67 Z1811 67) 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z5848,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3395,(R (R Z6773 u68 68) u75 75),Z3395,Z3395⟩⟩,⟨⟨(R u96 Z1241 96),Z4811,Z7556,(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z5356,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2843,(R (R Z6118 u71 71) u83 83),Z2843,Z2843⟩,⟨Z3591,(R Z6890 u71 71),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z379,Z3852,(R (R Z7082 u71 71) u83 83),Z379⟩,⟨(R u96 Z1458 96),Z5004,Z7822,(R u96 Z1458 96)⟩,⟨Z2310,Z5534,Z2310,Z2310⟩,⟨Z3055,Z6397,Z3055,Z3055⟩⟩,⟨⟨Z739,Z4267,(R Z7316 u75 75),Z739⟩,⟨(R u96 Z1603 96),Z5145,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),Z5705,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3236,Z6672,Z3236,Z3236⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4715,Z7466,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1894 u5 5) u53 53),Z5268,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨Z2674,Z5930,Z2674,Z2674⟩,⟨Z3449,(R Z6799 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z4903,(R (R Z7607 u83 83) u118 118),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2130 u97 97),Z5376,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2921 113),(R Z6166 u71 71),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3660,Z6938,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3716,(R Z6967 u83 83),Z155⟩,⟨(R u74 Z1350 74),Z4930,(R Z7630 u83 83),(R u74 Z1350 74)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z5415,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z2976,(R Z6288 u75 75),Z2976,Z2976⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3875,(R Z7121 u71 71),(R (R Z534 u3 3) u9 9)⟩,⟨Z1508,Z5055,Z1508,Z1508⟩,⟨Z2339,Z5569,Z2339,Z2339⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6443 u83 83),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4383,(R Z7371 u75 75),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5199,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2477 112),Z5747,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3318,(R Z6717 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u21 Z1149 21),Z4756,(R Z7494 u83 83),(R u21 Z1149 21)⟩,⟨(R u98 Z1955 98),Z5306,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2795,(R Z6008 u68 68),Z2795,Z2795⟩,⟨Z3506,(R Z6837 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z267,Z3769,Z7018,Z267⟩,⟨Z1383,Z4947,(R Z7726 u118 118),Z1383⟩,⟨(R u99 Z2232 99),Z5466,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2998,Z6324,Z2998,Z2998⟩⟩,⟨⟨Z647,Z4011,(R Z7154 u71 71),Z647⟩,⟨(R u32 Z1533 32),Z5071,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),Z5603,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3156,Z6604,Z3156,Z3156⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4523,Z7403,(R (R Z932 u66 66) u81 81)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5227,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2515 113),Z5809,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3338,(R (R Z6741 u68 68) u71 71),Z3338,Z3338⟩⟩,⟨⟨Z1201,Z4779,(R Z7541 u118 118),Z1201⟩,⟨(R Z2027 u71 71),Z5334,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2828,Z6070,Z2828,Z2828⟩,⟨Z3553,(R Z6870 u68 68),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z320,Z3824,(R (R Z7066 u71 71) u75 75),Z320⟩,⟨(R u32 Z1430 32),Z4976,(R Z7809 u118 118),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),Z5505,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3037,Z6359,Z3037,Z3037⟩⟩,⟨⟨(R u74 Z702 74),Z4147,(R Z7299 u75 75),(R u74 Z702 74)⟩,⟨(R u32 Z1575 32),Z5122,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),Z5667,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3207,Z6640,Z3207,Z3207⟩⟩,⟨⟨Z1015,Z4635,(R Z7422 u83 83),Z1015⟩,⟨(R (R Z1839 u34 34) u35 35),Z5256,(R (R Z1839 u34 34) u35 35),(R (R Z1839 u34 34) u35 35)⟩,⟨Z2646,Z5860,Z2646,Z2646⟩,⟨Z3427,(R Z6782 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u96 Z1247 96),Z4838,Z7565,(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z5360,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2856,(R Z6140 u71 71),Z2856,Z2856⟩,⟨Z3613,(R Z6897 u71 71),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z3856,(R Z7089 u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u21 Z1474 21),Z5014,(R Z7826 u118 118),(R u21 Z1474 21)⟩,⟨Z2314,Z5540,Z2314,Z2314⟩,⟨Z3066,(R Z6408 u83 83),Z3066,Z3066⟩⟩,⟨⟨Z743,Z4299,(R (R Z7321 u75 75) u83 83),Z743⟩,⟨(R u96 Z1607 96),Z5160,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),Z5711,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3254,(R Z6684 u118 118),Z3254,Z3254⟩⟩,⟨⟨(R u21 Z1099 21),Z4731,Z7471,(R u21 Z1099 21)⟩,⟨Z1900,Z5272,Z1900,Z1900⟩,⟨Z2678,Z5951,Z2678,Z2678⟩,⟨Z3455,(R Z6804 u68 68),Z3455,Z3455⟩⟩,⟨⟨Z1309,Z4909,(R Z7611 u83 83),Z1309⟩,⟨(R (R Z2135 u73 73) u97 97),Z5381,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),(R Z6238 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3666,Z6945,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3739,Z6985,Z160⟩,⟨Z1363,Z4934,(R Z7707 u118 118),Z1363⟩,⟨Z2193,Z5429,Z2193,Z2193⟩,⟨Z2985,Z6296,Z2985,Z2985⟩⟩,⟨⟨(R Z588 u10 10),Z3880,(R Z7125 u71 71),(R Z588 u10 10)⟩,⟨Z1515,Z5059,Z1515,Z1515⟩,⟨Z2343,Z5574,Z2343,Z2343⟩,⟨Z3133,Z6504,Z3133,Z3133⟩⟩,⟨⟨Z894,Z4407,(R Z7375 u75 75),Z894⟩,⟨(R u96 Z1653 96),Z5204,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2481 112),Z5764,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3322,(R Z6724 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u21 Z1161 21),Z4763,(R Z7498 u83 83),(R u21 Z1161 21)⟩,⟨(R u98 Z1968 98),Z5310,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6022 u68 68),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3515,(R (R Z6858 u68 68) u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z287,Z3793,(R Z7028 u118 118),Z287⟩,⟨(R Z1408 u83 83),Z4951,Z7732,(R Z1408 u83 83)⟩,⟨(R u48 Z2247 48),Z5478,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3009,(R Z6332 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4031,(R (R Z7158 u71 71) u118 118),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5078,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),Z5611,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3165,(R Z6612 u118 118),Z3165,Z3165⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4551,Z7407,(R (R Z958 u17 17) u51 51)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5232,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u113 Z2552 113),Z5815,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3372,(R (R Z6745 u68 68) u71 71),Z3372,Z3372⟩⟩,⟨⟨(R u32 Z1216 32),Z4784,Z7545,(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),Z5340,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2834,Z6086,Z2834,Z2834⟩,⟨Z3560,(R (R Z6877 u68 68) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z354,Z3828,(R Z7071 u71 71),Z354⟩,⟨(R u96 Z1444 96),Z4991,Z7813,(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),Z5519,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3046,Z6377,Z3046,Z3046⟩⟩,⟨⟨(R u74 Z714 74),Z4227,(R Z7303 u75 75),(R u74 Z714 74)⟩,⟨(R u32 Z1579 32),Z5137,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),Z5679,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3222,Z6652,Z3222,Z3222⟩⟩,⟨⟨(R Z1037 u83 83),Z4663,(R Z7439 u118 118),(R Z1037 u83 83)⟩,⟨(R u99 (R u98 Z1846 98) 99),Z5260,(R u99 (R u98 Z1846 98) 99),(R u99 (R u98 Z1846 98) 99)⟩,⟨(R (R Z2650 u50 50) u51 51),Z5866,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3434,(R (R Z6788 u68 68) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4857,(R Z7582 u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z5366,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2872,(R (R Z6150 u71 71) u118 118),Z2872,Z2872⟩,⟨Z3617,(R Z6921 u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u74 Z501 74),Z3860,(R Z7093 u71 71),(R u74 Z501 74)⟩,⟨(R u21 Z1480 21),Z5018,Z7831,(R u21 Z1480 21)⟩,⟨Z2319,Z5544,Z2319,Z2319⟩,⟨Z3080,(R Z6424 u83 83),Z3080,Z3080⟩⟩,⟨⟨Z766,Z4315,(R (R (R Z7327 u75 75) u83 83) u118 118),Z766⟩,⟨(R u32 Z1629 32),Z5178,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2458 48),Z5721,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3261,Z6694,Z3261,Z3261⟩⟩,⟨⟨(R u21 Z1105 21),Z4736,Z7476,(R u21 Z1105 21)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5284,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2719 113),(R (R Z5966 u68 68) u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3465,(R (R Z6811 u68 68) u83 83),Z3465,Z3465⟩⟩,⟨⟨(R Z1328 u10 10),Z4915,(R Z7615 u83 83),(R Z1328 u10 10)⟩,⟨(R (R Z2158 u10 10) u34 34),Z5394,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R u113 Z2937 113),(R Z6262 u75 75),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z3677,Z6952,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3701,Z6957,(R u1 Z36 1)⟩,⟨Z1338,Z4923,(R Z7620 u83 83),Z1338⟩,⟨(R u74 Z2169 74),Z5405,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2959,(R (R Z6274 u75 75) u118 118),Z2959,Z2959⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3866,(R (R Z7101 u71 71) u83 83),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1485,Z5033,Z1485,Z1485⟩,⟨Z2332,Z5549,Z2332,Z2332⟩,⟨Z3103,(R (R Z6432 u83 83) u118 118),Z3103,Z3103⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z4351,(R Z7345 u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u32 Z1642 32),Z5189,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2467 48),Z5733,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6706,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1142 u85 85),Z4746,(R Z7482 u118 118),(R Z1142 u85 85)⟩,⟨Z1927,Z5293,Z1927,Z1927⟩,⟨Z2750,(R Z5976 u68 68),Z2750,Z2750⟩,⟨Z3495,(R (R Z6816 u68 68) u83 83),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z258,Z3760,Z7009,Z258⟩,⟨Z1374,Z4939,(R Z7713 u118 118),Z1374⟩,⟨(R Z2210 u35 35),Z5452,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2990,Z6305,Z2990,Z2990⟩⟩,⟨⟨Z621,Z3885,(R (R Z7147 u71 71) u118 118),Z621⟩,⟨(R u32 Z1520 32),Z5064,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2348,Z5581,Z2348,Z2348⟩,⟨Z3147,(R Z6516 u118 118),Z3147,Z3147⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4475,(R Z7384 u75 75),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5211,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2487 112),Z5784,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3327,(R Z6730 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z1173,Z4769,Z7516,Z1173⟩,⟨(R Z2002 u35 35),Z5323,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2815,(R Z6038 u75 75),Z2815,Z2815⟩,⟨Z3524,(R Z6863 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3811,(R (R (R Z7055 u71 71) u75 75) u83 83),(R (R Z295 u66 66) u69 69)⟩,⟨Z1413,Z4966,Z7801,Z1413⟩,⟨(R u48 Z2259 48),Z5491,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6342,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z679,Z4051,(R (R Z7166 u71 71) u118 118),Z679⟩,⟨(R u96 Z1558 96),Z5097,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),Z5649,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3180,Z6624,Z3180,Z3180⟩⟩,⟨⟨Z992,Z4587,(R Z7415 u83 83),Z992⟩,⟨(R u99 (R u67 Z1800 67) 99),Z5238,(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R u113 Z2603 113),Z5834,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3388,(R (R (R Z6766 u68 68) u75 75) u83 83),Z3388,Z3388⟩⟩,⟨⟨(R u96 Z1232 96),Z4804,Z7550,(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z5347,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2839,(R (R Z6108 u71 71) u75 75),Z2839,Z2839⟩,⟨Z3572,(R Z6886 u71 71),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z372,Z3842,(R Z7079 u71 71),Z372⟩,⟨(R u96 Z1452 96),Z4999,Z7819,(R u96 Z1452 96)⟩,⟨Z2305,Z5529,Z2305,Z2305⟩,⟨Z3051,Z6388,Z3051,Z3051⟩⟩,⟨⟨Z736,Z4251,(R Z7312 u75 75),Z736⟩,⟨(R u96 Z1600 96),Z5142,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),Z5697,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3233,Z6666,Z3233,Z3233⟩⟩,⟨⟨(R u21 Z1044 21),Z4703,Z7461,(R u21 Z1044 21)⟩,⟨Z1871,Z5265,Z1871,Z1871⟩,⟨Z2671,Z5872,Z2671,Z2671⟩,⟨Z3445,(R (R Z6793 u68 68) u83 83),Z3445,Z3445⟩⟩,⟨⟨Z1293,Z4897,(R Z7587 u83 83),Z1293⟩,⟨(R (R Z2108 u9 9) u57 57),Z5373,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2890 u118 118),(R Z6160 u71 71),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3653,Z6932,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3708,(R Z6964 u83 83),Z152⟩,⟨(R u74 Z1343 74),Z4927,(R Z7627 u83 83),(R u74 Z1343 74)⟩,⟨(R u98 Z2176 98),Z5412,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6282 u75 75),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z522,Z3871,(R (R Z7105 u71 71) u83 83),Z522⟩,⟨Z1502,Z5046,Z1502,Z1502⟩,⟨Z2336,Z5563,Z2336,Z2336⟩,⟨Z3109,(R Z6436 u83 83),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4367,(R Z7349 u75 75),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5196,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2474 112),Z5744,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6713 u68 68) u71 71),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4751,Z7488,(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1950 u34 34),Z5303,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6000 u68 68),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3501,(R Z6833 u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z263,Z3764,Z7014,Z263⟩,⟨Z1379,Z4944,(R Z7718 u118 118),Z1379⟩,⟨(R u99 Z2223 99),Z5459,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2995,Z6318,Z2995,Z2995⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3987,(R Z7151 u71 71),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5068,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2352 48),Z5586,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3153,Z6528,Z3153,Z3153⟩⟩,⟨⟨Z924,Z4507,(R Z7397 u75 75),Z924⟩,⟨(R u98 Z1750 98),Z5223,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2508 113),Z5788,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3333,(R (R (R Z6735 u68 68) u71 71) u83 83),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z4775,Z7521,(R (R Z1198 u71 71) u85 85)⟩,⟨(R u99 Z2015 99),Z5328,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2822,Z6048,Z2822,Z2822⟩,⟨Z3533,(R Z6867 u68 68),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z308,Z3820,(R (R Z7062 u71 71) u75 75),Z308⟩,⟨(R u32 Z1424 32),Z4971,Z7805,(R u32 Z1424 32)⟩,⟨(R u112 Z2273 112),Z5502,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3031,(R Z6350 u83 83),Z3031,Z3031⟩⟩,⟨⟨(R Z694 u10 10),Z4111,(R Z7293 u75 75),(R Z694 u10 10)⟩,⟨Z1572,Z5105,Z1572,Z1572⟩,⟨(R u112 Z2390 112),Z5661,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3190,(R Z6634 u118 118),Z3190,Z3190⟩⟩,⟨⟨Z1004,Z4623,(R Z7419 u83 83),Z1004⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5253,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z5849,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3397,(R (R Z6777 u68 68) u75 75),Z3397,Z3397⟩⟩,⟨⟨(R u96 Z1242 96),Z4812,(R Z7557 u118 118),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z5357,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2844,(R (R Z6120 u71 71) u83 83),Z2844,Z2844⟩,⟨Z3593,(R Z6893 u71 71),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z3853,(R Z7084 u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨Z1466,Z5007,(R Z7823 u118 118),Z1466⟩,⟨Z2311,Z5537,Z2311,Z2311⟩,⟨Z3056,Z6398,Z3056,Z3056⟩⟩,⟨⟨Z740,Z4275,(R Z7317 u75 75),Z740⟩,⟨(R u96 Z1604 96),Z5146,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2433 112),Z5706,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3248,(R Z6674 u118 118),Z3248,Z3248⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4719,Z7468,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1896 u5 5) u53 53),Z5269,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨Z2675,(R Z5934 u118 118),Z2675,Z2675⟩,⟨Z3451,(R Z6800 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z4904,(R Z7608 u83 83),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5377,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2924 113),(R Z6168 u71 71),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3661,Z6939,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3719,(R Z6968 u83 83),Z156⟩,⟨(R u74 Z1353 74),Z4931,(R Z7631 u83 83),(R u74 Z1353 74)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z5416,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z2978,(R Z6290 u75 75),Z2978,Z2978⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3877,(R Z7122 u71 71),(R (R Z536 u3 3) u9 9)⟩,⟨Z1511,Z5056,Z1511,Z1511⟩,⟨Z2340,Z5570,Z2340,Z2340⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6444 u83 83),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4387,(R (R Z7372 u75 75) u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5201,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2478 112),Z5748,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3319,(R (R Z6718 u68 68) u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u21 Z1151 21),Z4757,(R Z7495 u83 83),(R u21 Z1151 21)⟩,⟨(R u98 Z1957 98),Z5307,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2796,(R (R Z6012 u68 68) u118 118),Z2796,Z2796⟩,⟨Z3510,(R Z6838 u68 68),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3771,Z7020,(R Z268 u5 5)⟩,⟨Z1390,Z4948,Z7728,Z1390⟩,⟨(R Z2238 u75 75),Z5467,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z2999,Z6326,Z2999,Z2999⟩⟩,⟨⟨Z648,Z4019,(R Z7155 u71 71),Z648⟩,⟨(R u32 Z1534 32),Z5072,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),Z5606,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3157,Z6606,Z3157,Z3157⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4535,Z7404,(R (R Z933 u66 66) u81 81)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5229,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z5811,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3339,(R (R Z6742 u68 68) u71 71),Z3339,Z3339⟩⟩,⟨⟨(R u32 Z1206 32),Z4780,Z7542,(R u32 Z1206 32)⟩,⟨Z2030,Z5336,Z2030,Z2030⟩,⟨Z2830,Z6074,Z2830,Z2830⟩,⟨Z3555,(R Z6872 u68 68),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3825,(R (R Z7067 u71 71) u75 75),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1431 32),Z4978,(R Z7810 u118 118),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),Z5506,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3042,Z6372,Z3042,Z3042⟩⟩,⟨⟨(R u74 Z703 74),Z4171,(R Z7300 u75 75),(R u74 Z703 74)⟩,⟨(R u32 Z1576 32),Z5127,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),Z5668,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3208 u118 118),Z6644,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z1028,Z4639,Z7436,Z1028⟩,⟨(R (R Z1840 u34 34) u35 35),Z5257,(R (R Z1840 u34 34) u35 35),(R (R Z1840 u34 34) u35 35)⟩,⟨Z2647,Z5861,Z2647,Z2647⟩,⟨Z3428,(R Z6785 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z1254,Z4843,Z7566,Z1254⟩,⟨(R u112 Z2071 112),Z5362,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2864,(R Z6142 u71 71),Z2864,Z2864⟩,⟨Z3614,(R Z6898 u71 71),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z405 u68 68),Z3857,(R (R Z7090 u71 71) u118 118),(R Z405 u68 68)⟩,⟨(R u21 Z1475 21),Z5015,Z7827,(R u21 Z1475 21)⟩,⟨Z2315,Z5541,Z2315,Z2315⟩,⟨Z3075,(R Z6418 u83 83),Z3075,Z3075⟩⟩,⟨⟨Z747,Z4303,(R (R Z7324 u75 75) u83 83),Z747⟩,⟨(R u96 Z1608 96),Z5164,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2437 112),Z5712,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3256,(R Z6686 u118 118),Z3256,Z3256⟩⟩,⟨⟨(R u21 Z1101 21),Z4733,Z7472,(R u21 Z1101 21)⟩,⟨Z1905,Z5274,Z1905,Z1905⟩,⟨Z2679,(R Z5954 u68 68),Z2679,Z2679⟩,⟨Z3456,(R Z6805 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z1311,Z4910,(R Z7612 u83 83),Z1311⟩,⟨Z2136,Z5389,Z2136,Z2136⟩,⟨(R u113 Z2933 113),(R (R Z6242 u75 75) u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3668,(R Z6946 u83 83),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3741,(R Z6987 u118 118),Z161⟩,⟨Z1364,Z4935,Z7708,Z1364⟩,⟨Z2201,Z5430,Z2201,Z2201⟩,⟨Z2986,(R Z6297 u83 83),Z2986,Z2986⟩⟩,⟨⟨Z590,Z3881,(R Z7126 u71 71),Z590⟩,⟨(R Z1516 u85 85),Z5060,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2344,Z5576,Z2344,Z2344⟩,⟨Z3141,Z6506,Z3141,Z3141⟩⟩,⟨⟨Z895,Z4411,(R Z7377 u75 75),Z895⟩,⟨(R u96 Z1654 96),Z5205,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2482 112),Z5765,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3323,(R Z6725 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u21 Z1162 21),Z4764,(R Z7499 u83 83),(R u21 Z1162 21)⟩,⟨(R Z1974 u118 118),Z5312,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6024 u68 68),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3517,(R Z6859 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z288,Z3794,(R Z7029 u118 118),Z288⟩,⟨(R Z1409 u75 75),Z4952,Z7797,(R Z1409 u75 75)⟩,⟨(R u48 Z2248 48),Z5480,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3018,Z6334,Z3018,Z3018⟩⟩,⟨⟨(R Z668 u69 69),Z4035,(R Z7159 u71 71),(R Z668 u69 69)⟩,⟨(R u96 Z1548 96),Z5080,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),Z5612,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3166,Z6614,Z3166,Z3166⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4571,Z7408,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u99 Z1796 99),Z5233,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z5816,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3375,(R (R Z6746 u68 68) u71 71),Z3375,Z3375⟩⟩,⟨⟨(R u32 Z1218 32),Z4785,Z7546,(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z5342,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2835,Z6088,Z2835,Z2835⟩,⟨Z3561,(R Z6879 u68 68),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z357,Z3829,(R Z7074 u71 71),Z357⟩,⟨(R u96 Z1445 96),Z4992,Z7815,(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),Z5521,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3047,Z6378,Z3047,Z3047⟩⟩,⟨⟨(R u74 Z715 74),Z4231,(R Z7305 u75 75),(R u74 Z715 74)⟩,⟨(R u32 Z1580 32),Z5138,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),Z5684,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3225,(R Z6656 u118 118),Z3225,Z3225⟩⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z4671,Z7440,(R (R Z1038 u68 68) u83 83)⟩,⟨(R u99 (R u98 Z1847 98) 99),Z5261,(R u99 (R u98 Z1847 98) 99),(R u99 (R u98 Z1847 98) 99)⟩,⟨(R (R Z2651 u50 50) u51 51),Z5867,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3436,(R Z6789 u68 68),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4858,(R (R Z7583 u83 83) u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z5367,Z2083,Z2083⟩,⟨Z2873,(R (R Z6152 u71 71) u118 118),Z2873,Z2873⟩,⟨Z3618,(R Z6924 u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u74 Z504 74),Z3861,(R Z7094 u71 71),(R u74 Z504 74)⟩,⟨(R u21 Z1481 21),Z5019,Z7832,(R u21 Z1481 21)⟩,⟨Z2326,Z5545,Z2326,Z2326⟩,⟨Z3086,(R Z6425 u83 83),Z3086,Z3086⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z4323,(R (R Z7328 u75 75) u83 83),(R (R Z771 u71 71) u75 75)⟩,⟨(R u32 Z1631 32),Z5183,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2461 48),Z5723,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3262,Z6696,Z3262,Z3262⟩⟩,⟨⟨Z1114,Z4737,Z7477,Z1114⟩,⟨(R (R Z1920 u69 69) u97 97),Z5287,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),(R Z5969 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3467,(R (R Z6812 u68 68) u83 83),Z3467,Z3467⟩⟩,⟨⟨(R Z1330 u10 10),Z4916,(R Z7616 u83 83),(R Z1330 u10 10)⟩,⟨(R Z2159 u10 10),Z5397,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2939 113),(R Z6264 u75 75),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3680,Z6953,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3703,Z6958,(R u1 Z38 1)⟩,⟨(R u74 Z1339 74),Z4924,(R (R Z7623 u83 83) u118 118),(R u74 Z1339 74)⟩,⟨(R u98 Z2170 98),Z5409,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2962,(R (R Z6276 u75 75) u118 118),Z2962,Z2962⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3868,(R (R (R Z7102 u71 71) u83 83) u118 118),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u21 Z1486 21),Z5035,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2333,Z5557,Z2333,Z2333⟩,⟨Z3104,(R Z6433 u83 83),Z3104,Z3104⟩⟩,⟨⟨Z777,Z4355,(R Z7346 u75 75),Z777⟩,⟨(R u96 Z1643 96),Z5193,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),Z5737,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6708,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4747,Z7484,(R (R Z1143 u85 85) u118 118)⟩,⟨Z1932,Z5298,Z1932,Z1932⟩,⟨Z2754,(R (R Z5978 u68 68) u83 83),Z2754,Z2754⟩,⟨Z3496,(R (R Z6817 u68 68) u83 83),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z260,Z3761,Z7010,Z260⟩,⟨Z1375,Z4940,Z7714,Z1375⟩,⟨Z2212,Z5453,Z2212,Z2212⟩,⟨Z2991,Z6306,Z2991,Z2991⟩⟩,⟨⟨Z622,Z3886,(R Z7148 u71 71),Z622⟩,⟨(R u32 Z1521 32),Z5065,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2349 48),Z5582,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3150,Z6518,Z3150,Z3150⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4483,(R (R Z7391 u75 75) u118 118),(R (R Z907 u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5212,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z5785,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3328,(R (R (R Z6732 u68 68) u71 71) u75 75),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z4770,(R Z7517 u118 118),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R u99 Z2004 99),Z5324,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2817,Z6042,Z2817,Z2817⟩,⟨Z3525,(R (R Z6864 u68 68) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3813,(R (R Z7057 u71 71) u75 75),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1414 32),Z4967,Z7802,(R u32 Z1414 32)⟩,⟨(R u48 Z2260 48),Z5492,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6344,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z680,Z4063,(R Z7167 u71 71),Z680⟩,⟨(R u96 Z1559 96),Z5100,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),Z5653,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3181,Z6628,Z3181,Z3181⟩⟩,⟨⟨Z993,Z4607,(R Z7416 u83 83),Z993⟩,⟨(R u99 (R u67 Z1801 67) 99),Z5240,(R u99 (R u67 Z1801 67) 99),(R u99 (R u67 Z1801 67) 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z5836,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3393,(R (R Z6768 u68 68) u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u96 Z1236 96),Z4807,Z7551,(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),Z5353,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2840,(R Z6110 u71 71),Z2840,Z2840⟩,⟨Z3578,(R Z6887 u71 71),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z377,Z3847,(R Z7080 u71 71),Z377⟩,⟨(R u96 Z1456 96),Z5001,Z7820,(R u96 Z1456 96)⟩,⟨Z2306,Z5530,Z2306,Z2306⟩,⟨Z3052,Z6392,Z3052,Z3052⟩⟩,⟨⟨Z737,Z4255,(R Z7313 u75 75),Z737⟩,⟨(R u96 Z1601 96),Z5143,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),Z5702,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3234,Z6668,Z3234,Z3234⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4707,Z7462,(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1873,Z5266,Z1873,Z1873⟩,⟨Z2672,(R Z5883 u71 71),Z2672,Z2672⟩,⟨Z3446,(R Z6795 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z4900,(R Z7605 u83 83),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5374,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2891,(R Z6162 u71 71),Z2891,Z2891⟩,⟨Z3654,(R Z6933 u83 83),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3710,(R Z6965 u83 83),Z153⟩,⟨(R u74 Z1347 74),Z4928,(R Z7628 u83 83),(R u74 Z1347 74)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z5413,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6284 u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z531,Z3872,(R (R Z7106 u71 71) u83 83),Z531⟩,⟨Z1504,Z5049,Z1504,Z1504⟩,⟨Z2337,Z5564,Z2337,Z2337⟩,⟨Z3115,(R Z6437 u83 83),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4375,(R Z7352 u75 75),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5197,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2475 112),Z5745,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6715 u68 68) u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1147 u118 118),Z4753,(R Z7490 u83 83),(R Z1147 u118 118)⟩,⟨(R u98 Z1951 98),Z5304,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6002 u68 68),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3503,(R (R Z6834 u68 68) u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z265,Z3765,Z7016,Z265⟩,⟨Z1380,Z4945,Z7721,Z1380⟩,⟨(R u99 Z2226 99),Z5462,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z2996,Z6320,Z2996,Z2996⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3995,(R Z7152 u71 71),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5069,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2359 48),Z5588,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3154,Z6532,Z3154,Z3154⟩⟩,⟨⟨Z927,Z4511,(R Z7398 u83 83),Z927⟩,⟨(R u98 Z1752 98),Z5224,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2511 113),Z5801,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,(R (R Z6737 u68 68) u71 71),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z4776,Z7539,(R (R Z1199 u71 71) u83 83)⟩,⟨Z2017,Z5330,Z2017,Z2017⟩,⟨Z2823,(R Z6050 u83 83),Z2823,Z2823⟩,⟨Z3536,(R Z6868 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z309,Z3821,(R (R (R Z7063 u71 71) u75 75) u118 118),Z309⟩,⟨(R u32 Z1425 32),Z4973,Z7806,(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),Z5503,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3032,(R Z6352 u83 83),Z3032,Z3032⟩⟩,⟨⟨Z695,Z4115,(R (R Z7294 u75 75) u83 83),Z695⟩,⟨(R u32 Z1573 32),Z5110,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2401,Z5665,Z2401,Z2401⟩,⟨(R Z3205 u118 118),(R Z6636 u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z1005,Z4627,(R Z7420 u83 83),Z1005⟩,⟨Z1818,Z5254,Z1818,Z1818⟩,⟨Z2628,Z5857,Z2628,Z2628⟩,⟨Z3399,(R Z6779 u68 68),Z3399,Z3399⟩⟩,⟨⟨(R u96 Z1244 96),Z4814,Z7562,(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z5358,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2852,(R Z6126 u71 71),Z2852,Z2852⟩,⟨Z3595,(R Z6894 u71 71),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z3854,(R Z7087 u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u21 Z1471 21),Z5012,(R Z7824 u118 118),(R u21 Z1471 21)⟩,⟨Z2312,Z5538,Z2312,Z2312⟩,⟨Z3060,Z6400,Z3060,Z3060⟩⟩,⟨⟨Z741,Z4279,(R Z7318 u75 75),Z741⟩,⟨(R u96 Z1605 96),Z5147,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2434 112),Z5707,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3249,(R Z6676 u118 118),Z3249,Z3249⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4723,(R Z7469 u118 118),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1897 u5 5) u53 53),Z5270,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨Z2676,Z5938,Z2676,Z2676⟩,⟨Z3452,(R (R Z6801 u68 68) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z4905,(R Z7609 u83 83),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5379,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2927 113),(R Z6234 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3663,Z6940,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3724,(R Z6969 u83 83),Z158⟩,⟨Z1355,Z4932,Z7705,Z1355⟩,⟨Z2189,Z5423,Z2189,Z2189⟩,⟨Z2979,(R Z6292 u75 75),Z2979,Z2979⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3878,(R (R Z7123 u71 71) u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1513 u85 85),Z5057,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2341,Z5571,Z2341,Z2341⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6446 u83 83),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4391,(R Z7373 u75 75),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5202,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2479 112),Z5750,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3320,(R Z6720 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u21 Z1159 21),Z4761,(R (R Z7496 u83 83) u118 118),(R u21 Z1159 21)⟩,⟨Z1959,Z5308,Z1959,Z1959⟩,⟨Z2797,(R Z6018 u68 68),Z2797,Z2797⟩,⟨Z3512,(R Z6856 u68 68),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3773,Z7021,(R Z270 u5 5)⟩,⟨Z1399,Z4949,Z7729,Z1399⟩,⟨Z2242,Z5470,Z2242,Z2242⟩,⟨Z3005,Z6328,Z3005,Z3005⟩⟩,⟨⟨Z654,Z4023,(R Z7156 u71 71),Z654⟩,⟨(R u32 Z1535 32),Z5074,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2363 48),Z5607,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3158,Z6608,Z3158,Z3158⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4539,Z7405,(R (R Z934 u66 66) u81 81)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5230,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u113 Z2550 113),Z5813,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3341,(R (R (R Z6743 u68 68) u71 71) u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u32 Z1209 32),Z4781,Z7543,(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),Z5337,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2831,Z6076,Z2831,Z2831⟩,⟨Z3557,(R Z6873 u68 68),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3826,(R Z7068 u71 71),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),Z4981,(R Z7811 u118 118),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),Z5511,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3043,Z6374,Z3043,Z3043⟩⟩,⟨⟨(R u74 Z704 74),Z4191,(R Z7301 u75 75),(R u74 Z704 74)⟩,⟨(R u32 Z1577 32),Z5132,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),Z5669,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R Z3210 u118 118),Z6646,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1030,Z4643,Z7437,Z1030⟩,⟨(R Z1844 u34 34),Z5258,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2648,Z5864,Z2648,Z2648⟩,⟨Z3430,(R Z6786 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z1255,Z4848,(R Z7580 u83 83),Z1255⟩,⟨(R u112 Z2073 112),Z5363,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2865,(R Z6144 u71 71),Z2865,Z2865⟩,⟨Z3615,(R Z6917 u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u74 Z497 74),Z3858,(R Z7091 u71 71),(R u74 Z497 74)⟩,⟨Z1476,Z5016,Z7828,Z1476⟩,⟨Z2316,Z5542,Z2316,Z2316⟩,⟨Z3077,(R Z6420 u83 83),Z3077,Z3077⟩⟩,⟨⟨Z748,Z4307,(R (R Z7325 u75 75) u83 83),Z748⟩,⟨Z1624,Z5167,Z1624,Z1624⟩,⟨Z2453,Z5714,Z2453,Z2453⟩,⟨Z3258,(R Z6688 u118 118),Z3258,Z3258⟩⟩,⟨⟨(R u21 Z1102 21),Z4734,(R Z7474 u118 118),(R u21 Z1102 21)⟩,⟨Z1911,Z5275,Z1911,Z1911⟩,⟨Z2680,(R (R Z5958 u68 68) u71 71),Z2680,Z2680⟩,⟨Z3460,(R (R Z6807 u68 68) u83 83),Z3460,Z3460⟩⟩,⟨⟨Z1314,Z4911,(R (R Z7613 u83 83) u118 118),Z1314⟩,⟨Z2139,Z5390,Z2139,Z2139⟩,⟨(R u113 Z2934 113),(R (R Z6244 u75 75) u83 83),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3670,Z6948,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z3756,Z6988,(R Z164 u3 3)⟩,⟨Z1369,Z4936,Z7710,Z1369⟩,⟨Z2202,Z5436,Z2202,Z2202⟩,⟨Z2987,(R Z6298 u83 83),Z2987,Z2987⟩⟩,⟨⟨(R Z591 u10 10),Z3882,(R Z7127 u71 71),(R Z591 u10 10)⟩,⟨(R Z1517 u85 85),Z5061,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2345,Z5577,Z2345,Z2345⟩,⟨Z3143,Z6508,Z3143,Z3143⟩⟩,⟨⟨Z897,Z4415,(R (R Z7378 u75 75) u118 118),Z897⟩,⟨(R u96 Z1655 96),Z5206,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2483 112),Z5771,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3324,(R (R Z6726 u68 68) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u21 Z1163 21),Z4766,(R Z7500 u83 83),(R u21 Z1163 21)⟩,⟨Z1977,Z5313,Z1977,Z1977⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6026 u68 68),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3519,(R Z6860 u68 68),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z289,Z3795,(R Z7030 u118 118),Z289⟩,⟨(R (R Z1410 u75 75) u83 83),Z4956,(R Z7798 u118 118),(R (R Z1410 u75 75) u83 83)⟩,⟨(R u48 Z2249 48),Z5484,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6336,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4039,(R Z7161 u71 71),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z5083,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2377 112),Z5624,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3167,Z6616,Z3167,Z3167⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4575,Z7409,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u99 Z1797 99),Z5234,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u113 Z2557 113),Z5831,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3378,(R (R Z6747 u68 68) u71 71),Z3378,Z3378⟩⟩,⟨⟨(R u32 Z1219 32),Z4787,(R Z7547 u118 118),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z5344,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2836,Z6094,Z2836,Z2836⟩,⟨Z3563,(R Z6882 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z359,Z3830,(R Z7075 u71 71),Z359⟩,⟨(R u96 Z1446 96),Z4994,Z7816,(R u96 Z1446 96)⟩,⟨Z2295,Z5524,Z2295,Z2295⟩,⟨Z3048,Z6379,Z3048,Z3048⟩⟩,⟨⟨Z721,Z4239,(R Z7306 u75 75),Z721⟩,⟨(R u32 Z1581 32),Z5139,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),Z5692,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3226,Z6658,Z3226,Z3226⟩⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z4683,Z7441,(R (R Z1039 u68 68) u83 83)⟩,⟨(R u99 Z1852 99),Z5262,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R Z2652 u50 50) u51 51),Z5869,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3437,(R Z6790 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z1281,Z4875,(R Z7584 u83 83),Z1281⟩,⟨Z2084,Z5368,Z2084,Z2084⟩,⟨Z2876,(R Z6154 u71 71),Z2876,Z2876⟩,⟨Z3619,(R Z6925 u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3862,(R (R Z7096 u71 71) u83 83),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1482,Z5020,(R Z7836 u118 118),Z1482⟩,⟨Z2327,Z5546,Z2327,Z2327⟩,⟨Z3087,(R Z6426 u83 83),Z3087,Z3087⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z4327,(R (R Z7329 u75 75) u83 83),(R (R Z772 u71 71) u75 75)⟩,⟨(R u32 Z1633 32),Z5184,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2462 48),Z5727,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3264,Z6698,Z3264,Z3264⟩⟩,⟨⟨Z1121,Z4739,Z7478,Z1121⟩,⟨(R (R Z1922 u69 69) u97 97),Z5288,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z5970 u68 68),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3488,(R (R (R Z6813 u68 68) u83 83) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R Z1333 u10 10),Z4920,(R Z7617 u83 83),(R Z1333 u10 10)⟩,⟨(R (R Z2162 u10 10) u34 34),Z5399,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z2942,(R Z6266 u75 75),Z2942,Z2942⟩,⟨Z3684,(R Z6954 u118 118),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35487 ok35487)
