import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s12489 : Store4 := (node (node (node (node (node (node (lf 40133852274697) (lf 9224480056511715786868) (lf 40133852274697) (lf 40133852274697)) (lf 14027399313) (lf 3342663) (lf 945847186716147724)) (node (lf 26940786663461) (lf 14967070927) (lf 7379481334988652527632) (lf 13153894414)) (node (lf 16577388711) (lf 7986896979) (lf 7822203205952626606120) (lf 127550328553514)) (node (lf 14228717765) (lf 3252619) (lf 3355738145) (lf 1108019656671526962))) (node (node (lf 1216014783430770703) (lf 121510330785989) (lf 3408225) (lf 409612)) (node (lf 59926672416811) (lf 1810641) (lf 7600815248872875294748) (lf 1126034055449444366)) (node (lf 16845873339) (lf 136355885252788) (lf 9371873823335123632168) (lf 13288128554)) (node (lf 110514274869385) (lf 3424537) (lf 2105418) (lf 9076861041537218084932))) (node (node (lf 10330573028833030774792) (lf 8120901719) (lf 3375473) (lf 127550328750092)) (node (lf 11812593830) (lf 66528037642281) (lf 9371900838335818137628) (lf 606244)) (node (lf 4228309023) (lf 9445854496202495295672) (lf 7822347324439237607470) (lf 1126027458379579434)) (node (lf 59928551710733) (lf 3326245) (lf 882780298319052808) (lf 137452242026566))) (node (node (lf 1319069) (lf 6241869901) (lf 3441021) (lf 115454224187406)) (node (lf 7717953587) (lf 13429734148749316948012) (lf 9297978755151535980574) (lf 7305793449980110340134)) (node (lf 96718788214909369626001440) (lf 115457138711704186634616894) (lf 9372081014206750490710) (lf 127550328750130)) (node (lf 14899871951) (lf 3359035) (lf 9224317867551502254088) (lf 8707908153360427843666)))) (node (node (node (lf 92369178460297) (lf 7718215763) (lf 3244363) (lf 1125991174495322124)) (node (lf 57727649128485) (lf 17114587343) (lf 9298059812248247402512) (lf 13288128526)) (node (lf 3825655833) (lf 7718199347) (lf 7822239234749645635624) (lf 137447141163050)) (node (lf 179225630408775) (lf 3514795) (lf 344097) (lf 108864805060676))) (node (node (lf 114359947894920) (lf 16443416787) (lf 3514795) (lf 107757106135052)) (node (lf 59927477723179) (lf 2105553) (lf 9371702679952213475356) (lf 11140382756)) (node (lf 8389107771) (lf 13798732086666477846614) (lf 9371900844932887904296) (lf 127550328750122)) (node (lf 8560262142083443769540) (lf 3490077) (lf 17248911468) (lf 9224471022924181962820))) (node (node (lf 14698373277) (lf 14564384969) (lf 3506545) (lf 14093533196)) (node (lf 7583703087) (lf 1621361843598065704) (lf 9372026939125384740892) (lf 15570108452)) (node (lf 8523341855) (lf 139654890217690) (lf 9371900848231422787630) (lf 16778215466)) (node (lf 130306960629957) (lf 3309863) (lf 1044909887320309768) (lf 14093533258))) (node (node (lf 1315079681447624741) (lf 6241820701) (lf 3383707) (lf 107756703334414)) (node (lf 11289920815357227335731) (lf 138554371571884) (lf 7896134291938117009438) (lf 7748524314949199642662)) (node (lf 1548465) (lf 140204578889919) (lf 945830694041690120) (lf 1044950569250865202)) (node (lf 5436465225) (lf 3473729) (lf 3355557900) (lf 9224416987425234813010)))) (node (node (node (lf 1207006484530069517) (lf 12470512453668972429395) (lf 3359055) (lf 344076)) (node (lf 128105521160329) (lf 663585) (lf 9297915701458217795608) (lf 14093533198)) (node (lf 12416639157) (lf 66528305913909) (lf 7600959370658021179432) (lf 1044942872669356074)) (node (lf 1646665) (lf 3293453) (lf 409633) (lf 13153943620))) (node (node (lf 14228357272) (lf 12618104422856315822150) (lf 3228003) (lf 108856617779212)) (node (lf 15839133869) (lf 23757471850) (lf 7822239228152575868956) (lf 344100)) (node (lf 8389107741) (lf 16712130775) (lf 9298239969427482083368) (lf 1044950569250865194)) (node (lf 1486246156383649867) (lf 3440927) (lf 1044909887320064008) (lf 1107994367903744070))) (node (node (lf 1548445) (lf 1794139) (lf 3211639) (lf 15838576652)) (node (lf 11879686313) (lf 7315742795) (lf 7600815249972386922526) (lf 882796790993469478)) (node (lf 17114325179) (lf 2072701) (lf 9298113876334496874550) (lf 945863679390810162)) (node (lf 129757137707204) (lf 3195179) (lf 74771757154312) (lf 15570108490))) (node (node (lf 1368103) (lf 6376087583) (lf 3506559) (lf 129749620244494)) (node (lf 11363716799950966136882) (lf 132507057856721) (lf 8855401012569777553438) (lf 115459861659686)) (node (lf 1450145) (lf 1056895) (lf 8657453068) (lf 1108000964973576242)) (node (lf 7583965261) (lf 3195205) (lf 114700) (lf 137453047332946)))) (node (node (node (lf 43433863553039) (lf 14631485651) (lf 3359067) (lf 4966465548)) (node (lf 1342130966965354539) (lf 1827025) (lf 7895918118056491204636) (lf 1108015258624950286)) (node (lf 16711622825) (lf 13724936101522781667380) (lf 7822347321140702724136) (lf 1126007667169984554)) (node (lf 40136939708425) (lf 3293455) (lf 1044942876494856260) (lf 9076743947946906239044))) (node (node (lf 14362591384) (lf 16577650899) (lf 3211625) (lf 1098987168514752524)) (node (lf 34637770743847) (lf 2023623) (lf 7896107269240841109532) (lf 891820483057057828)) (node (lf 4228341815) (lf 136905775554793) (lf 7600977387255553949740) (lf 1108000964973576234)) (node (lf 59928551710789) (lf 3195173) (lf 1125974681820708872) (lf 9224317901636362715206))) (node (node (lf 270365) (lf 14967070931) (lf 3219847) (lf 294926)) (node (lf 32439284441139) (lf 7181262891) (lf 9297915704756752678942) (lf 11140415526)) (node (lf 17114325151) (lf 114852675792889672121417788) (lf 9298122893429356281928) (lf 1107993268392067122)) (node (lf 43435743043599) (lf 3359023) (lf 945830694042025992) (lf 1126029657402867786))) (node (node (lf 161631833489447) (lf 8523604047) (lf 7379409277394614468624) (lf 107757106135054)) (node (lf 34638307680295) (lf 8255348851) (lf 9372080983420424912926) (lf 9224480013630762303526)) (node (lf 178125984563269) (lf 2105597) (lf 107762944606222) (lf 15838576690)) (node (lf 14027432137) (lf 3162439) (lf 294924) (lf 137454523727976))))) (node (node (node (node (lf 40134926016521) (lf 1728595) (lf 3490121) (lf 1062940778772611084)) (node (lf 31338833174565) (lf 17114587355) (lf 9297942718657935556624) (lf 1098986069003108366)) (node (lf 1107989974287311014) (lf 7986896947) (lf 9297942731852075089960) (lf 409642)) (node (lf 14228750533) (lf 3318163) (lf 8657453092) (lf 1126034055449444402))) (node (node (lf 1187857) (lf 14832804051) (lf 3440993) (lf 135247849472012)) (node (lf 33538124898341) (lf 2105565) (lf 7822176177757792567324) (lf 1126035154961088526)) (node (lf 16845889723) (lf 138554908508340) (lf 7896161319033439420456) (lf 1107994367903711274)) (node (lf 114912455598217) (lf 3473689) (lf 14093533217) (lf 134153572876356))) (node (node (lf 1253513) (lf 5973385289) (lf 3408241) (lf 606220)) (node (lf 12752126127) (lf 62129453998121) (lf 8855401011470265925660) (lf 1044950569250865188)) (node (lf 8523341879) (lf 2056315) (lf 9150512897748741242926) (lf 15838576682)) (node (lf 59928551661581) (lf 3162407) (lf 891787497708011528) (lf 9076897071433748742214))) (node (node (lf 1319065) (lf 6241869853) (lf 3473789) (lf 344078)) (node (lf 3959873587) (lf 13429788191944845393964) (lf 7600959365160463040542) (lf 7748515307749944885286)) (node (lf 1564849) (lf 14093889002893577273406) (lf 9372081028500401651824) (lf 606258)) (node (lf 14899863750) (lf 3391803) (lf 137448081276936) (lf 127557442535506)))) (node (node (node (lf 109961364504713) (lf 6107619411) (lf 3293515) (lf 3355787276)) (node (lf 57727112224777) (lf 17114587295) (lf 9298086833846011674640) (lf 127550328750094)) (node (lf 8120639543) (lf 2007157) (lf 8855256902879259574312) (lf 891820483057057834)) (node (lf 179226167279687) (lf 3547567) (lf 2105386) (lf 9002902928456405270596))) (node (node (lf 114361021759633) (lf 16443416773) (lf 3539297) (lf 945863679390810124)) (node (lf 59926403964941) (lf 1712289) (lf 7600842270470639566876) (lf 3355787300)) (node (lf 4094074925) (lf 13798705064518622036022) (lf 8855401018067335692328) (lf 129749620441130)) (node (lf 7969930299079227113608) (lf 3522845) (lf 74767730311176) (lf 945864778902487110))) (node (node (lf 1794207) (lf 16711885013) (lf 3539313) (lf 1108000964973576204)) (node (lf 7583703081) (lf 16712016073) (lf 9372080982320913285148) (lf 16375513124)) (node (lf 12819325111) (lf 139654890217658) (lf 9298122879135705120814) (lf 1108019656671526954)) (node (lf 120960239378628) (lf 3326247) (lf 9127149576) (lf 1098993765584617546))) (node (node (lf 160531650773029) (lf 8389369885) (lf 3408255) (lf 4966465550)) (node (lf 1482805) (lf 13577380161132188794928) (lf 9298086841542593069086) (lf 108862791794726)) (node (lf 2105533) (lf 140204578693311) (lf 945830697196208136) (lf 1062964968028782642)) (node (lf 7583965263) (lf 3522881) (lf 107756703039500) (lf 129756465823826)))) (node (node (node (lf 1207006484530167821) (lf 119861130461395) (lf 3293523) (lf 135247849406476)) (node (lf 1044936280432255142) (lf 106390194915959185433296928) (lf 6715326497336932417564) (lf 1126015363751493646)) (node (lf 12416639145) (lf 68727329169461) (lf 7896107275837910876200) (lf 13153894442)) (node (lf 44535120453701) (lf 3326221) (lf 1318962) (lf 8560235113882099269700))) (node (node (lf 14228553880) (lf 14967038163) (lf 3309923) (lf 945864778902454284)) (node (lf 15839232173) (lf 2023657) (lf 7896026204447548293148) (lf 107756703334436)) (node (lf 12685107381) (lf 16712130743) (lf 9372026945722454507560) (lf 1062964968028782634)) (node (lf 1486246157188956235) (lf 3490079) (lf 1098953083653816328) (lf 1126008766681661510))) (node (node (lf 1288081174635479071) (lf 67626072694859) (lf 3252619) (lf 1126029657402867724)) (node (lf 11879686289) (lf 7315742763) (lf 7822176178857304195102) (lf 891803990382428198)) (node (lf 12819292319) (lf 68727731888189) (lf 9298239977124063477814) (lf 1044942872669356082)) (node (lf 1695823) (lf 3244331) (lf 945830694041829384) (lf 1099005860212703306))) (node (node (lf 30239724216359) (lf 6376054863) (lf 3539327) (lf 409614)) (node (lf 134153036562613) (lf 132507057856689) (lf 9298122870339612098590) (lf 134151559610406)) (node (lf 2105521) (lf 1056893) (lf 4966326284) (lf 1126015363751493682)) (node (lf 7583965257) (lf 3227973) (lf 135247849177100) (lf 9076897078030818508882)))) (node (node (node (lf 43433863667727) (lf 1744981) (lf 3539291) (lf 115454224252940)) (node (lf 1342130966965370923) (lf 2105567) (lf 9297870667660967264284) (lf 16375513102)) (node (lf 1531963) (lf 139104933028053) (lf 7896134297435675148328) (lf 108856617779242)) (node (lf 57729259986953) (lf 3326223) (lf 1044943976006484038) (lf 9224317900536851087428))) (node (node (lf 14362787992) (lf 9076798002144061571270) (lf 3309929) (lf 1107994367903711244)) (node (lf 25841409253391) (lf 2023591) (lf 7896134290838605381660) (lf 945863679390810148)) (node (lf 4228341807) (lf 136905775554777) (lf 9297978763947629002798) (lf 1126015363751493674)) (node (lf 42336231399437) (lf 3227941) (lf 747672307753074696) (lf 127556637229126))) (node (node (lf 270361) (lf 16846151899) (lf 3375485) (lf 11140382734)) (node (lf 3691421747) (lf 1941613) (lf 7379481342685233922078) (lf 1125991174495354918)) (node (lf 516129) (lf 114852675792886373586534460) (lf 9298239990318203011150) (lf 1126007667169984562)) (node (lf 12322848423588720590862) (lf 3326259) (lf 9127411720) (lf 16375513162))) (node (node (lf 161631833538599) (lf 6375989279) (lf 7379454313390888255504) (lf 945863679390810126)) (node (lf 65424633258023) (lf 7852679251) (lf 6715398561528040243240) (lf 107756703334442)) (node (lf 178126521434181) (lf 2105593) (lf 127554154201102) (lf 16375513138)) (node (lf 16174948557) (lf 3211591) (lf 91262283989004) (lf 137454792163436))))) (node (node (node (node (lf 1188989886728896521) (lf 50033618231379) (lf 3162443) (lf 11140382732)) (node (lf 22542605918217) (lf 14967070879) (lf 9297978747454954586128) (lf 1107993268392067086)) (node (lf 3825655861) (lf 8255332435) (lf 9371729708147047514152) (lf 134148203626538)) (node (lf 1630279) (lf 3350935) (lf 17248337958) (lf 1126035154961088562))) (node (node (lf 9346855575561) (lf 134704470319301) (lf 3473761) (lf 137447141163020)) (node (lf 24741897609229) (lf 1777873) (lf 7895963154052764991516) (lf 891803990382395428)) (node (lf 4094124085) (lf 2023543) (lf 8855392010868080934952) (lf 1126008766681628714)) (node (lf 128107668906181) (lf 3375389) (lf 14094180434) (lf 135253084520516))) (node (node (lf 1302685) (lf 5973286937) (lf 3457393) (lf 1044950569250865164)) (node (lf 12752117926) (lf 1621361844068098088) (lf 9298122869240100470812) (lf 1062964968028782628)) (node (lf 4228243487) (lf 69827377979499) (lf 9298086850338686091310) (lf 1126029657402867754)) (node (lf 100344827939109294114947084) (lf 3211559) (lf 74771757088776) (lf 1044950569250865226))) (node (node (lf 1319057) (lf 6241820749) (lf 3506557) (lf 135247849406478)) (node (lf 7717969971) (lf 138554573168844) (lf 7896107270340352737310) (lf 8707745999584586399782)) (node (lf 1564833) (lf 14093889002893308837950) (lf 882794046778015752) (lf 135247849668658)) (node (lf 1712209) (lf 3350935) (lf 9224470989938833129480) (lf 9003056058540317540434)))) (node (node (node (lf 109962438312073) (lf 7718232147) (lf 3342667) (lf 108856349114380)) (node (lf 89464347826477860678582280) (lf 778333) (lf 9298122862643030704144) (lf 606222)) (node (lf 3825639465) (lf 66528306159669) (lf 9297978760649094119464) (lf 107757106135082)) (node (lf 179226167328839) (lf 3211529) (lf 127550328553505) (lf 9076689904751377694788))) (node (node (lf 679987) (lf 1761367) (lf 3162467) (lf 13153894412)) (node (lf 59926403915789) (lf 9445732885817342951584) (lf 7895990175650529263644) (lf 108856349114404)) (node (lf 4094074909) (lf 13798732086116386258998) (lf 9298122875837170237480) (lf 606250)) (node (lf 8560262142083443769480) (lf 3359007) (lf 74769609359368) (lf 13288161350))) (node (node (lf 14698373279) (lf 16711885001) (lf 3178869) (lf 1126015363751493644)) (node (lf 7583703057) (lf 16712016041) (lf 6420223629252828135454) (lf 16509747236)) (node (lf 12819325103) (lf 1144052860663316666) (lf 9298239972726016966702) (lf 1126034055449444394)) (node (lf 129756332400836) (lf 3522857) (lf 1125974681820938248) (lf 1126015363751493706))) (node (node (lf 160532187643941) (lf 14832853197) (lf 3441023) (lf 115454224252942)) (node (lf 33538661834789) (lf 13577380161131920359472) (lf 7896161313535881281566) (lf 11140677670)) (node (lf 1515697) (lf 9445881521099733975230) (lf 1044923633363648520) (lf 14093533234)) (node (lf 5436465169) (lf 3547567) (lf 4966170636) (lf 134154512400466)))) (node (node (node (lf 25840603766799) (lf 14363033811) (lf 3539285) (lf 137447141097484)) (node (lf 32438747504683) (lf 1827037) (lf 7600770212876601507868) (lf 15570108430)) (node (lf 12416622761) (lf 13724936103172250681396) (lf 8855337967672552390696) (lf 1098986069003108394)) (node (lf 48933166964805) (lf 3211535) (lf 891820489163980868) (lf 8707809066472044118084))) (node (node (lf 14429708441) (lf 135804116164807) (lf 3342691) (lf 1044943972181000204)) (node (lf 1433647) (lf 1908935) (lf 8855256896282189807644) (lf 409636)) (node (lf 12685058221) (lf 2039929) (lf 9372080988917983051816) (lf 14093533226)) (node (lf 1486246157188972619) (lf 3522847) (lf 882780298318823432) (lf 115462009143366))) (node (node (lf 10551960982613844549646) (lf 12765696389844770185298) (lf 3449251) (lf 16375513100)) (node (lf 16174686381) (lf 8255266891) (lf 7895963155152276619294) (lf 945847186716180518)) (node (lf 17114325175) (lf 114852675792889672658419804) (lf 9372080996614564446262) (lf 13153894450)) (node (lf 44535523139655) (lf 3309867) (lf 1044909887320375304) (lf 1108013059601662026))) (node (node (lf 1324087980348211239) (lf 8523604055) (lf 7600761199080276983824) (lf 134148203626510)) (node (lf 1499191) (lf 1153054011328954544) (lf 9371909846634584522782) (lf 137450094542886)) (node (lf 9445588753034933305504) (lf 1056881) (lf 8657649676) (lf 1062977062656868402)) (node (lf 7583965201) (lf 3293509) (lf 137447140868108) (lf 9224471030620763357266)))) (node (node (node (lf 1216014782356914191) (lf 64327135158341) (lf 3318163) (lf 127550328553484)) (node (lf 1417261) (lf 1826977) (lf 9371657643955939688476) (lf 16509747214)) (node (lf 67623924949035) (lf 138555110105300) (lf 8855364989270316662824) (lf 945864778902454314)) (node (lf 57729259970569) (lf 3457297) (lf 13288874054) (lf 9076843027138708570180))) (node (node (lf 14362787998) (lf 5973401685) (lf 3244397) (lf 1126008766681628684)) (node (lf 34637770743823) (lf 1630375) (lf 9298086840443081441308) (lf 13153894436)) (node (lf 4228341791) (lf 136905641238745) (lf 7600959373956556062766) (lf 15570108458)) (node (lf 59929625469003) (lf 3260709) (lf 7748380183268449107976) (lf 134153707094086))) (node (node (lf 270353) (lf 16846119123) (lf 3391869) (lf 107756703268878)) (node (lf 3959857203) (lf 62129722466349) (lf 7379517371482252951582) (lf 945847186716246054)) (node (lf 1056829) (lf 139105067245805) (lf 9298122900026426048596) (lf 13288128562)) (node (lf 122059751022790) (lf 3473717) (lf 8560235080896750436360) (lf 16509747274))) (node (node (lf 100067236446375) (lf 8523603999) (lf 7600815242275805528080) (lf 1044942872669356046)) (node (lf 65425170161703) (lf 7852679219) (lf 7379481348182792060968) (lf 4966465578)) (node (lf 178126521466949) (lf 2105585) (lf 2105358) (lf 16509747250)) (node (lf 14027432081) (lf 3227975) (lf 882796790993436684) (lf 135256305746036))))) (node (node (node (node (lf 1188989886728962057) (lf 6107603027) (lf 3195211) (lf 1098969576328445964)) (node (lf 57727112241189) (lf 17114587351) (lf 7600959357463881646096) (lf 1126007667169984526)) (node (lf 3825655849) (lf 8255332403) (lf 7379517376979811090472) (lf 135247849472042)) (node (lf 47834058006599) (lf 3482023) (lf 107760797122602) (lf 8560181070686570725444))) (node (node (lf 82209907429036952849072136) (lf 14295916741) (lf 3490145) (lf 891820483057057804)) (node (lf 59926403964965) (lf 1777825) (lf 9297915703657241051164) (lf 945847186716147748)) (node (lf 4094124077) (lf 69826975031351) (lf 9298113868637915480104) (lf 115454224449578)) (node (lf 128106595131529) (lf 3473693) (lf 14093918290) (lf 137452107808836))) (node (node (lf 1794205) (lf 14564384981) (lf 3482023) (lf 1062964968028782604)) (node (lf 1450033) (lf 1621357445551554600) (lf 9371909845535072895004) (lf 14093533220)) (node (lf 8523341871) (lf 140204578660539) (lf 9298113871936450363438) (lf 16375513130)) (node (lf 130306155323589) (lf 3227943) (lf 945830694041763848) (lf 1062964968028782666))) (node (node (lf 29140078370853) (lf 8389369941) (lf 3359103) (lf 137447141097486)) (node (lf 7718002739) (lf 138554573168812) (lf 9298059819944828796958) (lf 107763280150566)) (node (lf 2105535) (lf 140204578889951) (lf 891801246032773128) (lf 137447141359666)) (node (lf 5436465229) (lf 3375425) (lf 2818686988) (lf 9076843034835289964626)))) (node (node (node (lf 1206988891270283277) (lf 7718264915) (lf 3457357) (lf 4966400012)) (node (lf 128104447402121) (lf 778273) (lf 8855193843688383250456) (lf 137447141359630)) (node (lf 8120639513) (lf 64329148440629) (lf 9371765736944066543656) (lf 945863679390810154)) (node (lf 117661570236615) (lf 3244301) (lf 127552006717490) (lf 9224263857341322543172))) (node (node (lf 12080873624) (lf 65426781003847) (lf 3195235) (lf 1098986069003108364)) (node (lf 12617908397) (lf 942187) (lf 9297942725255005323292) (lf 115454224187428)) (node (lf 8389107765) (lf 17114800375) (lf 9371909852132142661672) (lf 137447141359658)) (node (lf 58829174317131) (lf 3408159) (lf 74770146230280) (lf 1098987168514785350))) (node (node (lf 1279072875734892573) (lf 16711884953) (lf 3277173) (lf 15570108428)) (node (lf 11879702701) (lf 8255283307) (lf 7379454321087469649950) (lf 16778215460)) (node (lf 12819325087) (lf 138555311210682) (lf 9298086854736732602422) (lf 107757106135090)) (node (lf 129757137731789) (lf 3162411) (lf 882780298319118344) (lf 1062977062656868426))) (node (node (lf 160532187676709) (lf 6376087639) (lf 3473791) (lf 127550328553486)) (node (lf 64324987412517) (lf 111225898279994892218925104) (lf 9298113863140357341214) (lf 8560235097389424853030)) (node (lf 1515681) (lf 1153061708849987774) (lf 3355713548) (lf 1098993765584617522)) (node (lf 5436448841) (lf 3178821) (lf 115454223958028) (lf 135254024044626)))) (node (node (node (lf 43432789811215) (lf 14631469267) (lf 3424599) (lf 107756703334412)) (node (lf 1342130966160048171) (lf 1827033) (lf 7822131141761518780444) (lf 1126027458379579406)) (node (lf 16711622837) (lf 13724918087124272185396) (lf 9298059825442386935848) (lf 1107993268392067114)) (node (lf 57729259987013) (lf 3244303) (lf 945863682545041476) (lf 115461874925636))) (node (node (lf 12215107736) (lf 14430134471) (lf 3178857) (lf 13288128524)) (node (lf 26941189349415) (lf 1908903) (lf 9297978754052024352796) (lf 135247849472036)) (node (lf 12685058205) (lf 66528440393833) (lf 7527055302971760164908) (lf 1098993765584617514)) (node (lf 1679437) (lf 3178789) (lf 9126920200) (lf 9076743949046417866822))) (node (node (lf 270367) (lf 16846135515) (lf 3187075) (lf 115454224138254)) (node (lf 11879653521) (lf 8255266859) (lf 8855193846986918133790) (lf 1062940778772643878)) (node (lf 17114325167) (lf 114852675792889672658288700) (lf 9298086864632337252424) (lf 1098986069003108402)) (node (lf 52232104534087) (lf 3326251) (lf 9127215112) (lf 15838576714))) (node (node (lf 161631296618535) (lf 6376054815) (lf 6198817656675055681552) (lf 137447141163022)) (node (lf 65424767508519) (lf 7986913395) (lf 9298239963929923944478) (lf 9076897053841562697766)) (node (lf 1613893) (lf 2105599) (lf 2105356) (lf 15570108466)) (node (lf 14027448525) (lf 3342661) (lf 3355738124) (lf 9224480037820018114642)))) (node (node (node (lf 1216014783430656015) (lf 12544308438262711230546) (lf 3375457) (lf 129749620244492)) (node (lf 26941055131685) (lf 1810649) (lf 6715371533333206204444) (lf 1108019656671526926)) (node (lf 11585104751533025091634) (lf 138555110105268) (lf 9298086847040151207976) (lf 1044943972181000234)) (node (lf 99135754527527676485877768) (lf 3490065) (lf 17248600134) (lf 129755526299716))) (node (node (lf 1261056277933719577) (lf 5973401673) (lf 3285391) (lf 115454224449548)) (node (lf 11142112670088899641358) (lf 1908841) (lf 7896161312436369653788) (lf 13288128548)) (node (lf 4228309039) (lf 9445854497302006923448) (lf 9298059828740921819182) (lf 1108013059601661994)) (node (lf 51132458688525) (lf 3309861) (lf 74770146476040) (lf 135253218738246))) (node (node (lf 1319071) (lf 6241869909) (lf 3416479) (lf 4966400014)) (node (lf 63225878454323) (lf 13429788193594314407980) (lf 7600878300367170224158) (lf 11140481062)) (node (lf 401441) (lf 2089087) (lf 9298239994716249522262) (lf 115454224449586)) (node (lf 13960339654) (lf 3424567) (lf 115457848393736) (lf 16778215498))) (node (node (lf 1384489) (lf 14967070935) (lf 8855193839290336739344) (lf 1062957271447273486)) (node (lf 11437512784544570728486) (lf 8255365235) (lf 7600842277067709333544) (lf 115454224252970)) (node (lf 13691846853) (lf 3219847) (lf 135250735710222) (lf 16778215474)) (node (lf 16174948553) (lf 3293511) (lf 891803990382395404) (lf 137455463252086))))))
set_option maxRecDepth 524288 in
private def p12489 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d2054c0a70151114e12881b4889f02ec03d444d8b1e0cb2223c85303150d5e0dc880a86830d041ab845d088510fe077806e8873204405d8813012d081e0be8207036510ae05581c1015302a412881b2865702ec04b431788560d8a16fc04300190b060cd818a81530264171811b0151048619b8316820b076441181b081b304840918174816b00940084069887201a401686b480fb03ac1904069901e20b4408841f10260ac4205839102e611441a180a71082026404b811b016a0af421f82c101ea01f403f806901b2164408242c1865a0cac1af834b00d60d4416082de887f029c11786370d1207040088019036110f6045806a840b06e40be8205036510e60168776886f0e441ea4433906601aa218c1b9085f209c0d8442d87e6107c171442b871211c2214c0ab03820b8a212c1b10322108e0db817e820b04fc0828125023e0f840f1808900d5107601686de880707640c643b5888a0a4a1bbc057076905661bb8158809f0164027435986ea0d62145c37305150fb61ba842286c30dc41b0436386e20d8a177c37505dd00fe02d803e86af0dcc1ab435b86e60d6a1aac37306a90bae1ba82ea87570fb41d543e58852100a1d9c42907650f6e1f283da87270f941c94391883a0e42207c447081d105e22a841687bf11541ef43e388be0f8a20cc4690831108621f844e883f114c21e438f88a60e3a20dc45908710e3622c838c87d7115c22643e788ae10da158c43305610a4e212829287a7108414943c5883e0a4a029c05700a5009e02e802680ab015c02a43b783e621a21bec37710cd0dee032841a86df0dd4425402980ca00a2015c06500550bd61be82f486db0b640d9434186ea200a19fc37b068105861bb836e81fb0dec19f40f786ee0db2054c351069d02860b0829308560faa03ac0750ef20edc05080a709b502862c08583056210c422983d3012e026c05080a903c203f407b83e6876f1ad405382b1085e10c4216845908a6115c1e283d3076e02642c6858f80e601aa2c6c0a7017202dc39580790b1a163c041806f024a0f9e0b0811f07c20f9a0f1c3e702c101d607d86570d8a00b43f081e300ea025406e84fa80eb021c03a47f782c20fb41f546c5805a1b1232bc0fb0fee0ac42178459078a00b403d80bb0cad1fde05382b1086210b4229845707a60edc04c80dd00dd1cae0438078859f0b5416b82cf0e55078e158842f0862116422983c507a601e441f80870cad077e0ef81e30f0a0c243fb41e3860a0c1c3b841df86020c0c17f8772818b078c14c81de818303040b180c487b311a41ec486b8312213e1fd83b8906f10d4035480f885a0ac2203c40703690fbe1fc845707dd168642781888b3f21340bc439b87ca0e6a1cbc39700f50e6620e83988b170cdc1954585901e20fa2bec18d07f60f422bbc0a7013114de1e28459077201ba27dc06f086b0ac427d83b686f30ffc0c642a9906201e2151c83700f50786418807a839f10d41584173885e0ac20b5c22d0319059e2d0858b06fa0de40f0816b05ce059c2bb82a90546073c435853882cf0aa4151837d06f20b9c0e781730afa059c061858b0b0a21ac2bb80bb0a6d16160ec8585057a167a2d4c19702f115de2bb80ab0b5121ae2bb81c10b51206615888190311121e00b848690d30dd406582c305dd219e141836e90cb0a1c11d486383f209b415642ed86ea0bb220dc20100550d6606482ea851704c41ac415985160564159836e876b014c12a841b076921861148216873b0a4c1ce803e873f1124214839e8083016c020429b845606020f0c2a90536078242fc237007111960d0817e809f09ac098835b009e0ea6232842907510e2e1c583b490bb068400543ef87de05f242dc059009d0e8622a83a088470324177439d874211542114387870e0e7220dc38b0835216622083ad88d20eb2228c45908a1215e021803a901b20340bd48558456060a429c8190561202e158880b036105ae0b9816b015d11161c38444879b0e2c1e648518316213e0bd884d903a0fe2425c0cd03ea0bba22ec45f08b921264078098908f05f41fb8845878201ba421c83b00f120361df83f5883a0fd229ec1790a1f0ac41f784fb88ae10b2144c37705120ab2271c29306c2119c20f44db8562203404b401789c6006400b84da89c7138c00a853c88570e2c21544278a1e051c27d43898712109c149446788d2119a417c2b1105e01da1cbc021078e114c1cb43e188d20f821b2c37106c90fa61ba82ed02c2111422383e890830dcc1ba82de902f089c10b4411888211a420843ff883a0ffa1c0c381102d20fe05d809a907b01b441dc82d07850f5e0218030870b0e141eb482585b206d4412809a9073101c0c443cb870a0f2a41bc3cb031a0e14200439588b20e52415c82b05611026229840887830e141e0483580de20ce41683ce88271074209407580ea20c6158882f878a1164217482d88ae0eda1c1c3830365202e4058408905710cc414c40b0369209e2028178904b0f54205c41d08150e0e20582b1070610ca411c18d080f0fec20348218366207e0be8405880a207622b83ee86ff0f441bf83c500ed206e0dc817c903310bc1fdc45907f5205e1e98098902b0ac4406809a9027114c1e9481188620ac2407c2b1101b0f4c405c4530861202603d880787a2201622c83c4900707cc06582c305d9) (ReplayFast.packedGroup 6 0x1e403b812b02160c4406d80f106b20f7241bc20902e50d66222835885bb0f6416e843686470c8c18e824d022e03f2150c2a1030120ce0dd81b283ff07fc17242a183060a8410b4829814e18423b2c0bb0e051cfe15a82b90e7d0ed602e83b481530b4c054414986e20522395c72b0fad19de33b876486530bdc194433585a60cd2395c2d10e551a3e184868e819307ac064435386e60d4a18ac2d106290d261ae834885d30d74174482781f6113a411c2d90f590ce619c831c903320643d982d90e49206616b82d50e35200e16a877e82cf0d741d2834b02ce058c1be47ff85b21c0a3fdc2d90e691fde089810282c30d740b083a48feb0d7419147d98376180a39dc07f00f111ce239872705aa1cea239c2d705b21f321c5c7d705aa1fea19ac2d705b21f62171c0eb05c501f619a807c86cb0d9402a838b08e50c8619c8320843b08743bd47e38e760c1c37f467786060c1c3ff46758cee0be433a4161869205440b047898322063a3b8c77105ee1dba3b2c77d05fe1dfa3a1c3010ec910560538096881f0b4420743ab87561052395c2d90e850ea61d4828a881f0b4c396440783b2101c2014293881e0a4a362c391077d15de05688448897021c2bb43cd8d8a203a1bdc00906f60032046c08d079a112a36bc6d7015a17ea36ec2d301311b1640e85a88d1f0bf418387f48d130bf436e43e183320f82171c35105c519ee3b483070fd1136e3bc82d30e050f861f084da8ccf06640c4465f860e1a4a09bc0f3026e00c220fc5910d1e0b5c32f43bb805a1a42171c06f05c6107c1dd45a78b4e1a3232bc3f702f917e6047800c8b4f0b6433141b585b206d22d1c19910a1167e04380ef00d9164616a82d90ccd163e0cb84288b1b047404c4567814e20d42b343b586ea0ed20a4c05702910d5e168835682770bdc09d412185ee0482034c2d100d1013e1b9804e85d707d4175458b85b206c2145c26b051503de0a880f6838b09940e240c981920bb21adc26b06b50ed60fa83b506dd160e40280e300f505c611c8218818705c40b280c285d703341754577814a01aa223c197088d159e169857687030abc1c043a586ba0d3a0d7c179035e062218fc05f00c6217a124c339063d06761d2885a816706740cb8566816302c40b480b284030034004824904020ab22c0c0cd03ea0bb2287c015028a0152271c67308771d8c0ec875c81ef0a0c1a380f6854309fc21d41d1837605e20e6c1d10542073226dc19902f10e9e1d382c8887709241c34205840a0f0a21bc197058e06241d3c3ff0875059e17482e703f60bd2055c239042902a605580a9086e025a0aac16702a903660b380d8870f059c43142ad82ce0ab20bac16702e90e061c0806e829309f40a484e287070e1c1d3425384a60e0a237c11d102911a60dd880a88cf08a410a442583b2109222fc1b708490e961d283ad00a50fae1f5880e854703ec1514457810e01da22ac2f70561022616c8088889b021c035883b00ed022604481b08883065c40c4329866e0ca221ac2f70b1510ce2198098885711741e944298a1e05ea1c4c82907a90d4e06483590882112422584670fee0e241a98362884b20e40d84423888a11ba20ec1b710150fa6052883687b3065c1ec43e1909a06221ecc59f031100a6015802901ae0032162c33705890e3e116821b04290d36116832d84ba086218ac1b90699078e12e82e082ab04d4067817482770cdc18a4125838206e42fe410d90220ac420483ff071d02e60ec81b0816f010c00540a981560042044c0b9081901a619680a700d20d0c05b8811101e204c4168099011201bc06e875481132044409841f081202a2041c34f069605541be4069810601a43638343014e022405b87968113022405fc2b70fc502262d185a7014e01c440882b1101e204c20483ff105a026404b813b057a1ed427d806b021a049404481e307b202fc1c7c1d9071d0e061c083ba871f10940c4437984a206dc1b6437790220ac420483f5069b06cc1a0c251042e086c0be408381060cb640888130812107c21585f8862709c41bb42e1846e0862097c25d042d020e1a180a7010602de0dc88110562203c204841f07ea20b40d982e305c205e40be806f00d6097c09783130681020e21a8069065a029c1a68811071e204c204841f0132025c09d80b7010602a43164207845a081a054c35f036e02a21afc22703050d36034832d0dce089c4088409042e09441b681b703050cb605388111026025c37880bb0d2107b612e88168107029c0e08013002210a403581b105c2016409881ed010e020c1f4420784a20862102c82d08b1075e37180bb0cf504a640882b108120fd41034075856207641bc406980ea0adc0344075883a01d440888130252025c05585f8825302ec32c4075883a029c0b982b11022203c228840b1026107c41680970132046c09481b305c609441a8834d06be113420e82b108160fd403a8203045e081422a8788825301d40e081b90c5901d603a841c81730e1404b407580ea115c35f822f02e60fec0c681d90cb101d61018343014e05cc40883fb08a2204c20f8097013202ec05c80b708ae117c03a82bf0d12062c0c6819103d2075c21182e105c60bb4094844108ce0f841b1811f01f60cb222fc0a708ae20444098097017608bc3444459810a01aa22bc20308ab0ad403ac2db0686)) (q (ReplayFast.packedGroup 6 0x1fd418e811706720adc04182bf00620b6c185834306960334024813f02920fac02080fd06e60164193849f0a0e03fc284405980b214a20a4c51b0a5e144c291852d0a56056c13c8145848607ea091c01b01ee0d74172833903520c7419e841081fb14d4193850c81ef006c1ae82e5067206a40b0829901a30a6c0e540cf803605640a840838106052c08140cd829a055200dc7f506ba0c7408b82e5003603f4191829b03f1006e1ae87f5006204d418e8117003605bc1b4812306950236066808c8083033c02c836108d611c422e83b3033a143426c80610082147a02cc52f0a6a148429984a9047a0dcc0f58058819f14a42698501028e146200dc35d063a0cec172801b0392071c0ba836704b60d2200ac49508ea0054255401b86ba0c7400d832f0695013611e81fa8037013400d803101a2033c1ae831d06760c9417282db06160d0c19782b906660cc41a480f704ae012414081cb03ca05142ae85590ac20dfc1218148828b015c02784a5097212ec25984bf098612b42638107048609ec0a08352809b006c1ae831d06760b9416d8343065e0ae4198834901ee095c02680490502072c27884e9093213d427284f309da07941ba827901ff090c02c401b86ba0c74197803106ba0c7406880cf06760c9417282db06160d0c1a4815104ae096c0248175050206b40f2833301fe08f400d814500ae09dc0fd854f0a76051c2aa414583d2124a00dc01b02ba050c0a28275047a11ac236845d082e08c40ce84e7030e13aa0cec26706a9057627c804f0939006e11e805704ee05040fd805300360eb4134819d02ba0f1207fc1ff04ee09340a0805307620ecc1ef8471028a14a407f8548849b12c4027855083ff125c02784ee83f70dcc13381fa83f30a7c15281ca81ef03dc0fc81fe83f70f4c22e835483530a54136816082af055c0aa408d820e01cc04640d586ba035406c816f069e0d2c1b5836904ae06a415282f101f906a61c382f482a30d741a5804d069104ce136827f02e903de12681a8803712f4265849b095e12dc0a1801a80630ba407b834904da0d741a582e703f600c418e40f785d20d7417381fb063a1fd4099826d050605d419e833b01ed04ce174835d05ce07ec08b83a5026605440b782f3049e0cbc0b0424f852e0f9a018c25b009205d412780308823096c0ba41e989be1374270827303d20dcc02c437f84d2099c26240f781ee059a195c0bb06fe0caa207c1890b420fec41b43f9896212fc19384c087cf0d9c1f380fc87d709cc13a8520827f109c0a1813f0a09051e0a3801a87cf05b417a43e38c0e18040ed860887bb0c144074221844205d21ecc2f707d604821dbc1b705d100de0218036807f0b4401f43a983b210740c1411f87c6047a140c28103ee05d21d1c1d903110e7e0528096873b0c0c17e87f2871b066c435843c8717036c22b80e1107905a607280e102d1036e043807982e6203c402882d01b601e21c4c025015307040544365837610ba19ac3b906690d8e183846e86b703d439d40db81b601b209bc13700650cfe10d812e862302942c6404b809600e2175c30705fa20020b4c84300d90446052884881e705a40b680f280a3010c018803300a201140798111006d0b1e10d8310848307641ab410f805a1f2201fc1b90849001e01686c6800b022c0cd806d07720fec1c6841b0316001c00282c705920904087803f05d611141d142c3814a1b42150c02d0f2d09f618382fd0f51091601687ec842308e411b87b083b708a4097414584ea0a8207fc10700e603fa02dc05b04d20e72046c3b700060b0c046401b84fa006c1b240c98192006c0a2836280ab07ac064841103b501060a0827b00a900060008109048a01020d9c4130816084415781b283eb16041cf81f4820b0abc082428b82620d6a02cc05904d610ac145431b86360cfa1c3c33d02e90a861938360833b09dc0ce41f583ea0a82129c30504a50db603d8807012d0d8e42c80548113029c044433580da03840b9431f90c21d2a188c80d00dd0b760168736859f029430142ad81320aae1e7882d087d0a9e1d4885a85430334013429d844e002a080c101047200f402582188513029421f4235814a01ba01cc04300710896112800a84030cd4167838b05a21cba005c21500160a820eec00b04010556005815481b3002c06c41ad80160e1a0d5c00b051105d600582ac82df002c0ba4165808617e205ac06f0d8a02d2061c235065902ce207872a811f06ec1b64065810a01b2031c21b0b41002e005859280c3140c28f801b09b1017e0528380802f0b7441f400b86220c7c2ce806106220c7c14e816f00ca017c155816500c6077401c8037045a08e4081808f00160adc06180b3035a005c2d3408f854e01941558063011e06aa030c31100c2018c113803086b3089c0554311805a1692059c311016616520d6c2a7055606b418880170afe15ec2bc8303088d025e16c8096862302cc2cc819b0ac90bb619582dd900e113a148c389012d0a3e05d844c811f002404781a8802f019402f801680ef02ec03b40b3816615b40cc859a802f005c1478481003611e2147c06500be121a0f8c19710a1067e0dd882082bf061c0cf415b8522057c0ad828f05da108c1b1412b82a61fda085c239065903c6043819707b210dc16e81890b4207c41fc8401105a0f9c1e5806d0592) (ReplayFast.packedGroup 6 0xf8400485c70086013410d803300da04dc079809106f501b60008733015a0d5c065806b86061ce2026c17d0cae16841f883cb03220fec0b58022807b1c840f1873480470b7c1ad8856803302940dd808f00de004c0be817904be03bc076885b04860eac10f40098ce600f4004870302420a3a004c019007a1d8438087750176051c05383cf105a01ac22c807f0baa010c004861d004602a201ec673009a00640448777010e01c406087ff0eca115c226882f07920f0c1e3809d081620b4409806d01e21c0c04d811b02121dec187830d026a0d3c01e80c3028900f627180c509fe15042a18119007904d612e876c82130e941bc82e881e31d9422b83c710261ffc043882f01e2050c04d811b02ce1dec17b862281e31bfc383825d065a0bdc00a87048113013404480870ffe1d944178457089a0bec1e4809d0412083410781b3036e0ba43bd408980321dda026c0190cd61d8437e81430c310066084876301e20614271867306861d9402687030ef2051c053808907a20db400c81bd072a04d4010404d8e0601343bc415585f61dea084c1090ec5054e40f858a821319cc078810905661db43be825d065a08b400a87ff08061dec1ff845482130acc069c70305b2034c3be40f1856a1d72069c0d30602214a026c0bb02120134106857c8007021c0ec819701e2000c1d1415186020bec3c0414f814e0b4c17680e50871053616981ce829700b43ae4149814a021410280768213029c08441478176013207fc08705a603fa0a2c7690c3619b437f8143814a0a3a0a0c22b000104fe11b8466827b094410a882b0436074c3c4842882770c0c034c0fb00d104d60a08312826708a4000411f83b2044e115829b0306064422f40eb842e102422940df814e0f041c2806f01be1b7206cc20902f5032e0dc82d101b2086c065884706a203ac12440b7805202da081c11f01d1035e0dd8376812701fc16f4037810a0aa201ac06d07720ef441683fb083611442108034801b068405b82df001a035c0898092801b003401b407d8072010c42b8153020605b41bd4045808a01f402c41278446077201fc197007d0426169843881ef03dc08441238d2a1f440ec87ba8193047418380c88243029c052861e823f019c1544117814a0caa08ac22704250426123822081ff029c19540fd838e03de0d1817e811b1034046405385b202ec1b6844f002e0e5c09383c9027a102c0da858b04e209840298313075e00b408f40618612018206cc32105c60ce206ac26b054d034e117840281a3021c05d882e80b3016442782c0808b022c0cd83a7058100be1fb8401032e06240c585a9035e05ec13981e7038a099411e8292801b010c05b800d01ae024c08a8045005d033e10d8850819b0b5c16a860e81970b4440d81b90859032616b8584818f0b5c07d811d002d02be11383a8811b0fdc18a4083815a20a2034c831089d018617d83050f05016e17e83030f850166045806c80af065c207405585ae0d8a027c2d504a50136169841480930c0c175404186120e7201ec24b063500d617b843502420cdc162813b06520b240f982670286090c0c6880f04f20d1418b4031805a1cd2015c1d90fad006e181806880330b641484003909e01aa000c03100021fd409a835d063a045c06a400186ba1fd400d833900020d3c1a5837d02c600c409a80ae8003006c1ae83390002000c00ac349050e0582001c00106ba0c7400d833d06720ad413f812f047500061ae831d0fea045c01882e500360ce40668003056e020c15f82db06160d0c000801903ca0a640b083470092005401583f9033a118c22280d9018e0bbc26484b5064e130a015c35d05ca00c4001800105b60c2c027401586ba0b9418e801b067a0ce40d480350062000c06782b505b60c2c02787bf0fba1a740ec801480330d74172831d00360cf419c81a902ea00641ae831d00360ce43fa8117056e020c01e401982b20a141a4400383fa034c0154001809a0b6c1ae82e5063a006c19e8339035200d43fa8031059a00041658117056e020c0668055056a0afc0f2829902c2033c1a380030abe15342a984f70ac60c9c0a3400381960104177844907ca000c00c81f50cb6021432c40558aae153c2a2848b011a156a026c35d063a006c19c82cb05ca06a40684041891212342428483030e01cc37540038a8e152c29f823d0006057a01ac1f7050206ac1a4400186ba0c7400d833d06720afc17287f5006204d408b82db06160d0c02082b5056e0b2c041805506960d240668049026607940fe804d006a053c0b780c70002015c29385350a2e1434253849106e2090c084851f04f2016a02bc19d0516128a000c46108c60e8422282ef0a2a123c23f80010a1501560978864809b01341468055088611741aa851f04f6136202ac05504f611f41b7851c80ab135c1f684cc809b0134250851108fa147428c851f04d6090c1da404d80aa013429885030192136202ac4d300b21402026c057033a07ec22d8243075a133c27e850f08f5010600d835d063a0b2c1ae87f5063a045c00d82bf05ca00c416d830b0686033c09181e503fa01040ab8057009a146c26a85130a4614b413d8144809b0134139827709a1013607b804d0a3e14c428b850300c2061c02a40f789a6140428c80598192149202bc05700ba11da020c12303ca03dc00d80cf06ba))) (q (q (ReplayFast.packedGroup 6 0xcb4097821b03b601340a28090809b1e1c3c58119009905b6016808d03da1ed20a2c0ef0f79023601680f1028901b6036870280d70c2403540718aee0232036c16d00da00b4038406d80da05b6078872082d703c431b40cf83320cb4067812e82d3022c35f414982921f22054c0a90e19059e3ff876282c70b643c8406980020ba410d806882c315a42b583c482bb0adc3b440718dfe01c4393415b8f9a01c43b941518f721f342f0819906c9051603887c8827f200c0a286fc826b04d409f410b86120c143bf40e386120c1438440d98d1e1dcc17c876e81171ad404580d90d62001c08586bd0d9a0c0c32c86c105b2076422086c9056e1aa405d834d0545031e0cb811481171b3c35880070d6a196436081d901161b3406382bb0d51031e08e80bb01c62092045c6590d9e0c1c06c86bd0116110436486b1018e0adc3544147833204560b983fb03160e3c21440cf845a033a079c225044e0142071c25102e1036635a80070d621b0432c82250d960bf416c80ae819708cc08a408b8d9e0b5c3584089805a01c615a808901e201c435786c301b20572044c0f100e20af43534071828e0af403882d90116032c04480f1056a1772045c0f10b7a180405282b50dde022c21980e707d101c615e80f10daa03c40018473028e02242e3400d80e21d8c071800d00e2038c0a882b505b203cc0ad816102c604a418082b90d6d04a60dd812882c7000c0dd804f0efd058616c85f70c3a000c312830501a217a20adc7530d66185c2258003105a0f743ad415180e2038c30580f30df606ec02786ab00061c22071c0e300e300b40a380f10f91003615a80710019051e0ab8071028e0ad40064147805a051a00bc0e701ca005a0a3c15901e2051c0ab815b02a21b1c078801902bf0ae40ef415d81e21b1c16c80f10fe2036e18380da82b703c406c4159805a03c439a414782ae051c0ac802d01e21e6c03880f103ae01520a3c15700e203c4016814682b300b4078870e82af0af401680f10de10266052809882a303c4324414f85a21de20a4c2d10fd503ce078876c804703cc01141478dc6000c35d4007800e1ad2092c1250fb103360668614828b0b6416b8766826f04dc3944015865a097400a413f827e1f7a0a1c2d701f103c6078876301e21a3407882bd03c61f7c37682b90fba031c396413f85ae1cb2078c2b903c603c209ec67106061a62078c13f053a01240788591027a1a02078c1e301e100a60d0846510ba07f401440f185720a7407888030eaa19dc09e40f182860a7407887a50f4e031c3894143846e119c09a8049027b08dc09e821882770b6416a8718826f0b543a0413585b20b543a4413186060c1c35141218ef60be43bf41118e0a0be438440ff860e0bf43504049809203fa078c2bd01e103e608e811081e3078c15c80e301f203c411b82e1042a094410d829d101e20ac40e81d3031e06440bd86e6823303bc1ec410986060bf434f40ff81fe0be417b878481ff1e0417f878281fb0c0c17e86f681f30c0c18386f881ab04c406a40f386120542078c2d50de903b608e80a50559038e15e86de81b3000c36340cb810e0b6403c40c385b21cf2060c3f101b205ca05bc08707d102a616c8712812302940dd88468113021403cc16900f101b6016871c80d306dc0a940538e6a01060168702807b05cc2c18814806b05cc41583fb04160632019c45507fe199a011c0410ee1002611681910045000e0018033001200b40f686908067000c0048343006600d4029802d007a07b4034403d805a053c0f687c7007a17640a4863e807b069c02180fd016d00d60018009005a07b439a4033800600240198035007a078c016806d05721f9c0a1864a80db02ec1818827078e204c03682d9073e03440f1864480db078c034c7c5028618fa01ec29d005d00d615a802d006a0acc0f687b6806b00d416c813a806b07b43d540338006002401a8069006600f4044806d02d2021c39f4089860601b60f687310ff6036a034c003001200b415a803d83da1c7201ac009005a1c6c0f187268007000c34080350012000c346802d007a0c0c03485ef021617ca034c0a501ce03841c0403d805a17c400cc2d9039e0ac41c983c107ea102c00c40358006198a019c02d001100be01687b4800700240018035005e00cc16c80bb0c9e021c1c540338176050c1cf802d07a20f541e7880507220fd4205882d104e00643ce810b0f2500be05d80330c5215d42b98641010e03fc22b8805079600b419a863f005e097417086308067050c052802d0f8a0cb40ed82390fa600cc3ea4035800600241a180350c8600f4029c1d900a60b6405d80e501c6205201ec009000600d4321802d05b2002415a8633065a076c11c86390c760bf40344035800602ec0048343014a00b401a82d9012e0f441ea83cf072a20141c883f5081620b44138019007a076405c807b036a00840df80f9062500f601e832d056a013611c878c807b0acc3cc40358012029408781db05661f6c3ee803381de14dc41340038c220024016872d0012162401980030b0e1c443878087065a076c11b8239045a1c54385871701de00d2001c1bb007a076400183e10e621724097821b009900f60dd8735065a04bc0ed821b02fa0fdc1e082370e3e167c3de40338e2606ec01e81d900660cb4097822d04360fbc20140338376) (ReplayFast.packedGroup 6 0x4bc10d85a7003a0adc00a86950212163a00ec02f000a002c007801b025e086c2d382b70d2a065c2c7817b060604f41fb80df0cc9006e2d3801b05761a1200dc65d0cf204bc10d801b0cfe0adc00a867d02321a0a007c0050ce60eec002c01f005e002c0078005003a008c0c284e3056e04fc01282bb0ced0096220877680470adc00a832d025e08b410d80230eae1bec3a782d900660bdc15d8758804707c43bb401f800a002c3aa401d800a00bc005801f0eaa1db4157818509c6083c1068057080e007200fc005005e002c3aa818509c6059c00f401d856e1d82002c023001e001418182fd057619dc00a87fc800b0adc00e802f000a07640118025018600ca00ec005005e008c005801d0065001601780050046003c0058791056e1f440cb802b002a04d408a402b832e00940bc86430e5a03bc05282c700a100960cb84410b420cfc09a402380460c0c01682bb0fdd008e017810f03b200b401187fb0049008e00582a0803b058c054400f801e1de4007800b005e1d543b1803f0039003e007802306060bf4183802b01c2039c02c804d00be194202cc74500be194a015c02b00460c1c17e8303001e03840738567009a1cbc0388614809b097415d831e8057008c181800f001600ac08087a08057008c18382fd001e002c07080e70ace1c640ed87148047003c017800b00460134059802b088200cc15b87ce809b008c0c280c5039a02c402681d90372020c29c404d816202cc3218185018a02b40e183cd0a720adc09140238f3e061406281cd01621e44041862d03b200660e08538801f002c017800f00321d443b5875f007e057200cc00f005e0064157820f041a101c15d80228033003c005802f00321d443b582410ebd006600c84db030a138c00f401989b600643a7401f8882007615b8776801f00bc005800f06120384073801f003a159c02f8646803b1c9c399803f0039007e3ca85670e1d007615b8730801f002c002802f005a1e5c0a4817307f61f240ec83a306ae11040c881650fc1002e005800f0ce5002e00e800f000a00bc0c284e3003e1d8c112800b05760122005c00b065a08b408281b7046603da00fc2af003e044c3b1401f82aa1db200ec00f005e059c0868762801f001407983bb005e043c01687fb021a0c0c07080e7001e017c00f400f857601aa002c0050ce600bc00781d9003a00142eb804d0eaa033c40181990cce16841fe821b01d501360178005003a013400785d70eaa0164401819903b2018202cc19900b206640ec805c80c3199c1fd80c10ed901762d0821d0ed901660c280010876018a026c01d005e0014007814f0bae05b43bc404582161db201ac06101b100760178005003a003c01a85d7008a200c08f404583b20adc3ff877703360e3404e83b7084900d60178005001e00740a7811e80471d0c3af401d853a00bc00780050576008c00e81870dfd007615d802f001e0014069401983b200d2007c763000b00740078005005e01141dd81db0b220134340814706060c1c00c404d83b616442da85b9060e035c2d54045800a0894022401d800a0074022c00f077500c6184865e801f0014017800f0062076c2338861045208b4128840705aa0adc2f180450ff100c6002800f003b00bc2ed846704520adc11680450fa1003e0178031021e00b416c81d9030a00740268059060e0b6400740598f360544326404d805e0014018804d021d007601780050062043c01681d90686013402c801d01c2039c02f8381013a01a43154059809a0d0c00e80e101ce159c3f5401d85b2076440581cf056201d4415839b07fe09bc13083a304aa007411f81ef083201740b083c50cce165a026c2d9023d003e15883ff0bbe199c3cb4005800a1a3434d800f0cc5006608086a2801f0b6417e80ef101e20b403780a50be10016017804d001e001400c82fd05b200ce0ec882b040e01d200cc04d000a003c00c8059005e003c02680050032076401982d902e60fec0a1866702dd00ce16c80af005d006600c80e101ce017c32a4019840607b43d180190ca90016017804d03b2003c3a382fd016a040400280bd017e00cc38b84690c2500ce0ec80330e2502fe2e084690b5902f616a813b0b9a0664333816b01990016017800f009a1d1c07782fd016a02bc16a82d1040217341af8227000a07240e38181026e06940ba8259019502d6196812f045a086c2e581ed0b461c4a02cc10100910136017800f0fb603bc39685db009a1f7c0a28642809b03bc196822d00b20adc3e8400f877600bc007802d021e076412282fd0e6a0b643cb8025888202fa007c02f02fe00b4026800f05fa061a00fc2bb0c95007600f801d017a0c4a007c2fd01de176431f80a5004a051405a806f036e0efc1de83c103060e44210821b001e0c640a680d4809b00b43e5804d030f0b64086417f85ba00bc17e802d0e4e1fec086417983b21f6a0b7c5b3011a17920a1c7a904fa050c317414585ae051205ac0a5016905b63aa876303b20664218416b909a0742036c2d70621013618482fd0fd900be0268169009a1ad4078802e809b0af43ae82bd009a20643e0872100da18da0a2c311014a20d2017c2bd005d03b616b80ec811b0b5c036c30701f1013615e875d011a013435f401585760052026c08d005a01340b58632809b02340b6802d00da0adc3d688230f6a)) (q (ReplayFast.packedGroup 6 0x189c3c580ed0f1d003e078863700e21ebc07687b280170014008800101e2003c00580130bfe1b8400a81ed081a0fdc0104013803e004c0468626801703c4101803d0015003e00380050022000407880190bfe18ec001800f0c7900660028011000203c400a840d07ee00740978021003203c4233802b0422003c3d940218dea01b41e7882d00c1007607882290033016c02f4011800203c4356860d00321c2c00286d300220c1c00e872301f601a401b807f0b86011c0218026803b03c4055817104360944038871a803303c400f80050da500060038001003200840348085003a007c01185c10cba0024386401d803201a4042807f000200840028023003a17140238043005e009e01980510466049a011c023008e00d200ec069010a01ac2d680090bcd00660008044802b0f041c2823501ba01d2000c015000a18140138005002a001c32d86ed03b20294014812f0002006410d801d02a500a604686f480331bb400080630162073400c86e4804f03c40624015804e00a405d8007002a1a6c034805f01de01cc1e083db00de02540744029804e02ec003802500d2021402385b9011a16aa013c03f005200ec01f8027004200d400f85ad0b8201ac2e240298052039c072880900b100ee01f80250076011c0178049005100ee023803f004a008c026804f01ea01fc02188570076049c028403f804e0014003803f0b7617ec32d86ed03b2011c028821b044e017436840478452218402383d6807f00fc00081db0dda015c37982ab012d00fe02a86f4804f0194002803f00ce17ec02586d1004e1bb2025c19900961bb201fc065000a014c03180cf0dda000437285fd071200fa031c0630dd9019603c800680a70154029406181e21a942ff82890de60894370802b0dd9014e029805907a2201400286f500f603940324053823a014c00286f480a7039c014403d803e1ae201dc2330075003e17f800e807303240064017802e0032019c03900f900a601e800c8017002c07886a4800300940028001000a009436f40018dda01dc0008343005a18041f182fd0066196a000c6ed005a001c00086f100520acc09980fd00d61b9a000c02900a61bcc00081db0dc5014e03b802905fa03bc02981bb00c201ac37740018002086c0dd817d00e20fcc1288813074a046c03a86d880a70b0c029405d837605f4202805c80ef055c0028076809706ec02540778d4a00a4370802d0dd204bc376821b0da601dc04885fe80ef03bc09986f2805300140f68077003e1bb40148005003e1b7a014c089005101de00f800500ee05043794077800a1bb40f6808100ee196a040c2fb0d11018e32d8227102e0854116825100c501e6042806880cf0bf418386f303b61b6a013c0670cb50036013800c8013009c0044077804e0432019c027006501d60138098802f009c00b4071804e067a01ec027007901ae01380d680d3009c03c4037804e00da033c027015d0196013881480c7009c2034061804e0f3202fc027039d017601381b080b3009c04d40578dae029c1674053804e13ea01cc857025600e2027c027105d013601381e08097009c29e4015802a00fe00280250cb5004600886d2804f00140258027007d012e0b381350042011600286d8807f0b643764029805a1ba2013c02502690086001808b0686056400840138d72000c3c7400f85ae003c0e780fb023a0e141ed81030b19004635680030e49003e16b800d800e004401081cf0782003c006808500ca0fa401f85e8801b003407880128043001c001800f01e2057a008c01f000e003c30b8669022e021400685ce801f1d74014808b0022003a009c5d30b5e04a42e840118116000c022808b0022000c11480ab0ced0046014808b0026003e0078619014a10e4335400f801e0044310400f82e6201440888130562102c1cc83ff017610e40ec800f074602e441f844f00ee0e7c051809f004209841388195032604e408385710ade0282009c08b00060482008c80f105a0ac42058391014a0fa423481bb0022004c419845900de02040ea802704c604b41c1885a807f02ec21c8067105d00d62df83070b9900be0b88239009500ae0dd8341011d00a600f8754801305cc40282b107fe01d400483a2803f007c012c003000d008e088830705fa1d3200fc29d00a6001c01484730056007c14d8855032206dc01180250cf60c1c043861b022e19b2012c025005d007e01a803f005e007c3f280ed0c8900fe3f480b70c99008e01187cd0f721094349402f8cda03443b440298056001c0178855036e04d4085803f009a0434014402f8056001c01a8135007e00bc01680290ce500fe0168761016e1862017c2d9021a00b433780b70bd100ae003813500560ad40e78385005e18dc3e0806d0eb900be01f81a7005d013602680b70bda013c2fa404d8d16013c34b402981a202ec21c882f014a021431a80290b6100be049802e807f00bc04285db021a16da017c1cf07960fa403b85f080570acc0ef4029808600a2012c0c90d21008e078815a803f0b5c06d401d82ee049200dc0e30fc5005607f86748017001435340078016001a007c1d91055002e0788168800b00bc04580050ce60aec017800b000a003c00a801b083e04c415b801c8037107c343865d060e006a00ec0c70d29006e07c85ea802b001433982bb005e002c002800f0036) (q (ReplayFast.packedGroup 2 0xe42f7400d805a0022005c025000900260068005800a003a001c007008200043308001000a003c00186ff003601a404380850e62171c15a800b00121c9a007c6df005a0004378400b82961ed4000c00b0002003600687028017001436f8001800e002c1ac8011000203c40558171043608a4128825d001e) (ReplayFast.packedGroup 1 0x1800500120004005800700be005c01840078012002c00380030002001400680150c9a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12489 : (runProg 6 (evenMask 217) (s12489,get4 s12489 0) p12489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h67 h74 h75 h77 h82 h85 h89 h114 h115 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u70 := (R u77 (R u69 (R u65 Z225 65) 69) 77)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have good : Claims4 f s12489 := ⟨⟨⟨⟨⟨⟨Z159,Z7852,Z159,Z159⟩,(R u112 Z2074 112),Z3651,(R Z6964 u70 70)⟩,⟨Z990,(R u112 Z2429 112),Z4816,(R (R (R Z7133 u55 55) u71 71) u119 119)⟩,⟨(R u75 Z1406 75),(R u49 Z2907 49),Z5333,(R (R Z7637 u85 85) u89 89)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z3322,(R (R Z6357 u82 82) u89 89),(R Z7730 u89 89)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z2167,Z3759,(R (R (R (R Z6988 u55 55) u70 70) u89 89) u119 119)⟩,⟨Z1099,(R u112 Z2478 112),Z5080,(R Z7171 u71 71)⟩,⟨(R u77 Z1502 77),(R (R Z2996 u114 114) u121 121),Z5396,(R (R (R Z7656 u55 55) u85 85) u119 119)⟩,⟨Z1848,Z3434,(R (R (R Z6616 u55 55) u101 101) u119 119),Z7761⟩⟩,⟨⟨(R Z590 u11 11),(R u48 Z2248 48),Z3826,(R (R Z7010 u70 70) u101 101)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),Z2646,Z5177,(R (R (R (R Z7542 u55 55) u82 82) u101 101) u119 119)⟩,⟨(R u32 Z1578 32),Z3104,Z5559,(R Z7677 u85 85)⟩,⟨Z1934,Z3496,(R Z6819 u85 85),(R (R Z7793 u55 55) u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2350 48),Z3876,(R (R Z7111 u71 71) u85 85)⟩,⟨(R u9 Z1264 9),(R Z2757 u50 50),Z5256,Z7588⟩,⟨(R u32 Z1642 32),Z3234,Z5862,(R (R Z7706 u89 89) u101 101)⟩,⟨(R (R (R Z2027 u71 71) u101 101) u119 119),Z3589,Z6868,Z7818⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u9 Z2093 9),Z3665,(R Z6970 u70 70)⟩,⟨Z1002,(R u112 Z2435 112),Z4866,(R (R (R Z7141 u55 55) u71 71) u119 119)⟩,⟨(R u32 Z1419 32),(R u49 Z2913 49),Z5356,(R (R Z7642 u85 85) u89 89)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3337,(R (R (R Z6477 u55 55) u85 85) u119 119),(R (R Z7737 u55 55) u119 119)⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),(R u74 Z2172 74),Z3763,(R (R Z6993 u70 70) u101 101)⟩,⟨Z1104,(R u112 Z2484 112),Z5087,(R (R (R Z7497 u55 55) u82 82) u119 119)⟩,⟨(R u32 Z1523 32),(R Z3020 u51 51),Z5402,(R (R Z7661 u85 85) u101 101)⟩,⟨Z1865,Z3456,(R (R Z6676 u55 55) u119 119),Z7767⟩⟩,⟨⟨(R u77 Z654 77),(R u112 Z2273 112),Z3831,(R (R (R Z7018 u55 55) u70 70) u119 119)⟩,⟨(R u32 Z1210 32),(R (R Z2652 u50 50) u51 51),Z5189,(R (R (R Z7553 u55 55) u82 82) u119 119)⟩,⟨(R u32 Z1582 32),(R (R Z3152 u117 117) u121 121),Z5571,(R (R (R Z7684 u55 55) u85 85) u119 119)⟩,⟨Z1967,Z3505,(R Z6823 u85 85),(R (R (R Z7799 u55 55) u101 101) u119 119)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R u48 Z2361 48),Z3881,(R (R Z7118 u71 71) u89 89)⟩,⟨(R Z1276 u17 17),(R (R Z2785 u114 114) u117 117),Z5286,Z7598⟩,⟨(R u96 Z1649 96),Z3250,Z6001,(R Z7712 u89 89)⟩,⟨(R u48 Z2035 48),Z3617,(R (R (R Z6890 u70 70) u71 71) u89 89),Z7822⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z2104 u33 33),Z3680,(R (R (R (R Z6978 u55 55) u70 70) u85 85) u119 119)⟩,⟨Z1035,(R u48 Z2469 48),Z4950,(R (R (R Z7154 u55 55) u71 71) u119 119)⟩,⟨(R u96 Z1440 96),Z2962,Z5374,(R Z7646 u85 85)⟩,⟨Z1818,Z3378,(R (R (R Z6517 u55 55) u89 89) u119 119),(R (R (R Z7744 u55 55) u101 101) u119 119)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z2214 u11 11),Z3769,(R (R Z7001 u70 70) u101 101)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z5131,(R (R (R (R Z7508 u55 55) u82 82) u85 85) u119 119)⟩,⟨(R u32 Z1535 32),(R u115 Z3033 115),Z5413,(R Z7667 u85 85)⟩,⟨(R (R Z1894 u5 5) u33 33),Z3463,(R Z6725 u70 70),(R Z7774 u101 101)⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z2295,Z3852,(R (R (R Z7027 u55 55) u70 70) u119 119)⟩,⟨(R u96 Z1238 96),(R u49 Z2687 49),Z5200,(R Z7568 u85 85)⟩,⟨(R u96 Z1602 96),Z3158,Z5691,(R Z7690 u89 89)⟩,⟨(R (R Z1975 u70 70) u101 101),Z3519,(R (R Z6831 u89 89) u101 101),(R (R (R Z7804 u55 55) u101 101) u119 119)⟩⟩,⟨⟨Z936,(R u48 Z2405 48),Z3885,(R (R Z7123 u71 71) u89 89)⟩,⟨(R Z1330 u10 10),Z2878,Z5299,(R (R Z7614 u55 55) u119 119)⟩,⟨(R u96 Z1655 96),(R u48 (R u32 Z3274 32) 48),(R (R Z6059 u70 70) u89 89),(R Z7716 u89 89)⟩,⟨(R u48 Z2044 48),Z3633,(R (R (R (R Z6897 u55 55) u70 70) u71 71) u119 119),(R (R Z7829 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨Z310,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3733,(R (R (R Z6984 u70 70) u89 89) u101 101)⟩,⟨(R (R Z1067 u5 5) u17 17),(R u112 Z2474 112),Z5067,(R Z7165 u71 71)⟩,⟨(R u96 Z1457 96),(R Z2971 u50 50),Z5390,(R Z7651 u85 85)⟩,⟨Z1822,Z3388,Z6546,Z7752⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 Z2231 75),Z3794,(R Z7006 u70 70)⟩,⟨Z1159,(R u115 (R u113 Z2615 113) 115),Z5151,(R Z7522 u82 82)⟩,⟨(R u32 Z1573 32),Z3080,Z5473,(R Z7671 u85 85)⟩,⟨Z1930,Z3489,(R Z6747 u71 71),Z7781⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R u77 Z2334 77),Z3868,(R (R (R (R Z7091 u55 55) u71 71) u82 82) u119 119)⟩,⟨Z1255,(R u49 Z2700 49),Z5206,(R (R (R Z7574 u55 55) u85 85) u119 119)⟩,⟨(R u96 Z1608 96),Z3182,Z5777,(R Z7695 u89 89)⟩,⟨Z1990,Z3536,(R Z6856 u101 101),(R Z7811 u101 101)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u48 Z2409 48),Z4774,(R (R Z7129 u71 71) u101 101)⟩,⟨Z1371,(R u49 Z2898 49),Z5312,Z7632⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R u112 (R u96 Z3306 96) 112),(R Z6130 u71 71),(R (R (R Z7723 u55 55) u89 89) u119 119)⟩,⟨(R u112 Z2067 112),Z3642,(R (R (R (R Z6955 u55 55) u70 70) u82 82) u119 119),(R (R Z7839 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z2083,Z3658,(R Z6966 u70 70)⟩,⟨Z991,(R u112 Z2430 112),Z4824,(R Z7134 u71 71)⟩,⟨(R Z1408 u89 89),(R u49 Z2908 49),Z5338,(R (R (R (R Z7639 u55 55) u85 85) u89 89) u119 119)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3326,(R (R Z6359 u82 82) u89 89),(R Z7731 u89 89)⟩⟩,⟨⟨Z353,(R u74 Z2169 74),Z3760,(R (R Z6990 u70 70) u89 89)⟩,⟨Z1100,(R u112 Z2479 112),Z5081,(R Z7172 u71 71)⟩,⟨(R u77 Z1508 77),(R (R Z2997 u114 114) u121 121),Z5397,(R Z7658 u85 85)⟩,⟨Z1857,Z3436,(R (R Z6637 u55 55) u119 119),(R (R Z7763 u55 55) u119 119)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),(R u48 Z2253 48),Z3827,(R (R (R (R Z7012 u55 55) u70 70) u101 101) u119 119)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),Z2647,Z5179,(R Z7546 u82 82)⟩,⟨(R u32 Z1579 32),Z3105,Z5563,(R (R (R Z7678 u55 55) u85 85) u119 119)⟩,⟨Z1943,Z3498,(R Z6820 u85 85),Z7794⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2352 48),Z3877,(R (R (R (R Z7114 u55 55) u71 71) u85 85) u119 119)⟩,⟨(R u9 Z1266 9),(R Z2759 u50 50),Z5269,Z7590⟩,⟨(R u96 Z1645 96),(R Z3235 u55 55),Z5871,(R (R (R (R Z7708 u55 55) u89 89) u101 101) u119 119)⟩,⟨(R (R (R Z2029 u71 71) u101 101) u119 119),Z3591,(R (R Z6880 u55 55) u119 119),(R (R Z7819 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u9 Z2096 9),Z3668,(R (R (R Z6971 u70 70) u85 85) u89 89)⟩,⟨Z1005,(R u112 Z2437 112),Z4881,(R (R Z7146 u71 71) u101 101)⟩,⟨(R u32 Z1420 32),Z2946,Z5359,(R Z7643 u85 85)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3339,(R (R (R Z6480 u55 55) u85 85) u119 119),Z7738⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),(R u74 Z2182 74),Z3764,(R Z6994 u70 70)⟩,⟨Z1105,(R u112 Z2485 112),Z5107,(R (R (R Z7501 u82 82) u85 85) u89 89)⟩,⟨(R u32 Z1530 32),(R Z3023 u51 51),Z5404,(R (R Z7662 u85 85) u101 101)⟩,⟨Z1866,Z3458,(R (R Z6713 u70 70) u71 71),(R Z7769 u101 101)⟩⟩,⟨⟨(R u77 (R u69 Z659 69) 77),(R u112 Z2280 112),Z3832,(R Z7020 u70 70)⟩,⟨(R u32 Z1219 32),(R u115 Z2662 115),Z5192,(R (R (R Z7561 u55 55) u82 82) u119 119)⟩,⟨(R u96 Z1599 96),(R (R Z3153 u117 117) u121 121),Z5575,(R Z7685 u85 85)⟩,⟨(R (R Z1972 u70 70) u101 101),Z3506,(R (R (R Z6825 u55 55) u85 85) u119 119),(R Z7800 u101 101)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u48 Z2364 48),Z3882,(R (R (R Z7120 u71 71) u89 89) u101 101)⟩,⟨Z1307,(R Z2864 u55 55),Z5290,(R (R Z7601 u55 55) u119 119)⟩,⟨(R u96 Z1651 96),Z3253,Z6003,(R Z7713 u89 89)⟩,⟨(R u48 Z2038 48),Z3619,(R (R Z6891 u70 70) u71 71),(R (R Z7823 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z2131 u73 73) u97 97),Z3704,(R (R Z6980 u70 70) u85 85)⟩,⟨(R Z1037 u82 82),(R u48 Z2471 48),Z5061,(R Z7157 u71 71)⟩,⟨(R u96 Z1444 96),Z2965,Z5376,(R (R (R Z7648 u55 55) u85 85) u119 119)⟩,⟨Z1819,Z3380,(R (R (R Z6518 u55 55) u89 89) u119 119),Z7748⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u75 Z2228 75),Z3773,(R Z7002 u70 70)⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R u115 (R u113 Z2603 113) 115),Z5132,(R (R Z7512 u82 82) u89 89)⟩,⟨(R u96 Z1546 96),(R u115 Z3034 115),Z5414,(R Z7668 u85 85)⟩,⟨(R (R Z1896 u5 5) u33 33),Z3465,(R Z6728 u70 70),(R Z7775 u101 101)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z2312,Z3854,(R Z7030 u70 70)⟩,⟨(R u96 Z1241 96),(R u49 Z2688 49),Z5201,(R Z7569 u85 85)⟩,⟨(R u96 Z1604 96),Z3168,Z5703,(R Z7691 u89 89)⟩,⟨Z1977,Z3521,(R Z6832 u89 89),(R Z7805 u101 101)⟩⟩,⟨⟨Z941,(R u48 Z2406 48),Z3886,(R (R (R (R Z7124 u55 55) u71 71) u89 89) u119 119)⟩,⟨(R (R Z1355 u82 82) u89 89),Z2879,Z5301,(R (R Z7627 u55 55) u119 119)⟩,⟨(R u96 Z1656 96),(R u48 (R u32 Z3280 32) 48),(R (R Z6069 u70 70) u101 101),(R Z7717 u89 89)⟩,⟨(R u48 Z2047 48),Z3635,(R (R Z6899 u70 70) u71 71),Z7830⟩⟩⟩,⟨⟨⟨Z320,Z2136,Z3741,(R (R Z6985 u70 70) u89 89)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u112 Z2475 112),Z5071,(R (R (R Z7167 u55 55) u71 71) u119 119)⟩,⟨Z1466,Z2984,Z5391,(R (R Z7652 u85 85) u101 101)⟩,⟨Z1828,Z3390,Z6578,Z7753⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z2236,Z3799,(R Z7007 u70 70)⟩,⟨Z1160,(R u115 (R u113 Z2616 113) 115),Z5166,(R Z7524 u82 82)⟩,⟨(R u32 Z1574 32),Z3081,Z5530,(R Z7672 u85 85)⟩,⟨Z1931,Z3491,(R Z6806 u85 85),(R (R Z7783 u55 55) u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R u77 Z2337 77),Z3873,(R (R (R Z7103 u55 55) u71 71) u119 119)⟩,⟨(R u9 Z1257 9),Z2734,Z5225,(R Z7577 u85 85)⟩,⟨(R u32 Z1630 32),Z3184,Z5833,(R Z7696 u89 89)⟩,⟨(R Z2002 u55 55),Z3561,(R (R (R Z6859 u55 55) u101 101) u119 119),(R (R (R Z7812 u55 55) u101 101) u119 119)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u48 Z2410 48),Z4789,(R Z7130 u71 71)⟩,⟨Z1375,(R u49 Z2901 49),Z5328,(R (R Z7633 u85 85) u89 89)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R u112 (R u96 Z3309 96) 112),(R Z6146 u71 71),(R (R (R Z7727 u55 55) u89 89) u119 119)⟩,⟨(R u112 Z2070 112),Z3644,(R (R Z6959 u70 70) u85 85),(R (R Z7845 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z2084,Z3661,(R (R (R Z6967 u55 55) u70 70) u119 119)⟩,⟨Z992,(R u112 Z2431 112),Z4847,(R Z7135 u71 71)⟩,⟨(R u32 Z1414 32),(R u49 Z2910 49),Z5339,(R (R Z7640 u85 85) u89 89)⟩,⟨Z1765,Z3328,(R (R Z6436 u55 55) u119 119),(R Z7732 u89 89)⟩⟩,⟨⟨Z354,Z2170,Z3761,(R (R Z6991 u70 70) u89 89)⟩,⟨Z1101,(R u112 Z2481 112),Z5082,(R Z7492 u82 82)⟩,⟨(R u32 Z1520 32),Z2999,Z5399,(R Z7659 u85 85)⟩,⟨Z1858,Z3451,(R (R Z6638 u55 55) u119 119),(R (R Z7764 u55 55) u119 119)⟩⟩,⟨⟨(R u77 (R u69 Z646 69) 77),(R u48 Z2260 48),Z3829,(R Z7016 u70 70)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R Z2650 u50 50) u51 51),Z5181,(R Z7547 u82 82)⟩,⟨(R u32 Z1580 32),Z3107,Z5564,(R Z7681 u85 85)⟩,⟨Z1948,Z3500,(R (R Z6821 u85 85) u101 101),(R Z7797 u101 101)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2359 48),Z3878,(R (R Z7116 u71 71) u85 85)⟩,⟨(R u9 Z1270 9),(R (R Z2781 u114 114) u117 117),Z5271,Z7592⟩,⟨(R u96 Z1646 96),(R Z3236 u55 55),Z5990,(R (R Z7710 u89 89) u101 101)⟩,⟨Z2030,Z3613,Z6882,Z7820⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u9 Z2099 9),Z3670,(R (R Z6973 u70 70) u85 85)⟩,⟨Z1014,(R u48 Z2456 48),Z4892,(R (R (R (R Z7148 u55 55) u71 71) u101 101) u119 119)⟩,⟨(R u32 Z1424 32),Z2950,Z5361,(R (R Z7644 u85 85) u101 101)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3352,(R Z6509 u89 89),Z7739⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z2189,Z3765,(R (R (R Z6997 u55 55) u70 70) u119 119)⟩,⟨Z1114,(R u112 Z2487 112),Z5109,(R (R Z7503 u82 82) u85 85)⟩,⟨(R u32 Z1531 32),(R Z3025 u51 51),Z5406,(R (R (R (R Z7663 u55 55) u85 85) u101 101) u119 119)⟩,⟨Z1869,Z3460,(R (R Z6719 u70 70) u85 85),(R (R (R Z7772 u55 55) u101 101) u119 119)⟩⟩,⟨⟨(R u77 Z660 77),(R u112 Z2285 112),Z3842,(R Z7021 u70 70)⟩,⟨(R u32 Z1221 32),(R u115 Z2663 115),Z5194,(R (R (R Z7562 u55 55) u82 82) u119 119)⟩,⟨(R u96 Z1600 96),(R Z3155 u117 117),Z5582,(R Z7686 u85 85)⟩,⟨(R (R Z1973 u70 70) u101 101),Z3515,(R Z6828 u85 85),(R Z7802 u101 101)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 Z2376 112),Z3883,(R (R Z7121 u71 71) u89 89)⟩,⟨Z1312,(R Z2865 u55 55),Z5292,(R (R (R Z7608 u55 55) u101 101) u119 119)⟩,⟨(R u96 Z1652 96),Z3260,Z6006,(R (R (R Z7714 u55 55) u89 89) u119 119)⟩,⟨(R u48 Z2039 48),Z3620,(R (R (R Z6893 u70 70) u71 71) u101 101),(R (R Z7827 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨Z308,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3715,(R (R Z6981 u70 70) u85 85)⟩,⟨Z1044,(R u112 Z2472 112),Z5065,(R (R (R Z7159 u55 55) u71 71) u119 119)⟩,⟨(R u96 Z1450 96),(R Z2968 u50 50),Z5378,(R Z7649 u85 85)⟩,⟨Z1820,Z3384,Z6534,Z7749⟩⟩,⟨⟨(R u75 Z545 75),Z2229,Z3774,(R Z7003 u70 70)⟩,⟨Z1148,(R u115 (R u113 Z2604 113) 115),Z5134,(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119)⟩,⟨(R u96 Z1556 96),Z3052,Z5417,(R (R (R Z7669 u55 55) u85 85) u119 119)⟩,⟨(R (R Z1897 u5 5) u33 33),Z3467,(R Z6738 u71 71),(R (R Z7778 u55 55) u119 119)⟩⟩,⟨⟨(R Z749 u11 11),(R Z2318 u13 13),Z3861,(R (R (R Z7031 u55 55) u70 70) u119 119)⟩,⟨(R u96 Z1242 96),(R u49 Z2698 49),Z5202,(R Z7571 u85 85)⟩,⟨(R u96 Z1605 96),Z3179,Z5707,(R (R (R Z7693 u55 55) u89 89) u119 119)⟩,⟨Z1978,Z3524,(R Z6833 u89 89),(R Z7806 u101 101)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R u48 Z2407 48),Z4760,(R (R Z7125 u71 71) u89 89)⟩,⟨Z1360,(R Z2891 u119 119),Z5302,(R (R Z7629 u55 55) u119 119)⟩,⟨(R u96 Z1658 96),(R u48 (R u32 Z3284 32) 48),(R (R Z6071 u70 70) u101 101),(R Z7718 u89 89)⟩,⟨(R u48 Z2050 48),Z3639,(R (R Z6900 u70 70) u71 71),Z7831⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z2144,Z3756,(R (R Z6986 u70 70) u89 89)⟩,⟨Z1095,(R u112 Z2476 112),Z5072,(R (R (R Z7168 u55 55) u71 71) u119 119)⟩,⟨Z1484,(R (R Z2993 u114 114) u121 121),Z5393,(R Z7653 u85 85)⟩,⟨Z1834,Z3395,(R (R Z6586 u55 55) u119 119),Z7757⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R u48 Z2243 48),Z3813,(R Z7008 u70 70)⟩,⟨Z1162,(R u115 (R u113 Z2617 113) 115),Z5170,(R (R (R Z7527 u55 55) u82 82) u119 119)⟩,⟨(R u32 Z1575 32),Z3092,Z5543,(R (R (R Z7674 u55 55) u85 85) u119 119)⟩,⟨Z1932,Z3493,Z6811,(R (R Z7791 u55 55) u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R u77 Z2340 77),Z3874,(R (R Z7108 u71 71) u85 85)⟩,⟨(R u9 Z1260 9),Z2750,Z5248,(R Z7581 u89 89)⟩,⟨(R u32 Z1635 32),Z3189,Z5841,(R (R (R Z7701 u55 55) u89 89) u119 119)⟩,⟨(R (R Z2025 u71 71) u101 101),Z3568,Z6863,(R (R (R Z7813 u55 55) u101 101) u119 119)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R u48 Z2411 48),Z4791,(R Z7131 u71 71)⟩,⟨Z1378,(R u49 Z2902 49),Z5330,(R (R (R Z7635 u85 85) u89 89) u101 101)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R u112 (R u96 Z3310 96) 112),(R (R (R Z6156 u55 55) u71 71) u119 119),(R (R (R Z7728 u55 55) u89 89) u119 119)⟩,⟨(R u112 Z2071 112),Z3645,(R Z6961 u70 70),(R (R Z7849 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u9 Z2090 9),Z3663,(R Z6968 u70 70)⟩,⟨Z993,(R u112 Z2433 112),Z4860,(R Z7136 u71 71)⟩,⟨(R u32 Z1418 32),(R u49 Z2911 49),Z5353,(R (R Z7641 u85 85) u89 89)⟩,⟨Z1770,Z3335,(R Z6455 u85 85),Z7735⟩⟩,⟨⟨Z378,(R u74 Z2171 74),Z3762,(R Z6992 u70 70)⟩,⟨Z1102,(R u112 Z2483 112),Z5086,(R Z7494 u82 82)⟩,⟨(R u32 Z1521 32),Z3018,Z5401,(R (R Z7660 u85 85) u101 101)⟩,⟨Z1860,Z3455,(R (R Z6639 u55 55) u119 119),(R (R Z7765 u55 55) u119 119)⟩⟩,⟨⟨(R u77 (R u69 Z653 69) 77),(R u112 Z2269 112),Z3830,(R Z7017 u70 70)⟩,⟨Z1201,(R (R Z2651 u50 50) u51 51),Z5182,(R (R (R Z7548 u55 55) u82 82) u119 119)⟩,⟨(R u32 Z1581 32),Z3147,Z5570,(R (R (R Z7682 u55 55) u85 85) u119 119)⟩,⟨Z1962,Z3501,(R Z6822 u85 85),(R Z7798 u101 101)⟩⟩,⟨⟨Z894,(R u48 Z2360 48),Z3880,(R (R Z7117 u71 71) u85 85)⟩,⟨(R u9 Z1273 9),(R (R Z2782 u114 114) u117 117),Z5275,(R (R Z7593 u55 55) u119 119)⟩,⟨(R u96 Z1647 96),Z3249,Z5994,(R (R Z7711 u89 89) u101 101)⟩,⟨(R u48 Z2032 48),Z3614,(R (R (R Z6889 u70 70) u71 71) u85 85),Z7821⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R u9 Z2102 9),Z3675,(R (R (R Z6974 u70 70) u85 85) u101 101)⟩,⟨Z1025,(R u48 Z2460 48),Z4948,(R (R Z7151 u71 71) u101 101)⟩,⟨(R u32 Z1432 32),Z2956,Z5362,(R Z7645 u85 85)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3375,(R Z6511 u89 89),Z7740⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z2203,Z3767,(R Z6998 u70 70)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R u49 Z2499 49),Z5113,(R (R Z7505 u82 82) u85 85)⟩,⟨(R u32 Z1532 32),(R u115 Z3030 115),Z5407,(R (R Z7666 u85 85) u101 101)⟩,⟨Z1874,Z3462,(R (R Z6720 u70 70) u89 89),(R Z7773 u101 101)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R u112 Z2287 112),Z3847,(R (R (R Z7023 u55 55) u70 70) u119 119)⟩,⟨(R u96 Z1229 96),(R u49 Z2686 49),Z5198,(R (R (R Z7563 u55 55) u82 82) u119 119)⟩,⟨(R u96 Z1601 96),(R (R Z3156 u117 117) u121 121),Z5685,(R (R Z7689 u89 89) u101 101)⟩,⟨(R (R Z1974 u70 70) u101 101),Z3517,(R Z6829 u89 89),(R Z7803 u101 101)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u48 Z2402 48),Z3884,(R (R Z7122 u71 71) u89 89)⟩,⟨Z1316,Z2866,Z5296,Z7612⟩,⟨(R u96 Z1653 96),(R Z3262 u119 119),(R (R Z6057 u70 70) u89 89),(R Z7715 u89 89)⟩,⟨(R u48 Z2041 48),Z3632,(R (R Z6894 u70 70) u71 71),(R (R Z7828 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨Z309,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3719,(R (R Z6982 u70 70) u89 89)⟩,⟨(R (R Z1065 u5 5) u17 17),(R u112 Z2473 112),Z5066,(R Z7162 u71 71)⟩,⟨(R u96 Z1452 96),(R Z2970 u50 50),Z5380,(R Z7650 u85 85)⟩,⟨Z1821,Z3385,Z6543,(R (R Z7750 u55 55) u119 119)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 Z2230 75),Z3793,(R (R (R Z7005 u55 55) u70 70) u119 119)⟩,⟨Z1149,(R u115 (R u113 Z2605 113) 115),Z5136,(R (R Z7520 u82 82) u89 89)⟩,⟨(R u96 Z1557 96),Z3054,Z5422,(R Z7670 u85 85)⟩,⟨Z1924,Z3488,(R (R (R Z6744 u55 55) u71 71) u119 119),Z7780⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R u77 Z2331 77),Z3866,(R (R Z7088 u71 71) u82 82)⟩,⟨(R u96 Z1244 96),(R u49 Z2699 49),Z5204,(R Z7573 u85 85)⟩,⟨(R u96 Z1607 96),Z3181,Z5766,(R Z7694 u89 89)⟩,⟨Z1988,Z3525,(R (R (R Z6835 u55 55) u89 89) u119 119),(R (R (R Z7808 u55 55) u101 101) u119 119)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 Z2408 48),Z4768,(R (R Z7127 u71 71) u89 89)⟩,⟨Z1369,(R u49 Z2895 49),Z5308,Z7630⟩,⟨Z1712,(R u112 (R u96 Z3300 96) 112),(R (R (R Z6088 u55 55) u70 70) u119 119),(R (R (R Z7719 u55 55) u89 89) u119 119)⟩,⟨(R u112 Z2058 112),Z3641,(R (R (R Z6948 u70 70) u82 82) u89 89),Z7832⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z2159 u10 10),Z3758,(R (R Z6987 u70 70) u89 89)⟩,⟨Z1096,(R u112 Z2477 112),Z5076,(R Z7170 u71 71)⟩,⟨(R Z1489 u13 13),(R (R Z2994 u114 114) u121 121),Z5395,(R Z7654 u85 85)⟩,⟨Z1843,Z3397,(R (R Z6588 u55 55) u119 119),(R (R Z7759 u55 55) u119 119)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R u48 Z2247 48),Z3823,(R (R Z7009 u70 70) u101 101)⟩,⟨(R Z1173 u55 55),Z2628,Z5172,(R (R (R Z7535 u55 55) u82 82) u119 119)⟩,⟨(R u32 Z1577 32),Z3103,Z5549,(R Z7676 u85 85)⟩,⟨Z1933,Z3495,(R (R Z6818 u85 85) u89 89),(R (R Z7792 u55 55) u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2349 48),Z3875,(R (R (R Z7110 u71 71) u85 85) u101 101)⟩,⟨Z1261,(R Z2756 u50 50),Z5250,(R (R (R Z7584 u55 55) u89 89) u119 119)⟩,⟨(R u32 Z1639 32),Z3211,Z5858,(R (R Z7705 u89 89) u101 101)⟩,⟨(R (R (R Z2026 u71 71) u101 101) u119 119),Z3575,(R (R Z6865 u55 55) u119 119),(R (R (R Z7814 u55 55) u101 101) u119 119)⟩⟩,⟨⟨Z989,(R u112 Z2428 112),Z4795,(R Z7132 u71 71)⟩,⟨(R Z1385 u11 11),(R u49 Z2904 49),Z5332,(R (R Z7636 u85 85) u89 89)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3320,(R Z6162 u71 71),(R (R (R Z7729 u55 55) u89 89) u119 119)⟩,⟨(R u112 Z2073 112),Z3649,(R Z6962 u70 70),(R (R Z7851 u55 55) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12489 ok12489)
