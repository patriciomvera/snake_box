import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s33188 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3424585) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 9298140884738121613342) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 141304022384662) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1925227) (lf 909817289648668694) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 9298086850338686091310) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 1157540566109143108) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407239156768820) (lf 115459056353306) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1270046982769180699) (lf 9371909838938003128336) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341883) (lf 8855365009061525962828) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 9224119711366920847372) (lf 14564368585) (lf 14564368585)) (node (lf 139105067163867) (lf 8781559997477323096102) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 8191210140627843104910) (lf 7822257242551085383708) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 963883583378350274) (lf 882794047046451212) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587355) (lf 9076680867865308987406) (lf 17114587355) (lf 17114587355)) (lf 3293453))) (node (node (node (lf 13423149200) (lf 3391829) (lf 13423149200) (lf 13423149200)) (node (lf 8781505959783715618958) (lf 9150512894450206359592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 1157540563961659428) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389533741) (lf 15972810774) (lf 8389533741) (lf 8389533741))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 8855419039062914973748) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771093) (lf 1044946175029739594) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041811574325428) (lf 9224470999834437779482) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 120409073901723) (lf 7822131139562495524888) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 8855401038958056620110) (lf 17114325151) (lf 17114325151)) (node (lf 67626072629275) (lf 9076689873965052117004) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389566525) (lf 127556637229126) (lf 8389566525) (lf 8389566525))) (node (node (lf 99517413531813) (lf 9371900838335818137628) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 1157516373229092878) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827037) (lf 1071938082556788756) (lf 1827037) (lf 1827037)) (lf 3408153))) (node (node (node (lf 1207006484530167821) (lf 3260771) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686381) (lf 8855337969871575646252) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 1157559255793827878) (lf 7583965261) (lf 7583965261)) (node (lf 13503584176538449985582) (lf 945866977925742614) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 99516339626131) (lf 1144021519950659638) (lf 99516339626131) (lf 99516339626131)) (node (lf 67624059232283) (lf 8043681238323460374586) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426781003799) (lf 1157559260625666158) (lf 65426781003799) (lf 65426781003799)) (node (lf 139654621749430) (lf 9002893903664964468772) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 85837127663781805736280084) (lf 6420178592157042720796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 9298140915524447191126) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029609626) (lf 909805195020648462) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138711704186097745982) (lf 130857453863016) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 57727112241189) (lf 9371720695450234617886) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246157188972619) (lf 1157562552718147598) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1925349) (lf 108861583835156) (lf 1925349) (lf 1925349)) (lf 3178789))) (node (node (node (lf 1171471) (lf 3539313) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 9150566939844758159404) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 50033618231379) (lf 15570108449) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 90170288537626) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 9371630615761105649680) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 9371927876426256826426) (lf 4094009373) (lf 4094009373)) (node (lf 1108007568621101254) (lf 81373255860236) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905775554777) (lf 127554489745446) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 34636696870935) (lf 6862963500321660567580) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747322053) (lf 88520216551438) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 91268994875406) (lf 16980353237) (lf 16980353237)) (node (lf 2105599) (lf 9076707920249398837318) (lf 2105599) (lf 2105599))) (node (node (lf 12416524453) (lf 9150422816960100646942) (lf 12416524453) (lf 12416524453)) (node (lf 6241755211) (lf 270358) (lf 6241755211) (lf 6241755211)) (node (lf 1621361844068098120) (lf 738675003700232214) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3350935)))) (node (node (node (node (lf 188431) (lf 3162443) (lf 188431) (lf 188431)) (node (lf 11142328850567594819598) (lf 9372026940224896368670) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 43435743043599) (lf 17248239642) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255299691) (lf 11140382742) (lf 8255299691) (lf 8255299691))) (node (node (lf 10035389090458612408334) (lf 3277179) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639143) (lf 9298239972726016966702) (lf 12416639143) (lf 12416639143)) (node (lf 102762974726248130400632852) (lf 1157560357318737988) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028053) (lf 135250265948186) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87421711769747) (lf 9298275985030361579536) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228243487) (lf 8855401037858544992332) (lf 4228243487) (lf 4228243487)) (node (lf 14564270233) (lf 115458116829196) (lf 14564270233) (lf 14564270233)) (node (lf 138004481663163) (lf 9076743931454231822374) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270365) (lf 9150422815860589019164) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 945844441829752844) (lf 1646665) (lf 1646665)) (node (lf 14967038111) (lf 9076689875064563744782) (lf 14967038111) (lf 14967038111)) (lf 3440913))) (node (node (node (lf 10403029131) (lf 3539287) (lf 10403029131) (lf 10403029131)) (node (lf 3288703017) (lf 9372026945722454507560) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 1157560355171254308) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639378441600843820) (lf 891820483057057814) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 1220629) (lf 954870333587488792) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 9372080995515052818484) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 1157560357721391178) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827109511223) (lf 7453232293481722200100) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8043618172539944263826) (lf 9371657641756916432920) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 466993) (lf 9150666037728258162766) (lf 466993) (lf 466993)) (node (lf 138003542139083) (lf 9076842996352382992396) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975676) (lf 137452242026566) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 98967590600869) (lf 9150566931048665137180) (lf 98967590600869) (lf 98967590600869)) (node (lf 128107132035269) (lf 882794047180668942) (lf 128107132035269) (lf 128107132035269)) (node (lf 1826977) (lf 84672327663636) (lf 1826977) (lf 1826977)) (lf 3522841))) (node (node (node (lf 95118293049483) (lf 3211625) (lf 95118293049483) (lf 95118293049483)) (node (lf 12550856885) (lf 8855355984270085161004) (lf 12550856885) (lf 12550856885)) (node (lf 7583965201) (lf 17248583748) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735759) (lf 1107996566926999574) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525703317) (lf 1144026468625399884) (lf 117108525703317) (lf 117108525703317)) (node (lf 16845873339) (lf 9371864826031473524794) (lf 16845873339) (lf 16845873339)) (node (lf 103367511432038939215052822) (lf 1157560360539963508) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 9002902910864219226148) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230805) (lf 7379409283991684235292) (lf 121506572230805) (lf 121506572230805)) (node (lf 2105505) (lf 9372026971011221946454) (lf 2105505) (lf 2105505)) (node (lf 6241869901) (lf 1107963581577740302) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889919) (lf 134156391448686) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10920940896786848227364) (lf 6862999530218191224862) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 129207314784459) (lf 1157532866306408468) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443580645) (lf 130851816718356) (lf 16443580645) (lf 16443580645)) (lf 3309861))) (node (node (node (lf 43433863667727) (lf 3342709) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058213) (lf 9298239971626505338924) (lf 12685058213) (lf 12685058213)) (node (lf 185823505596499) (lf 15973228654) (lf 185823505596499) (lf 185823505596499)) (node (lf 132506789224625) (lf 9002749782979330211866) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84628054252200188107210772) (lf 9371648630159615164432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107373) (lf 8855355999663247949896) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 891789696731103244) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 137450094542886) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 52231030431771) (lf 9297933718055750565916) (lf 52231030431771) (lf 52231030431771)) (node (lf 8412670172896167502018) (lf 141300800765985) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353181) (lf 111060204470286) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 9224317901636362715206) (lf 3187075) (lf 3187075))) (node (node (lf 1417261) (lf 8043699237328807100446) (lf 1417261) (lf 1417261)) (node (lf 6241755205) (lf 108862456250390) (lf 6241755205) (lf 6241755205)) (node (lf 136904835899593) (lf 891797393312530454) (lf 136904835899593) (lf 136904835899593)) (lf 3473729)))) (node (node (node (node (lf 581655) (lf 3342667) (lf 581655) (lf 581655)) (node (lf 105015105872015) (lf 9371765736944066543656) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 1157552657918656538) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 945847186716147734) (lf 16040943819) (lf 16040943819))) (node (node (lf 11879456911) (lf 3441021) (lf 11879456911) (lf 11879456911)) (node (lf 16577454263) (lf 9372080992216517935150) (lf 16577454263) (lf 16577454263)) (node (lf 121510330785989) (lf 1157552660871446598) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664461525) (lf 7748524308352129875994) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120407060603027) (lf 6862891440528599253016) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 9150666036628746534988) (lf 12819325103) (lf 12819325103)) (node (lf 67626206978075) (lf 135249326424076) (lf 67626206978075) (lf 67626206978075)) (node (lf 1135045110511911098) (lf 115461874925636) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1319069) (lf 9371846795140289593372) (lf 1319069) (lf 1319069)) (node (lf 57729796874311) (lf 1157559254048997388) (lf 57729796874311) (lf 57729796874311)) (node (lf 778329) (lf 9224443971639603740686) (lf 778329) (lf 778329)) (lf 3178773))) (node (node (node (lf 13624369291) (lf 3440993) (lf 13624369291) (lf 13624369291)) (node (lf 7583703081) (lf 9297942734051098345516) (lf 7583703081) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 11141390374) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826572574827) (lf 1071964470836232214) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801187861) (lf 981891931620196380) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 9371900852629469298742) (lf 16711622839) (lf 16711622839)) (node (lf 9003002017000365523092) (lf 1157559258746617938) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1684415537923153974) (lf 115459727441956) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1286173) (lf 9371765728147973521432) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 9372062995410194464846) (lf 1564849) (lf 1564849)) (node (lf 138003676356811) (lf 7305577264003856629774) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 134153975529546) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 9372026939125384740892) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 1157552657113350158) (lf 15638077641) (lf 15638077641)) (node (lf 1810593) (lf 7231862348601457147924) (lf 1810593) (lf 1810593)) (lf 3375389))) (node (node (node (lf 112710479126669) (lf 3309933) (lf 112710479126669) (lf 112710479126669)) (node (lf 12483739828) (lf 8855364991469339918380) (lf 12483739828) (lf 12483739828)) (node (lf 14027448465) (lf 17248600134) (lf 14027448465) (lf 14027448465)) (node (lf 140203773485231) (lf 1071984262045827094) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954848893111279762) (lf 981902379597906006) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1126004373065261210) (lf 8855392020763685584954) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122609976631495) (lf 639588114377064460) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528306077785) (lf 9002920925262728740900) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121508719730837) (lf 7895918118056491204636) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 9298239996915272777818) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 7453178238191565750286) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 137455329034356) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104447402149) (lf 9371765731446508404766) (lf 128104447402149) (lf 128104447402149)) (node (lf 8043708269824413548682) (lf 1157552657516003348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443547813) (lf 7305793440084505690132) (lf 16443547813) (lf 16443547813)) (lf 3457321))) (node (node (node (lf 113811198713999) (lf 3277175) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443154597) (lf 9372080991117006307372) (lf 16443154597) (lf 16443154597)) (node (lf 120410953375891) (lf 16509747233) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445818464106941382832) (lf 7231871359099246788634) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14563877013) (lf 8043492064049366286352) (lf 14563877013) (lf 14563877013)) (node (lf 12685058205) (lf 8855365006862502707272) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 1098955282677153804) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979451) (lf 9002893904764476096550) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 86441664369572614550798358) (lf 8043564128240474112028) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1026937276964839618) (lf 137449759055994) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6376087583) (lf 134149948997646) (lf 6376087583) (lf 6376087583)) (node (lf 3416479) (lf 9224480031222948347974) (lf 3416479) (lf 3416479))) (node (node (lf 97318390243469) (lf 8043708244528061857822) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 127554154201110) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803241) (lf 1071941381091704854) (lf 136905372803241) (lf 136905372803241)) (lf 3178821)))) (node (node (node (node (lf 13490266257) (lf 3227987) (lf 13490266257) (lf 13490266257)) (node (lf 855780697969049742) (lf 8855355982071061905448) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439695047) (lf 1157562553523453978) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389484621) (lf 13288128534) (lf 8389484621) (lf 8389484621))) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 8855355988668131672116) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 1126008769299300422) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982748884) (lf 9224263834251578359834) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 102815008776339) (lf 9371648634557661675544) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819292319) (lf 9372062994310682837068) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195803) (lf 7748524300655548481548) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084797) (lf 135253084520516) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 29140078370853) (lf 9371864809538799108124) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 88520215674894) (lf 114912455614661) (lf 114912455614661)) (node (lf 729169) (lf 891794094777614356) (lf 729169) (lf 729169)) (lf 3293461))) (node (node (node (lf 42333143965709) (lf 3539297) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 7527109346167288709164) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 1157540564095877158) (lf 5436465225) (lf 5436465225)) (node (lf 69826438094895) (lf 909835981346619414) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1243039680132513813) (lf 954870334661230632) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416524441) (lf 9298239977124063477814) (lf 12416524441) (lf 12416524441)) (node (lf 48934106587159) (lf 1157559260223012968) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204444672183) (lf 135250937036836) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025421) (lf 9372026936926361485336) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548465) (lf 9298239993616737894484) (lf 1548465) (lf 1548465)) (node (lf 138003407790235) (lf 747675606019391502) (lf 138003407790235) (lf 138003407790235)) (node (lf 69826975227967) (lf 130855977467986) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11678318759) (lf 6862963501421172195358) (lf 11678318759) (lf 11678318759)) (node (lf 50033081294923) (lf 1157559254183215118) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105553) (lf 7453232284685629177876) (lf 2105553) (lf 2105553)) (lf 3490077))) (node (node (node (lf 918820095555379338) (lf 3309935) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1482805) (lf 9298113870836938735660) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 17248632906) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788374702) (lf 1099009158747635734) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 2080579607) (lf 5756068777307456864272) (lf 2080579607) (lf 2080579607)) (node (lf 4094124061) (lf 9371909862027747311674) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571270) (lf 8559928838321111941132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950812216) (lf 107763280150566) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615939732) (lf 9297870667660967264284) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459212463857270853) (lf 9298276037806919712880) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853197) (lf 7453223274187839537166) (lf 14832853197) (lf 14832853197)) (node (lf 1056895) (lf 9002902928456405270596) (lf 1056895) (lf 1056895))) (node (node (lf 128105521160359) (lf 7822257243650597011486) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 141297579147286) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 8560181044298291658772) (lf 66528037642313) (lf 66528037642313)) (lf 3457327))) (node (node (node (lf 927828394321764490) (lf 3424633) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702591025301) (lf 8855355985369596788782) (lf 134702591025301) (lf 134702591025301)) (node (lf 981902380672499858) (lf 17249026170) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867061) (lf 9224119719063502241818) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 32437673631771) (lf 8043618164838932889616) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 9150666034429723279432) (lf 16980091037) (lf 16980091037)) (node (lf 14564384981) (lf 90169349013516) (lf 14564384981) (lf 14564384981)) (node (lf 13946306041455445884986) (lf 9002902911963730853926) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 122606218076303) (lf 8043600157037493141532) (lf 122606218076303) (lf 122606218076303)) (node (lf 5839069255) (lf 1157516373094875148) (lf 5839069255) (lf 5839069255)) (node (lf 6375989279) (lf 7748515294555805351950) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 9003083092232709718120) (lf 3547567) (lf 3547567))) (node (node (lf 96768634421388) (lf 8043735266125826129950) (lf 96768634421388) (lf 96768634421388)) (node (lf 990906280989769924) (lf 134151224066070) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1117024664621449384) (lf 747687700647411734) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3293509))))) (node (node (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 9371927861033094037534) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 1157516374034399258) (lf 1695823) (lf 1695823)) (node (lf 909419) (lf 945846087204503574) (lf 909419) (lf 909419))) (node (node (lf 10035244966473436872716) (lf 3187075) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 65424633159703) (lf 7896161322331974303790) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995510293) (lf 1157552660737228868) (lf 51132995510293) (lf 51132995510293)) (node (lf 1675405039931916340) (lf 127553684439066) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1270064574955225115) (lf 9150666003643397701648) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228309039) (lf 9298086866831360507980) (lf 4228309039) (lf 4228309039)) (node (lf 16711885013) (lf 107761535320076) (lf 16711885013) (lf 16711885013)) (node (lf 139105067163835) (lf 9002920926362240368678) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 999903581619609742) (lf 7896044218846057807900) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 113263121064130) (lf 1157532865769537548) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967070879) (lf 7453376396575170412558) (lf 14967070879) (lf 14967070879)) (lf 3326221))) (node (node (node (lf 13423149208) (lf 3424597) (lf 13423149208) (lf 13423149208)) (node (lf 1071961176664227982) (lf 9298086847040151207976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532717199) (lf 1157552658589745188) (lf 131405532717199) (lf 131405532717199)) (node (lf 7583932461) (lf 16375513110) (lf 7583932461) (lf 7583932461))) (node (node (lf 1269907) (lf 3506559) (lf 1269907) (lf 1269907)) (node (lf 8120639541) (lf 9150666023434607001652) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206597) (lf 1157552661139882058) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040562678857908) (lf 9224480007033692536858) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120409073868947) (lf 8043492068447412797464) (lf 120409073868947) (lf 120409073868947)) (node (lf 516153) (lf 9298122896727891165262) (lf 516153) (lf 516153)) (node (lf 121510733439179) (lf 9224263826554996965388) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 130855172161606) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125905692598437) (lf 8043744272225569259548) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399367) (lf 9529729038) (lf 14027399367) (lf 14027399367)) (node (lf 1827033) (lf 1098959680723664916) (lf 1827033) (lf 1827033)) (lf 3424537))) (node (node (node (lf 86321394720907) (lf 3309923) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879653521) (lf 9371846803936382615596) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 1157560355305472038) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735787) (lf 1044946171204288534) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525670547) (lf 981891933633462330) (lf 117108525670547) (lf 117108525670547)) (node (lf 67624193450011) (lf 8043699252721969889338) (lf 67624193450011) (lf 67624193450011)) (node (lf 65427317907479) (lf 1157560360137310318) (lf 65427317907479) (lf 65427317907479)) (node (lf 136356019486902) (lf 7453376408669798318116) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 85837127663781805736280076) (lf 6641539521041959993372) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 9371927891819419615318) (lf 2105529) (lf 2105529)) (node (lf 9224362949183415074970) (lf 945833992576483342) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 115457138711701987074490430) (lf 134155988795496) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727649128485) (lf 6862972508620426952734) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 141297176461332) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876163) (lf 111060607123476) (lf 1876163) (lf 1876163)) (lf 3195173))) (node (node (node (lf 25840603766799) (lf 3178869) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622757) (lf 9298140892434703007788) (lf 12416622757) (lf 12416622757)) (node (lf 1522266157846528083) (lf 15570575464) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 7584211049) (lf 7453223280784909303834) (lf 7584211049) (lf 7584211049))) (node (node (lf 47832447049751) (lf 5829873768000938803216) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 9298239979323086733370) (lf 8389107757) (lf 8389107757)) (node (lf 1108007568553951430) (lf 738667307118805004) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360920) (lf 130853024677926) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 52228882915351) (lf 7527046286976412385308) (lf 52228882915351) (lf 52228882915351)) (node (lf 125907840344261) (lf 88520619204628) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 7305658328797149446158) (lf 14832803997) (lf 14832803997)) (node (lf 2105597) (lf 9224281872839343685702) (lf 2105597) (lf 2105597))) (node (node (lf 15637749925) (lf 9297996769550045495326) (lf 15637749925) (lf 15637749925)) (node (lf 5167996941) (lf 1318934) (lf 5167996941) (lf 5167996941)) (node (lf 1621361844068098088) (lf 747682203089190934) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3375425)))) (node (node (node (node (lf 319503) (lf 3244363) (lf 319503) (lf 319503)) (node (lf 97318524477583) (lf 9298275992726942973982) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556239) (lf 1157532866709061658) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960523) (lf 882796790993436694) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389090458612408332) (lf 3375485) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16577405111) (lf 9372026949020989390894) (lf 16577405111) (lf 16577405111)) (node (lf 102762974726248130400518164) (lf 1157562556342026308) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104933028021) (lf 137449289236506) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 87421711769739) (lf 9372080975723843518480) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341871) (lf 9298122895628379537484) (lf 8523341871) (lf 8523341871)) (node (lf 16711884953) (lf 127552744914956) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663447770) (lf 9224317884044176670758) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 270361) (lf 9297996768450533867548) (lf 270361) (lf 270361)) (node (lf 44535120453701) (lf 1157540562351046668) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587343) (lf 9224263827654508593166) (lf 17114587343) (lf 17114587343)) (lf 3457297))) (node (node (node (lf 13624254603) (lf 3318163) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 9372080988917983051816) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491791) (lf 1125990077601628196) (lf 131406606491791) (lf 131406606491791)) (node (lf 1639371844128178220) (lf 909834881834975254) (lf 1639371844128178220) (lf 1639371844128178220))) (node (node (lf 29139004497941) (lf 963877532842246168) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 8043618185729653817398) (lf 12416639157) (lf 12416639157)) (node (lf 8117540287063797563540) (lf 1157562556744679498) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528440148023) (lf 107763145932836) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8043618172539944263818) (lf 7527046284777389129752) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96718788214909369626001440) (lf 9298239990318203011150) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066955) (lf 9224416948942327840780) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513900345000124) (lf 115462277578826) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125355869667493) (lf 9298140883638609985564) (lf 125355869667493) (lf 125355869667493)) (node (lf 14027399365) (lf 1157532865903755278) (lf 14027399365) (lf 14027399365)) (node (lf 1810649) (lf 9076491719979493965844) (lf 1810649) (lf 1810649)) (lf 3162395))) (node (node (node (lf 112710479093899) (lf 3309929) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405011) (lf 9150503889449974857772) (lf 12282405011) (lf 12282405011)) (node (lf 14027448525) (lf 13288128545) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735727) (lf 1126010965704917014) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136316053) (lf 963883583041880142) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325083) (lf 8043708259921224646714) (lf 12819325083) (lf 12819325083)) (node (lf 119311441748167) (lf 1157562559563251828) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393833) (lf 7748542328248197529636) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914386186381) (lf 7526983236581629083676) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445588753034933305504) (lf 9298276023513268551766) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369947) (lf 1125977980355657742) (lf 8389369947) (lf 8389369947)) (node (lf 140204578824415) (lf 135255903092846) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 97318121824421) (lf 8043591150937750011934) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410282221707) (lf 1157533965818052628) (lf 120410282221707) (lf 120410282221707)) (node (lf 15638241477) (lf 134150351650836) (lf 15638241477) (lf 15638241477)) (lf 3326245))) (node (node (node (lf 96216999387275) (lf 3162487) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058197) (lf 9372026947921477763116) (lf 12685058197) (lf 12685058197)) (node (lf 120410953392339) (lf 17248927854) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731804368) (lf 9076536759274302636058) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10330573028833030774806) (lf 6346391609265000529936) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107357) (lf 9150503904843137646664) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 909804095509020684) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 7305793449980110340134) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 34636696838159) (lf 9371720694350722990108) (lf 34636696838159) (lf 34636696838159)) (node (lf 954875284611965122) (lf 141302814277665) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376087639) (lf 115458251046926) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 9003056051943247773766) (lf 3252619) (lf 3252619))) (node (node (lf 4094009381) (lf 8855355976573503766558) (lf 4094009381) (lf 4094009381)) (node (lf 5167947789) (lf 141300532297750) (lf 5167947789) (lf 5167947789)) (node (lf 136904835899561) (lf 909811792090447894) (lf 136904835899561) (lf 136904835899561)) (lf 3506497)))) (node (node (node (node (lf 581671) (lf 3539279) (lf 581671) (lf 581671)) (node (lf 131404458746023) (lf 8043618178033072422952) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967751) (lf 1157555956453589018) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250187) (lf 1098969576328445974) (lf 16846250187) (lf 16846250187))) (node (node (lf 14026940559) (lf 3473789) (lf 14026940559) (lf 14026940559)) (node (lf 16577388711) (lf 9371765743541136310324) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206611) (lf 1157555959406379078) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664461493) (lf 8560181047596826542106) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 102814874558603) (lf 7526974227183351070744) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325087) (lf 9298239989218691383372) (lf 12819325087) (lf 12819325087)) (node (lf 52232909905995) (lf 137448349712396) (lf 52232909905995) (lf 52232909905995)) (node (lf 1144052309766652090) (lf 127556503011396) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1319065) (lf 8043699236229295472668) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485877828) (lf 1157560353560641548) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 778321) (lf 738671705165316116) (lf 778321) (lf 778321)) (lf 3195157))) (node (node (node (lf 909811796654784651) (lf 3473761) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 7583703057) (lf 9371729710346070769708) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 17248337958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 1098986069003108374) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1243022086335823893) (lf 878304192522305566) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416622761) (lf 9371909859828724056118) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834291348) (lf 1157560358258262098) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1684412239320891446) (lf 127554355527716) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 15944730714125) (lf 8043618169236979400728) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564833) (lf 9372081009808703979598) (lf 1564833) (lf 1564833)) (node (lf 138003407855819) (lf 9002677718788222386190) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243729007) (lf 135253487173706) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 30239724216359) (lf 9372080982320913285148) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638143177) (lf 1071945231530573838) (lf 15638143177) (lf 15638143177)) (node (lf 1777873) (lf 7305649324896429572116) (lf 1777873) (lf 1777873)) (lf 3391773))) (node (node (node (lf 112711552868493) (lf 3211631) (lf 112711552868493) (lf 112711552868493)) (node (lf 12215287954) (lf 9298086849239174463532) (lf 12215287954) (lf 12215287954)) (node (lf 14027432137) (lf 13556596769) (lf 14027432137) (lf 14027432137)) (node (lf 131407411798191) (lf 1099005860212703254) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 954862087250813074) (lf 1135039060579942512) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548349) (lf 8043744288718243676218) (lf 1548349) (lf 1548349)) (node (lf 135804653068499) (lf 6124958620587021942796) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528306077753) (lf 9224281854147646013476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730829) (lf 8043492070646436053020) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 9372026973210245202010) (lf 1728707) (lf 1728707)) (node (lf 6241755165) (lf 6125057700878335901710) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099197104318) (lf 137455463252086) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11879653543) (lf 7379535385880762466334) (lf 11879653543) (lf 11879653543)) (node (lf 8634004080183119200394) (lf 1071945231933227028) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15369543845) (lf 7453367392674450538516) (lf 15369543845) (lf 15369543845)) (lf 3506473))) (node (node (node (lf 113811198697611) (lf 3309943) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443154581) (lf 8043618181331607306286) (lf 16443154581) (lf 16443154581)) (node (lf 981902380739748034) (lf 17248993398) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1153054011328954544) (lf 7305658335394219212826) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14564139161) (lf 9371657637358869921808) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 9150512912042392404040) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 1107962482066112524) (lf 8120901705) (lf 8120901705)) (node (lf 68727731871803) (lf 7453376409769309945894) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664369572614550798350) (lf 6862999529118679597084) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 1157503178955145228) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 135249460641806) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 8781596046065551425610) (lf 3449251) (lf 3449251))) (node (node (lf 103915460010125) (lf 8855364983772758523934) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 141302814277654) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789159081) (lf 1098962979258581014) (lf 132506789159081) (lf 132506789159081)) (lf 3195205)))) (node (node (node (node (lf 13490266265) (lf 3277139) (lf 13490266265) (lf 13490266265)) (node (lf 1071961176731410598) (lf 9298077839840896450600) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405532717255) (lf 11006148641) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389484589) (lf 13556596758) (lf 8389484589) (lf 8389484589))) (node (node (lf 7674638256168252850316) (lf 3383707) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 9371864822732938641460) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319253) (lf 1157562556476244038) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982748852) (lf 8781559990880253329434) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 120407194820755) (lf 6641539518842936737816) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325175) (lf 9372081008709192351820) (lf 17114325175) (lf 17114325175)) (node (lf 67626072694859) (lf 8560181039900245147660) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615709) (lf 137452107808836) (lf 8389615709) (lf 8389615709))) (node (node (lf 160531650773029) (lf 8043708243428550230044) (lf 160531650773029) (lf 160531650773029)) (node (lf 119310502125765) (lf 141296773808142) (lf 119310502125765) (lf 119310502125765)) (node (lf 1056857) (lf 909808493555531796) (lf 1056857) (lf 1056857)) (lf 3326229))) (node (node (node (lf 42334217707533) (lf 3162467) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686383) (lf 8043618180232095678508) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 1157552658723962918) (lf 7583965263) (lf 7583965263)) (node (lf 13503584177088541573198) (lf 945864778902454294) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 86321931657363) (lf 954870335063883822) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622825) (lf 9372026953419035902006) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470487) (lf 1157560359734657128) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775308983) (lf 137449960325156) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069837) (lf 9372080980121890029592) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548449) (lf 9372026969911710318676) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675210) (lf 9529638926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186634747998) (lf 134154512400466) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12215189671) (lf 7527046288075924013086) (lf 12215189671) (lf 12215189671)) (node (lf 12175328519692063703115) (lf 1107974028549603342) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1712289) (lf 7748380189865518874644) (lf 1712289) (lf 1712289)) (lf 3359007))) (node (node (node (lf 918828891648401546) (lf 3457393) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64325524299813) (lf 9371900847131911159852) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 14093533217) (lf 14027399313) (lf 14027399313)) (node (lf 1080995317913600174) (lf 1108016358136594454) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 30238650343447) (lf 5829855753602429288464) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107771) (lf 8855419042361449857082) (lf 8389107771) (lf 8389107771)) (node (lf 999917878962176198) (lf 9002650696090946486284) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 113643749955258445145505848) (lf 108862791794726) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615939724) (lf 9371657643955939688476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178125984563269) (lf 9372063014101892137072) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353243) (lf 8560027918612425900046) (lf 16980353243) (lf 16980353243)) (node (lf 1056893) (lf 7748542345840383574084) (lf 1056893) (lf 1056893))) (node (node (lf 15637749927) (lf 7896044219945569435678) (lf 15637749927) (lf 15637749927)) (node (lf 5436448843) (lf 141298250317846) (lf 5436448843) (lf 5436448843)) (node (lf 66528037642281) (lf 8781541973183208931348) (lf 66528037642281) (lf 66528037642281)) (lf 3391797))) (node (node (node (lf 927837190414786698) (lf 3449251) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 103915996881045) (lf 9298077843139431333934) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 891820489163980868) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 107762474844186) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50029859676187) (lf 9371864802941729341456) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 9298239987019668127816) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 91268860657676) (lf 14564384969) (lf 14564384969)) (node (lf 13946297033705294348346) (lf 9076689888258703278118) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 122608365592719) (lf 9371765730346996776988) (lf 122608365592719) (lf 122608365592719)) (node (lf 5839118407) (lf 9395511308) (lf 5839118407) (lf 5839118407)) (node (lf 8523603999) (lf 8560172033800502018062) (lf 8523603999) (lf 8523603999)) (node (lf 3383707) (lf 9224480053213180903534) (lf 3383707) (lf 3383707))) (node (node (lf 103365905588364) (lf 8043744273325080887326) (lf 103365905588364) (lf 103365905588364)) (node (lf 936861435992506508) (lf 141303619682326) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1080992018976014504) (lf 11006148630) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342661))))) (node (node (node (node (node (lf 1597587) (lf 3490121) (lf 1597587) (lf 1597587)) (node (lf 11142328850567662002190) (lf 9150666011339979096094) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 61028331806795) (lf 10335035418) (lf 61028331806795) (lf 61028331806795)) (node (lf 1007723) (lf 1071946878649925654) (lf 1007723) (lf 1007723))) (node (node (lf 10035389081661512728588) (lf 3219847) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11437260579666835849238) (lf 9298113871936450363438) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 64327672045589) (lf 1157555959272161348) (lf 64327672045589) (lf 64327672045589)) (node (lf 1675407238955171892) (lf 130852219371546) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10404369013426501156891) (lf 9298239956233342550032) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228309023) (lf 8855392030659290234956) (lf 4228309023) (lf 4228309023)) (node (lf 14564368537) (lf 108861046964236) (lf 14564368537) (lf 14564368537)) (node (lf 139105067032763) (lf 9224281855247157641254) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1318945) (lf 8043618171436002656284) (lf 1318945) (lf 1318945)) (node (lf 117661167575234) (lf 1157533965281181708) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967038159) (lf 8560181040999756775438) (lf 14967038159) (lf 14967038159)) (lf 3375377))) (node (node (node (lf 109962438312080) (lf 3359063) (lf 109962438312080) (lf 109962438312080)) (node (lf 3288719401) (lf 8855419032465845207080) (lf 3288719401) (lf 3288719401)) (node (lf 131406606491847) (lf 1157555957124677668) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389238829) (lf 16509747222) (lf 8389238829) (lf 8389238829))) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 9298239976024551850036) (lf 3825541145) (lf 3825541145)) (node (lf 121510330671253) (lf 1157555959674814538) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 91270471270436) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868939) (lf 9150296712871999160344) (lf 120409073868939) (lf 120409073868939)) (node (lf 516145) (lf 9371909873022863589454) (lf 516145) (lf 516145)) (node (lf 138003542139091) (lf 8560235083095773691916) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245757) (lf 134153707094086) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125906229469349) (lf 8855401011470265925660) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107668906183) (lf 10805690382) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827025) (lf 1107966880112623636) (lf 1827025) (lf 1827025)) (lf 3473689))) (node (node (node (lf 95117487743115) (lf 3342691) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686377) (lf 7600977387255553949740) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 1125991177113255974) (lf 7583965257) (lf 7583965257)) (node (lf 132507192090831) (lf 1071967769371164694) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136283283) (lf 963880284506996808) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371881811994) (lf 8855355991966666555450) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 65426780905495) (lf 1126030759531855982) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050661371592886) (lf 7748524313849688014884) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 85837127663781805736230924) (lf 6715326497336932417564) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 9150666042126304673878) (lf 1450145) (lf 1450145)) (node (lf 9224371956382669815962) (lf 1044913185855029262) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204578889967) (lf 135255500439656) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10920724719606218145828) (lf 7600842271570151194654) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 129206509478091) (lf 1157509776561881108) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925315) (lf 115458653700116) (lf 1925315) (lf 1925315)) (lf 3227941))) (node (node (node (lf 43432789811215) (lf 3277173) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622741) (lf 9371927868729675431980) (lf 12416622741) (lf 12416622741)) (node (lf 185823237144659) (lf 17248878696) (lf 185823237144659) (lf 185823237144659)) (node (lf 111225898279995991730552880) (lf 7748371185964799000602) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10256777044239291973655) (lf 6862891436130552741904) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8389107741) (lf 9372026955618059157562) (lf 8389107741) (lf 8389107741)) (node (lf 5973401685) (lf 9395421196) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360888) (lf 134151559610406) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 34636696870927) (lf 8043555121041219354652) (lf 34636696870927) (lf 34636696870927)) (node (lf 125908377215173) (lf 2105377) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353229) (lf 107761669537806) (lf 16980353229) (lf 16980353229)) (node (lf 2105593) (lf 8560235114981610897478) (lf 2105593) (lf 2105593))) (node (node (lf 15637815465) (lf 9371783745845017919518) (lf 15637815465) (lf 15637815465)) (node (lf 5436448837) (lf 2105366) (lf 5436448837) (lf 5436448837)) (node (lf 1621357445551554600) (lf 10334978070) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3408193)))) (node (node (node (node (lf 581647) (lf 3260747) (lf 581647) (lf 581647)) (node (lf 131403519221927) (lf 9372080983420424912926) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197523471) (lf 1157536165243994138) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255266891) (lf 891803990382395414) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669479) (lf 9298276001523035996206) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 1157536168196784198) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641205941) (lf 7305793443383040573466) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 102815008792731) (lf 5829873772398985314328) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 8855419052257054507084) (lf 8523341855) (lf 8523341855)) (node (lf 1794139) (lf 130851279847436) (lf 1794139) (lf 1794139)) (node (lf 1144052860663447738) (lf 108864805060676) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 270353) (lf 9371783744745506291740) (lf 270353) (lf 270353)) (node (lf 48933166964805) (lf 1157552656979132428) (lf 48933166964805) (lf 48933166964805)) (node (lf 14966972575) (lf 9224281842053018107918) (lf 14966972575) (lf 14966972575)) (lf 3490065))) (node (node (node (lf 10403045515) (lf 3375457) (lf 10403045515) (lf 10403045515)) (node (lf 7583703085) (lf 7600842279266732589100) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 1157562554194542628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639378441197944876) (lf 945863679390810134) (lf 1639378441197944876) (lf 1639378441197944876))) (node (node (lf 46731190542357) (lf 878288799225069596) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639145) (lf 9371846809433940754486) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406036) (lf 1157552661676752978) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975031351) (lf 108862657576996) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8043618171440365453450) (lf 8855211858086892765208) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564861) (lf 9372026966613175435342) (lf 1564861) (lf 1564861)) (node (lf 138003676356819) (lf 666610811652964366) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153060609606779068) (lf 127556905664586) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 125356406538405) (lf 9371927859933582409756) (lf 125356406538405) (lf 125356406538405)) (node (lf 14564270277) (lf 1157536164438687758) (lf 14564270277) (lf 14564270277)) (node (lf 1810641) (lf 9224065672569438814228) (lf 1810641) (lf 1810641)) (lf 3195163))) (node (node (node (lf 112711552835723) (lf 3178861) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550840467) (lf 9298077842039919706156) (lf 12550840467) (lf 12550840467)) (node (lf 14027448521) (lf 13288874054) (lf 14027448521) (lf 14027448521)) (node (lf 132507191861423) (lf 1071972167417741334) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117110136348821) (lf 963886881576763476) (lf 117110136348821) (lf 117110136348821)) (node (lf 16845889723) (lf 7896161328929044070458) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415315) (lf 1126035157578367094) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393817) (lf 8560199067492894195748) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 121506572230797) (lf 7600770212876601507868) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 9372081014206750490710) (lf 1614019) (lf 1614019)) (node (lf 6241869853) (lf 6125012664882062114830) (lf 6241869853) (lf 6241869853)) (node (lf 140204578824383) (lf 137454926381166) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101716168335525) (lf 6863008537417445982238) (lf 101716168335525) (lf 101716168335525)) (node (lf 129206375243915) (lf 909815645347594260) (lf 129206375243915) (lf 129206375243915)) (node (lf 15638241445) (lf 135249863294996) (lf 15638241445) (lf 15638241445)) (lf 3408169))) (node (node (node (lf 113809185431691) (lf 3211639) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443220149) (lf 9298276000423524368428) (lf 16443220149) (lf 16443220149)) (node (lf 118211795902611) (lf 16375513121) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731804336) (lf 9224110711864247484442) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10330573028833030774804) (lf 6862900443329807499280) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091067) (lf 9298077857433082495048) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 945832893064855564) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 7453367402570055188518) (lf 2056315) (lf 2056315))) (node (node (lf 52228882882575) (lf 6715398554930970476572) (lf 52228882882575) (lf 52228882882575)) (node (lf 1026932878649893058) (lf 141303619682337) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6376087631) (lf 127552879132686) (lf 6376087631) (lf 6376087631)) (node (lf 3285391) (lf 9003083073541012045894) (lf 3285391) (lf 3285391))) (node (node (lf 3020201997) (lf 9298077834343338311710) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082885) (lf 141300800765974) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 945840589646282774) (lf 128108474212521) (lf 128108474212521)) (lf 3522881)))) (node (node (node (node (lf 11342651537) (lf 3162451) (lf 11342651537) (lf 11342651537)) (node (lf 131403384938639) (lf 7527172394363048755240) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 1157559254988521498) (lf 114912858267791) (lf 114912858267791)) (node (lf 137454927306954) (lf 1107976775717404694) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 11879456909) (lf 3506557) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 8043618184630142189620) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330785941) (lf 1157559257941311558) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664330421) (lf 9002902905366661087258) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407060603019) (lf 8043483061248158040088) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325179) (lf 9372026965513663807564) (lf 17114325179) (lf 17114325179)) (node (lf 52232909905947) (lf 7305793435686459179020) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072701) (lf 130855037943876) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 8855355975473992138780) (lf 1319057) (lf 1319057)) (node (lf 12101532535098593321030) (lf 1157562552583929868) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 761945) (lf 747678904554274836) (lf 761945) (lf 761945)) (lf 3227925))) (node (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 9371756731943835041836) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125265038) (lf 891803996489564198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574767) (lf 1107993268392067094) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1243039678521868309) (lf 963877533244899358) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416622745) (lf 8855419040162426601526) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 1157562557281550418) (lf 1761367) (lf 1761367)) (node (lf 1684415537855774774) (lf 130852890460196) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 33537051025429) (lf 9371864807339775852568) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105535) (lf 9298122900026426048596) (lf 2105535) (lf 2105535)) (node (lf 120410684874907) (lf 693632409685639182) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243728991) (lf 137452510462026) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 100617059377319) (lf 6862945487022662680606) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443769540) (lf 1157555955648282638) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105561) (lf 91269397528596) (lf 2105561) (lf 2105561)) (lf 3440925))) (node (node (node (lf 112711552966797) (lf 3244399) (lf 112711552966797) (lf 112711552966797)) (node (lf 12483723410) (lf 9371873825534146887724) (lf 12483723410) (lf 12483723410)) (node (lf 16174948557) (lf 13557309514) (lf 16174948557) (lf 16174948557)) (node (lf 140203773255855) (lf 1108013059601661974) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954862087519248530) (lf 1144046259834699888) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094124085) (lf 8855401027962940342330) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164807) (lf 78074720927756) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305946681) (lf 9224317882944665042980) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6936696433977169445004) (lf 8855148809891132719132) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 9298276025712291807322) (lf 1613893) (lf 1613893)) (node (lf 8389369885) (lf 90169483231246) (lf 8389369885) (lf 8389369885)) (node (lf 9445881518900173848766) (lf 7748524331441874059332) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 128104984289447) (lf 7527109338470707314718) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058123378647646346) (lf 1157559254585868308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1099005867796758692) (lf 7453376399873705295892) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3522857))) (node (node (node (lf 113811198828687) (lf 3375481) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716973625493) (lf 9297996778346138517550) (lf 101716973625493) (lf 101716973625493)) (node (lf 963886882651390098) (lf 16778215457) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2007157) (lf 7453232287984164061210) (lf 2007157) (lf 2007157))) (node (node (lf 972878685320454292) (lf 9371720687753653223440) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12684992669) (lf 9298122893429356281928) (lf 12684992669) (lf 12684992669)) (node (lf 5973286937) (lf 6125012663782550487052) (lf 5973286937) (lf 5973286937)) (node (lf 69827243499579) (lf 7748524314949199642662) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550765582) (lf 8043591149838238384156) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 47834058006599) (lf 1157509776025010188) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054815) (lf 137448483930126) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 9224317903835385970762) (lf 3482023) (lf 3482023))) (node (node (lf 846773498580074636) (lf 9298086841542593069086) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724033677) (lf 130852689133590) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835670185) (lf 1107970178647539734) (lf 136904835670185) (lf 136904835670185)) (lf 3227973)))) (node (node (node (node (lf 11275534480) (lf 3293523) (lf 11275534480) (lf 11275534480)) (node (lf 1071953480082833550) (lf 9371864816135868874792) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 113813078204559) (lf 17248321572) (lf 113813078204559) (lf 113813078204559)) (node (lf 7181279277) (lf 14093533206) (lf 7181279277) (lf 7181279277))) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 8855364995867386429492) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771141) (lf 945866983227408458) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135043461982617780) (lf 9076743924857162055706) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 102815008776331) (lf 6715326495137909162008) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819226783) (lf 8855392031758801862734) (lf 12819226783) (lf 12819226783)) (node (lf 50033349713947) (lf 8781541968785162420236) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615677) (lf 111063962566726) (lf 8389615677) (lf 8389615677))) (node (node (lf 160532187643941) (lf 8043735265026314502172) (lf 160532187643941) (lf 160532187643941)) (node (lf 128106595147973) (lf 1157515273717448718) (lf 128106595147973) (lf 128106595147973)) (node (lf 729121) (lf 945837291111366676) (lf 729121) (lf 729121)) (lf 3211543))) (node (node (node (lf 42334217805837) (lf 3195235) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 9297996777246626889772) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 1071947981584711718) (lf 5436465169) (lf 5436465169)) (node (lf 13503584177088541573166) (lf 1098987168514752534) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 99516071190675) (lf 963877534318641198) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622809) (lf 9372062982216054931510) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 1126027460996972648) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310192311) (lf 7305793448880598712356) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51129237020685) (lf 6198817663272125448220) (lf 51129237020685) (lf 51129237020685)) (node (lf 2105533) (lf 9372081013107238862932) (lf 2105533) (lf 2105533)) (node (lf 8191345281055680184474) (lf 882783596853772302) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186634747966) (lf 135254024044626) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12215238823) (lf 7600833264370896437278) (lf 12215238823) (lf 12215238823)) (node (lf 1486246156383649867) (lf 1157560353694859278) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 9445732885817342951584) (lf 9002758786880050085908) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473695))) (node (node (node (lf 918828892453707914) (lf 3482023) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987297813) (lf 9371909854331165917228) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 14093918290) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262788145326) (lf 1126030756914511894) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 47830836387863) (lf 6346364587667236257808) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074909) (lf 9150566947541339553850) (lf 4094074909) (lf 4094074909)) (node (lf 1108007568621101266) (lf 9076437672385918910476) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 113643749955257345633878072) (lf 111061815083046) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8117414157133615890572) (lf 6862945485923151052828) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 178126521434181) (lf 9372081028500401651824) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832853149) (lf 8781388847497343172622) (lf 14832853149) (lf 14832853149)) (node (lf 1056889) (lf 9002920942854914785348) (lf 1056889) (lf 1056889))) (node (node (lf 11879653541) (lf 8043618172535514284062) (lf 11879653541) (lf 11879653541)) (node (lf 5167996997) (lf 91270269943830) (lf 5167996997) (lf 5167996997)) (node (lf 62129453998121) (lf 9002902902068126203924) (lf 62129453998121) (lf 62129453998121)) (lf 3359031))) (node (node (node (lf 927837191354318991) (lf 3473785) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702322458773) (lf 8855364992568851546158) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158341) (lf 1157533969039278148) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 108861986488346) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738724379) (lf 8855364976076177129488) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 9372026963314640552008) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 7305658327697637818380) (lf 16711885015) (lf 16711885015)) (node (lf 13946306040904549089338) (lf 9224263840848648126502) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 855771900802187406) (lf 7527109337371195686940) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1468220762757857351) (lf 10805673996) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070935) (lf 8781532962685419290638) (lf 14967070935) (lf 14967070935)) (lf 3178765)) (node (node (lf 103365704188044) (lf 8855419026968287068190) (lf 103365704188044) (lf 103365704188044)) (node (lf 990906280989769868) (lf 141303753916438) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1117020815994978472) (lf 882795691481792534) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3211591))))) (node (node (node (node (node (lf 13020315786) (lf 3539273) (lf 13020315786) (lf 13020315786)) (node (lf 91277957943850287122137102) (lf 9298239963929923944478) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 10805788698) (lf 61028197556295) (lf 61028197556295)) (node (lf 876619) (lf 1098968476816801814) (lf 876619) (lf 876619))) (node (node (lf 82209907429036952849072140) (lf 3244411) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11437512784544570728470) (lf 9150666020136072118318) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 64327135043605) (lf 1157559257807093828) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 134150754304026) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1270064576834273307) (lf 9372026932528314974224) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341879) (lf 9298113888429124780108) (lf 8523341879) (lf 8523341879)) (node (lf 16711885001) (lf 111060070252556) (lf 16711885001) (lf 16711885001)) (node (lf 140204578791611) (lf 9002956955159259398182) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 270367) (lf 8855274910680699322396) (lf 270367) (lf 270367)) (node (lf 117661570228418) (lf 1157536164304470028) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587351) (lf 9002902898769591320590) (lf 17114587351) (lf 17114587351)) (lf 3408145))) (node (node (node (lf 9597722763) (lf 3424599) (lf 9597722763) (lf 9597722763)) (node (lf 3288719377) (lf 9298239969427482083368) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 1157559255659610148) (lf 122609439662223) (lf 122609439662223)) (node (lf 1639378441600843852) (lf 16778215446) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 1728659) (lf 963877532305375248) (lf 1728659) (lf 1728659)) (node (lf 8120639529) (lf 9372026952319524274228) (lf 8120639529) (lf 8120639529)) (node (lf 134704470204565) (lf 1157559258209747018) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827109511255) (lf 7305658340891777351716) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6862900449933387776138) (lf 9297870665461944008728) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1056831) (lf 8855419053356566134862) (lf 1056831) (lf 1056831)) (node (lf 121510733439131) (lf 8781695091172493295628) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664395965) (lf 135253218738246) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125906229502117) (lf 8855419025868775440412) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 17248141326) (lf 15638012103) (lf 15638012103)) (node (lf 2105567) (lf 6051225691885624573972) (lf 2105567) (lf 2105567)) (lf 3490073))) (node (node (node (lf 112709673787531) (lf 3178857) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686353) (lf 8043699245025388494892) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 13153894433) (lf 5436416017) (lf 5436416017)) (node (lf 132507192090799) (lf 1098989367538040854) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339658901) (lf 963882483530252364) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107355) (lf 9298077849736501100602) (lf 12685107355) (lf 12685107355)) (node (lf 103367511432038939215151126) (lf 1157562559160598638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139654554370230) (lf 8781541981979301953572) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 86322065875085) (lf 6862900449926877265948) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105521) (lf 9298239994716249522262) (lf 2105521) (lf 2105521)) (node (lf 6241869909) (lf 1098956382188781582) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889951) (lf 137454523727976) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10920940896786848227366) (lf 8043564129339985739806) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 113813212455051) (lf 9932382228) (lf 113813212455051) (lf 113813212455051)) (node (lf 15705342146) (lf 127553281785876) (lf 15705342146) (lf 15705342146)) (lf 3260709))) (node (node (node (lf 43433863553039) (lf 3309941) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443187381) (lf 9150666019036560490540) (lf 16443187381) (lf 16443187381)) (node (lf 185823505580115) (lf 15972810785) (lf 185823505580115) (lf 185823505580115)) (node (lf 132507191877809) (lf 8560027925209495666714) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 8043483056850111528976) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 9372080998813587701818) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 882782497342144524) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 135251071254566) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52228882915343) (lf 8855211860285916020764) (lf 52228882915343) (lf 52228882915343)) (node (lf 125908377247941) (lf 141300398063649) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832738461) (lf 108861181181966) (lf 14832738461) (lf 14832738461)) (node (lf 2105585) (lf 9002956972751445442630) (lf 2105585) (lf 2105585))) (node (node (lf 8560118009301034123428) (lf 8043681222930297585694) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 141300398063638) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621361843598065704) (lf 882790193923571734) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3440961)))) (node (node (node (node (lf 319511) (lf 3293515) (lf 319511) (lf 319511)) (node (lf 131403519221903) (lf 8855211866882985787432) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929432590) (lf 1157540563290570778) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 909818389160312854) (lf 16846282987) (lf 16846282987))) (node (node (lf 97316511015053) (lf 3416479) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819292327) (lf 9372062977818008420398) (lf 12819292327) (lf 12819292327)) (node (lf 134704738771155) (lf 1157540566243360838) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641074869) (lf 7453376403172240179226) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102814874558611) (lf 6346382606463792283672) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325111) (lf 9298140910026889052236) (lf 12819325111) (lf 12819325111)) (node (lf 67626206978123) (lf 134149814779916) (lf 67626206978123) (lf 67626206978123)) (node (lf 1144052860663316666) (lf 111063828348996) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319071) (lf 8043681221830785957916) (lf 1319071) (lf 1319071)) (node (lf 57729259987013) (lf 1157555955514064908) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114587295) (lf 9003056021156922195982) (lf 17114587295) (lf 17114587295)) (lf 3522833))) (node (node (node (lf 13624270987) (lf 3408225) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 8855220876281263800364) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 11140382753) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 1044942872669356054) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 878304192388087836) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 9371864823832450269238) (lf 12416639129) (lf 12416639129)) (node (lf 9002984002601856041108) (lf 1157555960211685458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1684415537923154006) (lf 111061680865316) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 8043618172539877081226) (lf 9371720692151699734552) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564857) (lf 9298276019115222040654) (lf 1564857) (lf 1564857)) (node (lf 122610245066907) (lf 81373390077966) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153060609204125884) (lf 130855440597066) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 125356406571173) (lf 9298239962830412316700) (lf 125356406571173) (lf 125356406571173)) (node (lf 15638012101) (lf 1157540562485264398) (lf 15638012101) (lf 15638012101)) (node (lf 2105565) (lf 90169885884436) (lf 2105565) (lf 2105565)) (lf 3244315))) (node (node (node (lf 95118293082253) (lf 3244397) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550856851) (lf 9371864818334892130348) (lf 12550856851) (lf 12550856851)) (node (lf 16174948559) (lf 13288611910) (lf 16174948559) (lf 16174948559)) (node (lf 140203773485263) (lf 1098993765584617494) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 810733705035423890) (lf 1117009268907638868) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16845856923) (lf 8043735281518988918842) (lf 16845856923) (lf 16845856923)) (node (lf 135804250415303) (lf 1157562559697469558) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393785) (lf 8781559996377811468324) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 103914386137229) (lf 7822131141761518780444) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630403) (lf 9150666044325327929434) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 84671925010446) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106334) (lf 135256305746036) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11342766245) (lf 8043600158137004769310) (lf 11342766245) (lf 11342766245)) (node (lf 8634058124478226456770) (lf 1157540562887917588) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443547845) (lf 137448886583316) (lf 16443547845) (lf 16443547845)) (lf 3424553))) (node (node (node (lf 113810124972175) (lf 3252619) (lf 113810124972175) (lf 113810124972175)) (node (lf 12148056213) (lf 9372062976718496792620) (lf 12148056213) (lf 12148056213)) (node (lf 120410819158163) (lf 17248977012) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731607728) (lf 91269800181786) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12416393365) (lf 7526983229984559317008) (lf 12416393365) (lf 12416393365)) (node (lf 12685058221) (lf 9371864833728054919240) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 1044912086343401484) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979483) (lf 7748515307749944885286) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52231030431767) (lf 6862972507520915324956) (lf 52231030431767) (lf 52231030431767)) (node (lf 1026937276696404162) (lf 141303753916449) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8523604059) (lf 130851414065166) (lf 8523604059) (lf 8523604059)) (node (lf 3350935) (lf 9076870049835984470086) (lf 3350935) (lf 3350935))) (node (node (lf 4094009357) (lf 9371864810638310735902) (lf 4094009357) (lf 4094009357)) (node (lf 121509793849541) (lf 141301337702422) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803273) (lf 1044919782924828694) (lf 136905372803273) (lf 136905372803273)) (lf 3547567)))) (node (node (node (node (lf 13490135185) (lf 3195219) (lf 13490135185) (lf 13490135185)) (node (lf 131404458745999) (lf 7600959370658021179432) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 1157560354500165658) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389533803) (lf 13153894422) (lf 8389533803) (lf 8389533803))) (node (node (lf 14026940557) (lf 3539325) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287311014) (lf 7527172400960118521908) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704470319301) (lf 1157560357452955718) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 9076689881661633511450) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 120409073885339) (lf 9297861658262689251352) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 9298276018015710412876) (lf 12819292335) (lf 12819292335)) (node (lf 52232909840411) (lf 7453376395475658784780) (lf 52232909840411) (lf 52232909840411)) (node (lf 8389615733) (lf 134153572876356) (lf 8389615733) (lf 8389615733))) (node (node (lf 1351717) (lf 9298077833243826683932) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593321028) (lf 1157506477624295438) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 761937) (lf 9932292116) (lf 761937) (lf 761937)) (lf 3277077))) (node (node (node (lf 24740957921293) (lf 3514795) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702697) (lf 9371765739143089799212) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092016033906830) (lf 1157536166049300518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856700463) (lf 1126007667169984534) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1243039680132481045) (lf 981891931754414110) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622837) (lf 9150666024534118629430) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587207) (lf 1157555961688080488) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204444672215) (lf 134151425392676) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 51129237069845) (lf 9371927857734559154200) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548473) (lf 9371927890719907987540) (lf 1548473) (lf 1548473)) (node (lf 138003407855771) (lf 738668406630432782) (lf 138003407855771) (lf 138003407855771)) (node (lf 69826975227999) (lf 127557442535506) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 100067236446375) (lf 8043537107742221467678) (lf 100067236446375) (lf 100067236446375)) (node (lf 1663051) (lf 1098966829294845966) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 7231871355800711905300) (lf 1777825) (lf 1777825)) (lf 3473693))) (node (node (node (lf 774704907479523466) (lf 3285391) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12483739794) (lf 9150539918246993887276) (lf 12483739794) (lf 12483739794)) (node (lf 14027432081) (lf 13557047370) (lf 14027432081) (lf 14027432081)) (node (lf 1144046262788374734) (lf 1126027458379579414) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 954862087519273109) (lf 1144052856904466556) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094124077) (lf 9298122885732774887482) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 7305550241306580729868) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445950943288) (lf 9224443983734231646244) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117288054694580748428) (lf 9150296715071022415900) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 9372081016405773746266) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853205) (lf 7231862345302922264590) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 8781541999571487998020) (lf 2105473) (lf 2105473))) (node (node (lf 12416524455) (lf 7600896314765679738910) (lf 12416524455) (lf 12416524455)) (node (lf 8634058124478159274122) (lf 1157560354097512468) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 7748524305053594992660) (lf 1908841) (lf 1908841)) (lf 3359023))) (node (node (node (lf 783713206245908618) (lf 3408249) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702591025317) (lf 9371783754641110941742) (lf 134702591025317) (lf 134702591025317)) (node (lf 981901281160872082) (lf 16778535034) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 68727597867093) (lf 7748380193164053757978) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 9371765723749927010320) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 8855419050058031251528) (lf 16980091053) (lf 16980091053)) (node (lf 8120901657) (lf 84671790792716) (lf 8120901657) (lf 8120901657)) (node (lf 13946306041455445885018) (lf 8781541983078813581350) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 105014032031887) (lf 6863008536317934354460) (lf 105014032031887) (lf 105014032031887)) (node (lf 5302198343) (lf 1157515273583230988) (lf 5302198343) (lf 5302198343)) (node (lf 8523604047) (lf 7305793436785970806798) (lf 8523604047) (lf 8523604047)) (node (lf 3514795) (lf 9224444009022999085138) (lf 3514795) (lf 3514795))) (node (node (lf 103365905588388) (lf 9371873817837565493278) (lf 103365905588388) (lf 103365905588388)) (node (lf 121509793800333) (lf 141303216979990) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117024664621449416) (lf 1125984577425457174) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260741)))) (node (node (node (node (lf 13423018128) (lf 3342675) (lf 13423018128) (lf 13423018128)) (node (lf 1071961176731410574) (lf 8855364989270316662824) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491851) (lf 1157536165915082788) (lf 131406606491851) (lf 131406606491851)) (node (lf 8389533773) (lf 15570108438) (lf 8389533773) (lf 8389533773))) (node (node (lf 1220755) (lf 3441023) (lf 1220755) (lf 1220755)) (node (lf 3825639465) (lf 9150548929844295155764) (lf 3825639465) (lf 3825639465)) (node (lf 119311307415701) (lf 1157540566511796298) (lf 119311307415701) (lf 119311307415701)) (node (lf 1117027413064843444) (lf 9076897047244492931098) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 120407194820747) (lf 6862900447727854010392) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325167) (lf 8043744299713359953998) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694811) (lf 9002902897670079692812) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389566557) (lf 115462009143366) (lf 8389566557) (lf 8389566557))) (node (node (lf 160532187676709) (lf 9150539909450900865052) (lf 160532187676709) (lf 160532187676709)) (node (lf 13490512069) (lf 747686058359308302) (lf 13490512069) (lf 13490512069)) (node (lf 106390194915959185433296928) (lf 1044916484389912596) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227927))) (node (node (node (lf 1207006483456327693) (lf 3228003) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879686289) (lf 7527172396562072010796) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 1157555957258895398) (lf 5436448841) (lf 5436448841)) (node (lf 13503521126143666798638) (lf 1126008766681628694) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117108257235091) (lf 963877534855512118) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 9372080996614564446262) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 1157562558757945448) (lf 47834326425623) (lf 47834326425623)) (node (lf 139654621749462) (lf 8560172045895129923620) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 51131384569877) (lf 6346391615862070296604) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515697) (lf 8855419057754612645974) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675162) (lf 891790796242731022) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186634616894) (lf 137453047332946) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1384489) (lf 8043555122140730982430) (lf 1384489) (lf 1384489)) (node (lf 1486246157188956235) (lf 1125988427059118094) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2900074) (lf 107762072190996) (lf 2900074) (lf 2900074)) (lf 3490079))) (node (node (node (lf 918828892453732493) (lf 3506545) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11363716799950966136868) (lf 8855419034664868462636) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728595) (lf 17248698450) (lf 1728595) (lf 1728595)) (node (lf 1144045712696787118) (lf 1126035154961088534) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5838675991) (lf 7526956208386795044880) (lf 5838675991) (lf 5838675991)) (node (lf 8389107765) (lf 9298140900131284402234) (lf 8389107765) (lf 8389107765)) (node (lf 1108004270019068102) (lf 666609712141336588) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775554793) (lf 115459861659686) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 17044242358287) (lf 8043537106642709839900) (lf 17044242358287) (lf 17044242358287)) (node (lf 178126521466949) (lf 9372081032898448162936) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832804045) (lf 9002749776382260445198) (lf 14832804045) (lf 14832804045)) (node (lf 1056881) (lf 7748542346939895201862) (lf 1056881) (lf 1056881))) (node (node (lf 128104984289445) (lf 8855274911780210950174) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336231399437) (lf 141298384551958) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500509225) (lf 9003083046053221351444) (lf 66527500509225) (lf 66527500509225)) (lf 3473723))) (node (node (node (lf 927837191354310794) (lf 3506553) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9002857885867424645268) (lf 9150512897748741242926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 1157536168062566468) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675407239156768852) (lf 111061009776666) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 50031738740763) (lf 9371900831738748370960) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 9372081006510169096264) (lf 4228341791) (lf 4228341791)) (node (lf 14564384921) (lf 7453232280287582666764) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140459) (lf 7748542329347709157414) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 999903581619609754) (lf 7600896313666168111132) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 118211393167559) (lf 17248124940) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070927) (lf 9002893891570336563214) (lf 14967070927) (lf 14967070927)) (lf 3244301)) (node (node (lf 846773498580074636) (lf 9150566932148176764958) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 137449758998550) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117024664621220008) (lf 891802890870751254) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p33188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13cc222875705521b7443c87731082062c3c4897b009e23dc119808a908300d43b0876715761d9455e84e9155a17642798763157e210430f88f700a62aba4e8c5b506920d0c07a48c18ec21d9c55d8765157a13a455685d90ec62afc4608ab10cee27441b790110b9e32e24e8c761156216bc2dc87610ec62afc3b38abb09d22ab430f8aaf080200d41fc802b0eca2af42ec88c10b6a0d241a18621146e014c02a88f712f6274415482a312622a4c00380bd01e94166015800690831d8c3b08abf05ca15543b38abb089208cc0c68765157a1d5c1a4884093a31d8c3b08abf05ca15543b38abb089208cc0c68765157a1d5c1a4867709de210636e887710f21dc43b987b30f1220c40a180870b3e03dc0b38061208a2742274c7610ece2aec3b18abf21061d843b38abb0eca2af427485db1422006447b801b12624224843884120b12ace0ad8031000d21063b08767157611243b28abd09ee062c3b18abf006a022c3c387890f161dc43b987750f661e8c3f4883301d61a8c4bd805510351a8e3b18761157e1d5c2d38349066a1554172859f02860cac0b780f7108113a63b08765157a1d9c55d8763157e23042dc85b50b5e188430f8a37155e4234351908507f21004015803500a6015447b897b031a08cc2aa82e520fa1e1c3b887b3028605140549081095613a4559846d000d42363b0876521122af2845c04d000d1a8e3b08765157a2ac42778763157e19dc3ab86dd10fa1dd43e888790ee61e243b38abb0c3e2abc3108a370b7216bc1a3833d210e41f420081ff06c60ebc0cb8cb903921a8c0d08a10a0fb00d402988f7031a41f2844c2a70552284400d8930a10f08c41198a11003223da842c7610ece2aec3b18abf06c2420e30f8aaea10303dc3b08765157a1d9c55d8763157e1d5c2dc85b50b5e0d2419e80a90966056433a897b0dba04cc43c86210c3e1dcc51b8aaf0f12100402988f720ff08cc83ec449011541ee2908c9ea0f321dc83bc88f111941d633b84ef0a9e1b74839c489104221da838d06b06bd41be2df8fdb107541b61ac906b8ff61dbc0cf50698f921fe641587f8a0cf17dc65c47a98ef21ea25ebcbd70d962f42832c6f31831418e05182d0a0c3028c003505f86b61fc62df87f120bb220c41d505b8b5e0d2419e815d013a056a82cc7610ece2aec3b18abf068e0cf431081fb146d415e0528006a0ab0b3c05182569f5b17447d65053814a41460168006a09f09740cf504d8ec2162c2de504b8aba04540ad49698be21baa4b0c96105b60b5c4b4496192c20b8c4c550498eba13a42b5859ea08f0d3c1c350218b4e1d848105045866a169c0c050438226043c00350418052016a81fc59f0e7e2264416503d85e20644060811102b140ee1a984daa0731f6c130503783220bac187834aa06b17340d65033846a07ea818c029000d04ae28084ac825304ac00081288ce71d9c22c867297072e045c1834aa05f169c2d4834aa05b1d9c339502b8aae15641b850298fca0caa813c6630c7d40961a6836e9dab3b541955023869e001a810c42f086a184432c501f8c2a171a80ec02900ad406e3bc8838a0331dcc43c50178b3e1ecc447882ea02b06442b3805502b520864478820906b1ddc41a859ea027168c2174ed58fc6226644d88988f5b1eb43cec8850f393b4e76a851d1da51ebe43787aea023172c1b7500f89de122a806c2cd051e0942805c2cd051e095a804c5f50dd530b64938679124930ae6158c2d0695401e177823d069530ce2e983f8986330c4619834a9ff30d347fc417d831e0c4c0be50059016206225dc4bb0972167a801c7450d8d400630785c687030d3c1c047438eb21d0a7ffc75b0aaa0cac0a287e51ffb223c3d94ffb8ebe1994195885b10ba1fa27fcc49908ed3fde43788869feb17442e34ff3813e001a412c89b10492136441884c8ed31da44268626907b20f42df4ff18ece1d8c3b08b330c6a2caa53dc763146229ea7f7c203174d3fb62d785a7014e028c29f47ff90561ffa7f5c4031f553f8e2048fe29fd30e241c7836d19112ade3b387650bba177c55b4fe78c1e3f963b387610cad3f8e3038faa901721bc405484182fe274240dc621146d1f2e23e8fca8edf1dbc3e5476d8b7e21043b6881b08ce3f86637847d18913f7e1ec835e9fbb0d441f883709fb71da43e0819e9fb311f47ebc4671fab0d7c7e9cf9f10293f4606280068f23220c3c84fcf896a11a240ec82b10393f267e485be9f9b19f47e5c5bf08ce3f264208fc790ae206a7e2c39d0bed3ea64208fa89f8707040ce4fc19986101c64b4fbf880e198c5804fbd87c63eca7ddc13301713ee605080069f6f21042df4fb591061f023bec8830ef93ece3038fa49f633e1c4054faf87b23e927d6c7650ec609c434d4fab9f460f027cbc5bf080e210c40783c094631d9c3b18f971461203e415880e907f20fc7d4c6030b7d3e9e62483dd1f4b0efc7d1c76b10153e864048f9f91061fc27cec7650ec2135435f4f9b804e023403d4f9986c20fe27cbc7670ec6188c3128a88946328c430f8a2e9f2b003c5f24f9383da0f8c09980409f2317147c7c027000d1ff644287fc8ed71dac7c6c83f0b7d3e2e26d86be9f13188c3128b509f0f21bc41f4f85801e004c5f54f8385261b027c0c445046217743324f7f868e0d0c0da81e69efb16e42da837f0769) (ReplayFast.packedGroup 6 0x420e0c59082a16b1d8c3b0876716ba15542a789b1019a2cea355c7610eca1d9c5ad85b50b4e2ff426e86aaa1671d943b184970d3142c643d87a2a15f2a6c3b0876711aa001c2d38349066a028c0bf50ad813a001a447c9b10aaa02ac849888f01d11f9e3f3832a95370d240138a9aa14b16bc1a4833d02120562851c7610ece1e1c49c8be52146429446a8007013e1d8c5ae876516b616bc1a4833d21562a9c33c90ad17aa02ac0518159136142b63c38be50ec21d9c49c90a3214a2354003809f21561d943b185b50b5e1a7434d85cf014e12aa855c7670ec2169c1a483350496028c274817f01b62822854c0db09d1429e1a1833d013e09fa852c0271f2a2e82851cbe50ec21d9c3c3893911aa169c1a4833500c2060c50480db02be13a4851800700523022851c7670ec216bc1a4833d0496027c0518aa702b22f1405589b0a143172c2fb4be797da16e42d78be707f20f7412f50218ece1d842dc90210cb9427e0c580ed01162a2e3d1887b0f111ec63b187610ece2d743b28b5b0cee19e459d80cb154d0a163b187610ece2d74172855503121d5c2d785a7060a0a140a187b10f721dec3bb87bb112a05c439185710dda15045a94285860a1d843b2876716b60a743b18b5d05ca15543ab85af0b4e03ec5a985410dda3e54391828511161f7644d87dc8f0f00d43b3876111aa1e1c0038349068616d407a80a90ec61d843b38b5d0eca2d6c3ab85af0b4e0cd404e80a1017e02f405d817f16762a9c34e89b11412153c33b82df16da424c60a87b901f61ddc5a98895143b14fc37687228f0f0d241a185b501ea02a43b187610ece2d742d38335004e060c50487870fcb26c43e6c04b0092287412f4787830e009c01a87630ec21d9c5ae876516b61d5c1a383350aaa0b9484987b30ee21f343f2878714d6427c51482a704520cac184830505fe2a2c2748ae5043206c412481c503322a9a84fc7610ece006c00a8afd120e08ac84f47878ec61d843b38b5d0aaa061c01a90930f661dc43c38027068e0cf419a8045009a241c12f84430116089c1178a8b145208640e781f6a13f111c0c487870115405e80b8142a13b20dc3d3509b805e001a84cc7670ec2085432c50979922328c2038cb6a12b0274828509385ca0512848c0a108e9423e15186dca11b42244164ab38b5e0d2419e8ab301a11dd63ba878aa113226c3dd50858b6a169c05084da823f047c003508381da223c0a2486d910a21b2834c25f149e41a450850818866411a834c7650ec609f4833c5d10d352a6e014904486f30de41ae4a4f8ece1d8c3b08a4f15362d7258cc7650ec609cc34d4b158ba206b2577cc8907ba32a2355c6ab16912b263b287630ec22d7c3558b4c871b1d8c3b085a7066a0d240c18a0d0eca2d7c3ab85b90b6a0ed45d88c8319222fcc57f816d071a167c36e901910612a6e3118a70949f1d9c3b0861f143b189453549ef8eca1d8c06180c10d39266606d86ab17f924d61d7836c91f70d7c834819c91931d9c3b281db0bf11de63bc878e8fb7057c5d8425f84be2844842425f8ec21d8c58d8767162a42043b2876116321d9c58a825f143a176c63287650fb6069c3b3825f0bf11f6e3b2876116321d9c58a825f143a176c3b18b1b153606b433c85d10b9a32e212fc7610eca2c643b18b1b0ece2c5412f8aef0bb2188452781a103462a6c33c90670eca1d8c34d425f8ec21d8c58d8767162a420c3b0801b126a006447d876516321d8c58d867904bd0986053800684bf1d943b08b1905461d8c58d82df2072065c2d78349067a098405480ab1332056401488c90ee21f6c12f48c98eca1d8458c82a30ec62c6c16f8767162a08cc0c688c90eae1f941959043000e2b2408482ff13dd09863b28761163213dc151876316360b7c3b38b15089208cc0c69039006a065c3ab85a706920cd413087db0ee21e1c3d087e5010e03a4195806102d6060c4f7508789ee03b2842c7610ece2c543b190811635420e54d81a121031884527507d8b9a1d9c3b281d10bf140e619e83470ec21d9c58a8763163618840fd8a4e9f631fc41af483b907616fa55ec5bf1f620ef255dc35b20d2066a558c0ed111f1ecc44787a0955f1dd442d4aad808a001a549c347067a001c50881a1004201140fd4a11868e0cf40fb497b8ece1d942fc801b0bed24c63b387651972309c47bc1e30bfd23063b287610d81210636e839710fa206e42e880289d31d9c3b18761157e2aec40d87610ece2aec3b18abf09d2420a351c0a9096513a63b08765157a210449882a9031613a455684f30ece2aec22288c1006a0154029897b11ee08cc83e87870f121e2c3b887730eea1ecc3d187e910661a8c07548c18ec21d9455e8763157e230433c8a93108224c41548767157613a455685d909e611142dc85af068e0cf420081ff06aa065c0d083971422201c11881c9146f1de43ea48c18ec21d9455e884112620aa43b38abb09d22ab42ec84f3088a1d8c55f87570b7216bc36e861f10fa2abc3ba8803072e28dc1aa8400908323043b0876715761d9455e84e9155a17642798763157e1d5c1a3833d156242044e880a901960324549897b05be0a8c36e884110ee07fc3b881972071420646087610eca2af43b18abf0cf22a4c06589d095631d843b38abb0ec6206c55f4a37806a1d843b38abb0eca2af42748aad0bb2)) (q (ReplayFast.packedGroup 6 0xd3c1e59061079927960a087630ec2188401b89b293630d3c1cf836c9333110c2dc898d8b5e100249cc5cf21651e1e3b1876115921e1c5a647b9906e1ee2483c39f00451e1e0708bfc879b0cf419a83cd05a20d3c2dc85af0f0e223c30983fc911f16e42d7888f0b8d1e1e2218fad0f0d23562e785c68f431e844d6898d01fe256a3d0c7a113ca03ec5704891868e0cf42e881fe911f173c20047e5869e171a355cb8d182204cc5e843cd879a16bc19e83cb069e1d8c3b085b9068e3eb40fa87e50e1a184c35547e59fda001a1e6c5af067a0d240ad87610b4e0cd44478c09079a2b843f2898c879b0cf41a38fad03ea16bc1a4815b02821d8c3b083cd16ae188453243cd8ec61d8407e83cd1365223e3b187610e1d222e1b084008fcb03ec0bf89e4879b1bcc63c43cb868e0cf40fd83cd07951dde1a180f5003d0f3601787e487971dec1a383350eee1f9422183cb078e0f347f2821f0b5e0cf41a4815b02821d8c3b0888b13662236310896a91170d2482285b9068e026c0a087630ec2222c310890b15222ccc01b806716e5222e0a0876114aa28cc4e08a650c6e03ec60947e58b7216bc35547b1873e00823d0c0fd01f2280a3c3c347067a07fa3bbc347067a07ea0b8c39f003d050619e81710b5e0d243b08767028226c40ad905b11aa1dc63bd8006828305040b885b90b5e1e1c1fe903889d330341f18b7487cf07ec22143c38b6a169c1c184da8283050401880a30f4105065f287670ec61d842d38349066a05fc50483c316a603ec1f3893901b613a40a080ab154e1dc460c86130e151dc63b187610ece2d74379824915c905063b087650ece2d6c15484f70ec62d74172855503122ac40a043e78ec21d9c19a85a7069205fc50480fb02e216e42da85af068603d43d88c1520d210042e78b1887871d8c3b0876716ba0b942aa818902e216e42da85af06920d0c1e183e7127203d405487b1028230543dc90690eee2254445840087cf0f0c3b08767066a169c5f2834902fe28243b18b5d0eca2d6c2d780dd16921dc41f38b3b08d614fc309870c87cf1d943b1847b07cd1dc63b087670eca2d6c1e1876316ba1dc459d83e78cee02b460a8bc504e61a721e1c7610ece0cd42d38be5069205fc504833d02c603e457283e716761f9449c80ad07851f963b3876107ce2cec19a85a717ca0d240bf8a0901f22b940b185b506860cf407a80a907870f0c37682d087cf1d843b383350b4e0d240bf8a0901f22b942da83430ee224e407a87610ece0cd42d38be5069205fc50480f915ca1dc449c815f0f620f9c01783cb20d22ee21f3c3e70f431d843b388d5000d1dc63b08767066a169c5f2834902fe28243b18b5d0eca2d6c3ab85b50b5e13dc15480dd01b62d24274846b09ba14fc35286ed091619e41248aa689170b942aa872320f21b621f3c7610ece0cd42d38be5069205fc50480f90fca2b921e1c7630ec21d9c5ae82e50aaa06240b8876516b61d5c33b84ef0e46223444888950ee21dcc3bb87a1105e208c3dc859f0916424c1f3903907862cb421e8439120e2bf400c8017145224e415380ec8fcb1d9c3b085b506920d0c127809f09d203d43f2488b85ca15543ab85af0b4e19d42e790b314391f9606d89388f0f05c41a3833d03f6293a1b7c5d306dd1dee2dc85af068e0cf401881fb0d570ff4221ca4f04bd0a162da8349068602fc07a41718ec61d843b38b5d0eca2d6c01a87871272062c27b82a9050a2a9c221888f08861d843b390af14121e1c49c818b11aa16bc1a4833d0d56056407b802920861f940038ae51116044417f877b16a61eec2b881708d57110c3b187610ece2d743b28b5b050a2a9c33c88d50d56001c4f78bfa8fcb1d8c3b0876716ba1d945ad8285154e19e416f88d50eae00a4821800715ca04445a9854b0de61c8a3e6c18b0aaa02ac84946ab8ec61d843b387cd16b9110e3b387610f0e24e48578a0901ba2d243b18b5d050a2a9c85188d50b6a169c3d984dd014e001c01380290fca04c405580cf178a057c5cb42858ec21d9c8578a0921461d945ad878712720aa427b80350ec62d7446a85b50b5e169c1a4833d08861ecc3558007005205644d8855505ca420c0568b3b050a037406d8b4909d21374235824916a61c3c57280fb20c90a163b08767067a110c2d7834911aa1e1c49c90a30f6626643558007005205644d8802b0cea42bc5048035050a13a41248bd901f22b92355c0a7049642ac35584e893331d843b390af14121e1c49c88d513322f5c003824b21522fea5ebc7610ece42bc504802700522ee460a815f17f5266685187b3088641d43b08767215e28243c389390ec62d7446a876516b616d42d78349067a19dc59d84ad014e001c014815913622f5c07c80fb15ca2d4c124846b09d226645a44bd798221b2c60b4a6b97ae2f523d9c7650ec23e0a221c7610eca1d9c5ad878712720aa427b818b006a1d8c5ae88d50152027c85a800701da1e843d187710ee61ecc3c4909313620124021804b14d6241c12f822b0886022a83ad0a30ec21d943b38b5b0f0e24e415484f7006a1d8c5ae88d506860cf42eb907d217209fc85380a9216a001c014802b20ea2cec06689b105ca420a83ac7630ec21d9c5ae876516b61d5c2d785a70cee41d460a8ca708be147429e8b52a173428c2e488c8a16f1e943e8c85d0fa1) (ReplayFast.packedGroup 6 0x121c4bd47db8b72169c1a383350fb521e609e87630ec21d945af85b50b5e0d0c19e827f09662aa433d8b3c890b1d8c3b08aff027a0d242d3833503062834558893b10f232e45d8848517e521e63b08763156224ec57f88d70ece1d942ff81db03c621e400f89ef000d21e63b187610b4e0cd41a48183141a04f4853809f155221e45648bdb090a2e7243cc13d0b6a169c5fd80a709b621e2564c7630ec2169c19a83490306283412e8bc3172e12160b6848493df16e41a3834901361d8c3b089ee95631d8c3b085a7066a0d240c18a0d0ece1d942da834301ea21042ff81db002a242c5d387630ec20d1c19a806304322a4243cc7650ec61d841a18335169a038c55f86bf052d21063b187610b4e0cd41a48183141a235c2dc8bb119222fcc0af8c11013a001c0188840890b061c3b187610eca2d7c27981410bb2111409e87570b6a16bc2d382a901ba2d3427086a50db621e443e887f10f6217441b883110061e9c2cf839701da12141aa8aa7815225ee2598b3c8fb710d411087da912308845484841994610bc2048b328fb71d8c3b08b3302822a4431b87630ec22ccc3b38a910cba019c5da46ab906e1e3225dc2330892021a0fac18302da283209ec13d0bae22440fa86750ec61d843b28b5f0ece1d5c1a485af067a12ec420815d136625ec49d82a909ee1b7443c887b0f121f6c0c481410ec61d841a3833d12160074119844903c61aaa4bdc13d112225ea420c13d11221d8c3b0884112f624ea420c035027a175c33a87630ec21d945af81410eae062c15484f70dba21e443d8789108241fc48548418eca04f425d88910ece1f6e00c85f88ee713845a6438d8eca0e32355c08b006e07fc53844bb8eca04f4448838d8ece17da09ec33d03ea16bc1a4813d02ba056401487630ec2235c830413d89761d843b189b3031207d433a876516be235c0a087570b7216d42d78343066a210415484f7027a17642ed8aff14560ed400c83cb121600d41198449213e022c05687850f1a1e2c59e889b106e217425587d710fe1e9436c80eb0d4a029c0038a9b141a037406d8b4d157e3df414b81b5166606c45488065061218dc103413d8ec61d843b28b5f108213dc15484bb136606240fa867511ae1d5c1a485a7066a2f443b986dd015a21fc59e88370f4e03ac09e838b000e0294237817f18222d5c07d8a0c87171d8c3b08a9b0052009c50687db182104f63b187610eca2d7c42082a91366062433a81f509761dcc6418bd111ae16e42da83cb0d562e341da8c91014a04f457f838b20a20e32504c3eb08022c6a4f7c045008e266453848418ec61d840fa86d7869216d41a186d68ee71d8c3b085b50b5e12ac3b98b3c89771d843b181f50cea1d945af81410eae0d242da834306aa12ec57f884105521b5e07a893a89771d843b189b30ec61d843b28b5f0976130e15382a91456006c49d44bb873e24e40fa86750ec61d843b28b5f02821d5c2da85a70dae24ec27b84bb0bb628ac00c890b0466112450486d90d4a13645a684c316360d8459e80ad179e27bc5e544c38312154c01c808b0f1e1e2c3f7885d10721e942cf84c301d528260a0844904661d8c3b0876516be13dc0c4887910fe21ec41b87890f4e022c0768039015a2c6c1b08b3c89771d8c3b0876516be1b5c49d84f7073e24e40c481f50cea05043ab85b50b4e2f4465686dd015a21e443f8b3d10f620dc1b088310f4e2c6c07584410aa612ec26d8b4c8daf0e7c49c8189112219d43b187610eca2d7c0a08757002e006c4858a2b046611242ed8cad192227bc36b88790d3221ec1b08789163600e404549ef8ec61d842da85a70d4a12f426c8b4c908311142ec84f3108122463b187610ba222445088a7091231d843b18891141207d446b83490b5e0cf44f78a2982b22876014905693df22442e885c903d2173c2dc85af13320fe401580570ec61d844d989ef0d2e2aa40fa876516be050450e8aff0bb2308c5e88199015628ac00a893a943b17442e487630ec21d945af8141003227bc51586970bb62aa40cc8c2293331d8c3b081410c462c6a448c5cf112226624f7ca090ec61d9405385c90b9e1d845af88d7028216e42da800713de28243b1876111ae07d41a187650d3a029c23b85cf0b820d242da85af0b4e0f2c0158a9b005203d45f38a0d0a8224ec06d870d04922afa504c5c90b9e07d43b187610eca2d7c0a085b90b6a16bc2558b3d0ee617642ed8aff14560ed400d80191276242c119814108921d8c3b0876516be0aa427781f511ae0d242d7833d079600d484f80ad13660564447c02920c11dce5e88c8308fe32b20fac7630ec21d945af88d7028216e42da85af20d207d43b98b190b82173c2e4888f07f20ed40158aff000e176405090851922280e6568bf3097e2d324f7c3b50f0f2bfc2ec8c648d8b2afc362878683eb27bc83485b90b5e07d4253840083eb27bc3b28763068e0cf434e827d03e927be83487630ec2235c0268ff2911b17242e3482380ca28323b9d069079600d44f7802b00961dcc446882318c9223683487670eca16e42d785c90bee0e741fc48238ec61d843b28b5f20d205042dc85af0bb22bfc1cf83f88ee705043b0888d20d202a433a81410eca1d842dc85af0312155417281450f6a18843b983f914de208c1aa84a7201e296a4f7c34f1fe50f3601490ac8797))) (q (q (ReplayFast.packedGroup 6 0x7be3b2876702161d8c3b088d707060e142ff814115fe11145af84f306e617641ca8805106e217c3f5887f03ea028426a87630ec2169c19a8349030628340c380810eca2d7c46b81410eae0d0c0ed800714220a5c5388abf045a0a74182832b149e07bc17081eb163626cc0258b7683eb02043b187610eca2d7c46b81410eae16e42da85a709ba1a9436d8329013e19940038a11149e18bc58d83c7086502c65dc8bb10d962ef2040c0810152065c3b187610eca2d7c0a080b1156207d400c8017145624ec2ed82a70876062c27b90b701d907d6058810b073e165c558808101521d8c3b0876516be050448581f50bb628ac00d893b055213dc84f80350ec61d8446b85b90b5e154c20089b300722c6a0fac7610ec6242c0c680b102160e7c2cb8ab1010202a40cb876516be05043ab81f50c5e199442d886110ba1fbc3d287d5087628ac00d893b0552421a21dc2a7039107d608580b1074e0d1c19a81f5039e087c0dc41f5996e2ec43b18761068e0cd421d8c3a8163065c0858373027a1d8c3b0876516be05043ab8347066a2bfc22285d909e60e544988805106e217c0588bb103ea242c0108233039e199461d862f0877080c44841f581621d8c3b08aff0102235c1a485b9068e026c21d81f50ba60dbc1b6804700a63f440d741f582821d8c3b0876516be176409e85b50b5e320c25481f5167910ee05881410ec61d843b28b5f15fe176404088d70142001c1c58bf283eb05043b187610eca2d7c2ec88d706ae11f458d8cad008e3ee2058c7670eca23da040c197021604f43b187610eca2d7c46b81410ece0d242dc85b50b5e0d1c040890b013602c457f85d9126207d447b859883eb174c1b7836d095a011c13040b1827a1d8c3b0876516be05041cf83a70032166451585db19710206085813d0ec61d843b28b5f02820d242da85af067a07d40ae89b301020e7c1d384b30b322cf465c8bd5172202c42ed8037155228ac0d08a7081030d2404085b50eed07d60a084490466063408583730ec61d843b28b5f006a022c3c7878b0fde217441c88070f4a07d457f85d909e60e520fac10b027a1d8c3b0876516be05043ab83490b6a16bc2d38335073e0e9c2598b3d09de10ec2cc8bb91972321c2ed84831456167c00d893b055207d407545998ec61d843b28b5f027a16d42d784b3167a10ec240897b1902320c3658f9d191110ee5ea8bc914d611f47ce8bce827f13dc2248233031a176404583970f1e1fbc403410b8ec61d843b28b5f11ae05041a485b90b6a16bc2d3833d066a10ec2eb85d90bb62bfc5158ab1076a006c00c893b1216062c15484f70892042c045909f0f1a1e3c3c580a9106e1fbc42e87eb10721e940758183141a03745a684db027e28a4054813d0ec61d841a1833d136602b40558b3d15520d8413f81a100bd04fe3b187610b4e0cd41a48183141a02a43ab85af067a2dcc0ae816b02da26cc195813f0b3d042e3b0876302821d945af843b0bb22bfc2ed8a2b0032242c00d893b0b7216d42eb83b5069216bc19e803502161664054815d136600dc0558a7103422aa22ccc0350ec61d843b28b5f027a235c2a989b313ca00e45388b1b03420d845548599167a19ec5ea4553869216bc19e905b0ee2056a085c03502821d843b1876516be10ec2ec8aff0bb628ac00c890b0892006c49d84f70552062c2dc85b50bae0ed4558813d11ae0d242d785a7068e0d0c19e81e7090a03b43d1887b0f12022426185530b32429c00380d11566056c217810b10462cca2ccc0d320b6035a2a9c0350ec61d841a3833d06c21dca261c13d0ec61d843b28b5f0f6629aa242c13d0ec61d841a485af06860cf4054815d04fe26cc0558aa888771d8c3b0876516be12142618485156210ec1d785970ec21d8c2a9890b031a166441b878d0112022c42088610fde1f5442d885d10fa1e9c3b28b5f0eae1f6c515801b03c624ec27b80ed0dba02a443c4841806a05043b187610eae16e42d7866513de282463e47db806a1d8c3b085b90b5e0d1c19e81c9032e10043b9c1ff163600ec53845998ec21d8c2a9890b090a10ec1d7859715621d945af81410eae1f4c42f86650c5e1f6c0d881db14560a9c0e34553890a10ec1d78ab1027a1d8c3b0876516be235c1a485b9068e026c00c8017006a28ac49d82a7031613dc3b98553167a2664538804f008a26cc00380ad0b3203b416e87a7155220dc85387d3032e07222a9c7610ec61dcc58d876516be13dc01a813d11ae16d42d784b3095202a40508007008601144d98a710aa60b8484147738ec61d843b28b5f09ee00d409e88d70b6a16bc023805300a2001c53889b305c2166459e84b3014212a22ccc0ad0aa2420a2cbc13d0ec61d843b28b5f02820d242dc85b50b5e0d1c2cc8597089211044858b1b0136006400b805300a200d4515893b14e226cc15382e1210602b4553443b890a2ac40a087630ec21d5c1a485b90b6a169c1a38bb1076a32444f787730cca112421d844112162ccc58d809b07e210ba3b9c7630ec2216c42e8773108224ea564cbd104fe09745544841869216d41a1884101e91dce3d2887d16d632443b187610eca2d7c3ab85b50b4e0aa427b86db01d61a942628772956305043b18761046208cc5158019121527be3b187610b72169c317840d086a2cca4bdc13d0ec61d842da85af06aa) (ReplayFast.packedGroup 6 0x16a1c3c34f08520e1a56cc08d00f12b5e0468076959312f442ac51b078210de8028468886316fc7c38854844710dc2d28430843b08741988222958f00245e04ac587ba3eca498c5af0b720fe45d68bab07ba1e1a44dc60912611f5e44d87d6957f12d449d4ab3802200345cd4ab18eca1d842da85a71f152aa63058faa945728ac2038bac954f1c5c65c4a719926325c6488c9b14e21ccc0a045398ec61d8429c4a919fa209fa53fc5b90b6a0d941da4a7d98a231941c78c4894e3198c6494a6b8d961aca49ac767126a29ac2ef85db15e129ae3b38765165217745794a3d8ec61d84299870a90e3215c438488990ae2222516ca2d198524d63b38765126914e629c870a945728f45158c92949f317c25e8c50948b1c5c0404a3d881610346464a2d992612f46574a2b88123292514c60b1f2d1f062df905d0f812896512907b181d289628f851b181928862d785a70a82029429d4a178ece1d8c0a08b510de22b6a506c50d08d128263b1876116462c943778b1e91fb1d8c3b088fd11222b643778ad6940721bc42a48878c121ccc44346fd8e661bf2401c61f04bd110e654873308851eee2d785a70a821d9c3b18ca50f76200c3c549f7871206fc2ff49f38c1a14841e048fd8ec61d8447e8ad2910f1bf43b5c76b110d279628f893a938b1d9c3b28af7169e177c512498d931a279464b498d938a26324f7cb3114fe18d459449e5991e13045f549c5897a13145f748d78ece1d943b188d693670d1c1a1833d066a26660098c30931b32cc25f8bfc92f732440088bf292773f242344935943e28842ec8a1692631ccc3204853910a214a485ccc9196624e464448fd96821bc45a14845908a16fa47bc7670eca1d8c312862311af2d6451385df15f5224637a86f3010121e67c28c3090b70f746054859945e18cc51648418dde28f2411cac50c422b1a403c3d9157920161c7835a90070f8c5c747db94721bd452347d594761bc4531463987c62e5231bc6390c6e05023ddcc130a42331a3d3c1cf187d1e8e0328067138d1e3e3b3876113ee27cc31a89c48f1b14843068fa48f172c3c5868621148d1e1e12f87670ec62c043bdc633148a1884581477795361d9c3b18a7d13e62cac03188fd008e0114580862514a11dce3658c6e8ee3062405682a501d91b5e34885c68d8b08fc04d46658c1618fc1de863d901e21622ccc5810ea9165e31e85db0d61154e07780d28987114c2ac85bc890b1d7c332448388b6026a237c763056e1a2c373415d83220572222c23f03f51106053847887cf172c49a438d855e04f21c5c5a10b4a0ff21a4c4fb0b0a11342de425b8b3e42340ba411d823a001a116c3530142126c23b41ef80560f4209ec4ff01e90206116813d0102009c3b1876111ae3fca09ec081004e01843b1876111ae05041a485af067a0234003890b027a06341198449011226cc3c2815920864294088889b01ee2b9c5068b570f760bfc2b88172827b07bc09e87630ec216d42d784b3167a096c05686d684b71d8c3b0813d0b6a07bc2d784b3167a2f545e4847d014e2f3a116c347067a0f9c2dc898d03df07bc1d781ef0b960e320f7c08100c21d8c3b0876516be235c0a083490b5e0cf4116825b167a13bc0f785d90bb62bfc515801900362ac4003890b12760634224808905521e2c42e87a501da02a405689b3014605620f7c22d03de1d8c3b088d719220e2c5e88441000d0e2e3b0876304b62cf409e8cb9045a235c24082611959096e0f7825b071608b43b1876111ae001a1c5cc910ec61d841c58bd1088302848428a02871704f42da85af0152029c256425b845a0204030813d0ec61d843b28b5f11ae05042da85af0bb2176c57f8a2b06c20064558801b1636001c485893b0882063415484f701121e3c3c587ef10ba20e43d280ed015212b4236846f169a2d5c2a49048845b020403087630ec21d945af8141069216bc19e8027005a056c4d9818918ca17642ed8aff14560064558801b121624ec22482a909ee02243c5885d0f4a03b405680ab090a2cf455483610342110a0fac3fd06d507be1cf81410ec61d843b2878716bd042e3b38765073a4282040cba7021607bc1d381ef0102042c09e87630ec21d945af81410b6a16bc1a38343067a08b413f81f51552176c51581e7073e006c26184b3127602bc59e422d83de020408587630ec21d945af81410692169c19a822d0bb628ac00c801b121624ec0c18a0d00c601945488b331efe0dfc362422d82161d8c3b083490b4e0cd40c18bf3141a057c608809d20460e2c3bd41ef8102042c1b987630ec21d945af814115fe11142ec84f3072a200c42e87a503de2dac0fa80a9045a24ec15480ec845b1d843b1822d155202040a0876516be2bfc2ec81ef03ea2dac22284f302160dcc1ca880110f620c43ab83490b4e0cd406580c703062fcc59e89b3141a05b42a8859e845b05043b187610eca2d7c57f85d903de02040fa80a916d604f465c8c23088a13cc0858373072a200c42e87a5100a20dc3f588d70eae0d242dc85a7068e0cd4151867b04b603b459e893b017e001c0c18bf3071628340b5809b065608cc48541f5827a32e461187630ec20d0c19e8ac883df05043b1876115fe11143b28b5f09e6042c1b985d9072a201441b887f010204f43b3875706860cf42fb85cb03de09fc43c908f1551)) (q (ReplayFast.packedGroup 6 0xbc4069512d8ac60bac0ad512b8aae1502894c09f04de09524f6c23b0cdd265e4f680f9132d087610e821f046e06ea893c663212618aa5d5cba9175616f2892c537014a11da891c6cb0bc544862c384dca23f101c1de511d8b1610b25f9c38907092fc65f98bf106951e0e3c188109a9b027c6dd4cf599ea009c6a6511b8e4641dc81451198982119288bc6630bc21a9c31d50b587ba42d288ac47b0a1a11da889c5cd03c60e9c86e81ab0706090483e511184de42f2887c537014a11e2886c23d03f528761a98a1ca0a70d4c829510b85de08d41a55109a08e43061c184fb09b92e2e389870d0ab643025c4cb8b17120d2a883c6cb0bcd441634a8710a207078c2e681aa8d031b2c340510188fa36f287fc269182543f628280f4a1f7090433750f981462d7a87bc7210a961fb287ac409077943ce0078e28a1e3157c1fe50ef889e0e0a876c1d103713b5676a8740a1d7202c1df50e984e2094a5e2c51d1f1a16fc405881d1789439e59e8862a1cb12d482350e384ea06b213bc2771629438640490df9f3e2cea86ec5cd03c60e9c2fd50db88ca43661c490d7896a0e1286ac6c90d31434e0538256a1a3004470150cf9dea00447084b0f875e2c3a866cb770781432e23b8475099642a2864c4132071431e388870d06361662862c7130e160bb439750c383b6008a860c2f30e5d42fe15886e6a17b029c12a50bb842a3e6a599c9b1073e0f6459950b9873e0e0c20183bd07b20daa85bc059046a0bd40fb50b5877e143423b847b06bd0e861d083a5215211e423b84d1092616f2859c3dd211d1256050849508ed42462e79090a15f126458f836b08ee15f41d684e0a15702ac0764f5580263d52854c5250a5a16f2851c2b903cd42863149093909a20ea848c49706e1423e2df8b958ff23fc42018b94a11b023c02b508783b206e2842cf9f06b5420e307888ca0ff101c55e507d889e19ba83dd00508cd41e610a907583b606e2834c7310d69419630788d4a0bb198c2f2505b841a415e0ea81b8a09712042324bbd8a3a2ef2824c37108f6119a822c7830ff537fe0078dfea07b0e7c812503987320e0a815c39d0705406e1ec83e6a02b101c1be5011874e0e0a3dfc7bf0655403e1d38384a0130e741c24ea79d4e00446fc500788f630fa7ffc47b06e13fc61ee8abc9fdb17ec2fb82bb1fa313f43734fb9869a172c2e34fa19f420ef27cbc4b51f170e7c1c24e9380263a4a7c3c08d00413e0e2018f81873e0e0a7bfc281037e06ea648c1cf0351323e3658682987f2cb42df4c19839e06ea60ac1cf0371304e16482549823073c0d54c0f87ba302e28e8fa497fb100c55e4bef8ba606ba5f5c50b01a521de43b90770e452f9e10681cb03712f6e1398b3097b3113c5ec4b3396660e0a5ecc24520592f5e1ee847f06bd2f2e0df819a978b218c1e08b3d896a2cf25e1c51d07060e1420184b5177b0f048028862975b0e7c1b54b9d903a1f225cbc21503712e561c1838906b52e3e214838296ef100c1c14b7587b211ec1b54b7388fe220a5b5c1bf040206e25afc02916bb0d3400348d5869a23525adc6cb107a21b43594b5785d207ea5a9c83511452d361c4838296931c543308626968709c45984b418ba60dc259ec403208d2cee1ee835e9667100c1de4b31859e028c12a4b2d903a1192515cfc910c525a61be83bd07120f641b64885a00a0efa441cfd508c921ee1f183bc90df14741e0486584b2067a431c51d08d107d61a681f489171d6c245485d83123ffa42bc62f14551dc62788770909f062484948378eca25a2415c2b3200d1f863b290088dbb1d7436e46db8eba1b6a0a1c189028505160c481448e7f1d6439f47418eb21d0239dc7590e751cf63ac873c810706340414085831a021236cc75d0db1022e0c6808a810f063404340ed831603b2074c18b01d103ae0c580ea8e471d6c39147bf906e1efa3cdc7e10f351e0e3f087828f3320ac3cc478190561e023ecc85d0fb1209e43d8826900321ec400484990ae21923cbc8570f2d211e437884e8eff21bc3bf4843910a212241cc88310c520ce44188468b7f210c2df459f9072167a418c8330b3d20be418859e905b20bc2cf47eb905a167a195c7eb06551fa63f4832a964b0d347c74173830e05ca044c18d011105d60c381748b331d842cc46c5832a1b12241c195090511061a98440827b064c09e41ef86a207ba591c2e9206512ee0c684ba963f0d4c8484b1b869a40aa58cc19120952c3e1a6901095ff18dc7f84159832205621b6c34d06d9026e0ca809a82af06440ab4155832205520adc19102b50f4e1a883d28307063c0c1417f831e05fa338c7670ce119be3b3866e8cdb1d9c336466b8ece19aa1b5c34d06d50dc61a6837088eb0d4c23a447386a611ca57ec75f1f010da61a68368870b0d3c1c24383869e0e0a23bc35308ed11e61a98478879f0d441e743d786a20f5a07ac19301e90f461a883d087ab0d441ea472f8ec61cba375c7650dd51d563b087548dd31d9437446e78eca1b9a372c7650dc91b8e3b286e28303063c0c047538ec21d4a3a8c7610ea11d3e3b0874e8e5b1d8c396472b8ec61caa394c7630e510f9e1a683e6871b064c1c64af78aba40f2579c2f520292b9e1c485e08f9f21ec3e747ed8656167c80d87ec8fc71f8c19547ef86561fbc3f64ae5801e380a570c027011a) (q (ReplayFast.packedGroup 6 0x5ce2ec8389053a05cc41d884d0786189a0b9c29d071205cc1e1c3d906da0f0a39ac40719091c7665583dd19150f0e62c82e187ba312214ec60718b105ce7d280b1195617641c485b90b5e0a741fc902508f605cc65389391f6e453464f417388f61d943b086cb0cf232a436086bf096a05cc64f8fc908c505ce3b387630ec211ac0b9870e853b17641c485d70ece1d943b18b0d1f6e0db47e3913d18fe0e1425a829d193e3e742358699230632a214ec7650ec6118c8b4847b0e6902c61c487650ec61bb453081410c0a02c43778717053a0b841e1871d1f4a1cd634c8ca68e3b1d9c2dc85af07f220ec7cf8b0d02821d943b0847b231e1afc58486a706be32221e1d0250e3a0f0c7db8fc708f60d5449c8735096a118c7d28c9e8e6b05043b387650ec22cfc35386bf08ce242a38ec6ed0b5e169c29d893907873e9465342e18ece1d942dc85af0b4e2d3c5888a210a820ff45af83f8853b02c438b8a6107121d9c3b283d90c4a0a74533836d068e0cf40fb8fad0f790a760588a6102821bbc37685af0b4e0cf419a829d01ee15041688a16853b0e2453083d901620db43028141053a15dc1708141151e31fa170c5d7071229841ec80b106da050414e873515de0f0c38b87650ec616d42d783dd07d644f46538b87069e3e740148699215a12aa14ec38907b202c41b683c30e3a13cc21f871b0eae20b414e8ffd05c11c765b383dd16d10f0e42d8c0c85c31bb41c48a61028202c4377871b0e3a0b8438b85d70eca1d8c1e183dd227a329c34c918f07090f0e0a087670eca1d8c3b08c7f190e0f8c34c8143231e1afc4d286a715dd0b861ec8767134e0db40a183eb07c631fa14ec0b10e3613cc3ab843f106a0f6438b8a6102821bbc37683890ece16d42d785a7053a0b8429d836d15de1a9c26e8b3e85c30d4c05282e10226001a170c3d901621c5c53081410dde1bc437683890ece1d943b18a1706da2bbc3538ad5231e1a645688357190d0a7643f88a302821bb42d785a70d4a1b64191829d05461d0c31782e10a760d4c80f42e18ece285c55a817384922a82058c60514c2050437683890ece1d943b187610eae16bc2d38b5911a613cc058853b16a222442b78a2510762b8c07b884d0c4e18a41ec843f0a920db448286a505c226bc0868a0702e61afa170c18905c200f480b41738eae16e42d38187061a20d43f588a321121d0c0b9862f00c210cc1e149058ece1d8c2d381410eca2d642da8aef0d4e13745a347bd994e0f7464340b18ec61d9c53088d30b8e175c1c488d714de1bb42dc85af068e0cf419a861501622b8c16890630f7a28740fd83fd14d22ae458947bd81ee1d9c3b181410712169c19a83830852194c0c190311512281c482830b0af6111c03182270f7902c63b1876714c2234c2e386ed0c2a175c1c488d70eca2d6453786050b5e169c19a889110762d444268a210a82189c31483d903d22d541c28383231e10a43298699030640c453d80b1140e018c4824b558712235c55cca1d20a61d8c3b2876716b205042dc8347066a408404d8219120a06d401d8ab90d522e4a537c7630ece234c30286ed07121d943b085b90b6a16bc2d38f9d0d7e171c5378ae3112220ec5a8884d1442463c313902516720d5c89e8c7d07c63f8c89d8f91175529be3b287610d820d1c1a1833d066a0b443d9824903ce06bc50e81fa94c32d542ec86210e2e187c53786ef18de1bb43b285b90b5e169c1a3833d1f5a07dc5308a4b07f224e429d4a6f8eca1d841a3833d14de07dc7d68c6e97fb2ff41c146af8e661aba5aacc590bb21bb41c487650ec616e42d785a72332188c58b83f9204a466c29d8b550a36317a8cdc47b0b7216bc3b18765162e0fe43068939107620e433f8c6ea33318348cc9093a12618b28ccc3d907ba0db46245197907220ea8cac1a103ed464e7ca8c408f7b05cc04487750f79464612e819ca29b3f1c2334bc9a29a32042408bc8a31f16bc2d3846b0a7546363f88358a31742645d3918980122f928c3c28104b2094a8c2c70d0e160b3c29e51838d96329a8c0c431113545fe2da85a7014e1372831c33d066a418a8a4d14918d545f63b38761068e0cd410d82190846195a8bdc6cb0d5d45e630485bea0d741ac1ad5173883a45ca8bbc7670ec2106c32b51758712417a8b9cbb500122fda596cb2d228545c63d98c38a2df11f461f516d8b6a16bc23584a8a2d706fc0e081b9187145a623e8462a2cf4364231516587be2af2818c34f0b720d1c818809aa2c741dc41651618bee31928afc7f106b945768a886b4a2b7203c5994a87a1b2179a4f7ca870ece1d943b089ee986f2fb40078c36a2b3146c23451578a3624ea8aac6331511454e358915190e23eda8a7ccad08fa32e28a6c47d090e2f3a8a5ccb30e6632d27f7c34706860cf419a8fef1861452663c873318e5451e3058abca28b32fc3998cbaa28718c42df5141907a210c2f3513f805a05fa42cc7670ec22162092c125000d2a3e3778faa950f18dc3b387650ec22a1c3198a8ea27b328c646838f18fd44e664d8c8b071e32fa519c63314f1216689c8859146544ee1a38343067a0cd45c68b85071e2e0a89cc6370ece1d84528863514a91e9e00987a6a26f0e3c82f51358caa1d52899c2b10dd10ca60c68831105e1dd48588089065203b2898c09b0486008a897c15702b6) (ReplayFast.packedGroup 6 0x1b4e507862f076e1b4c2dc85a7085a198c2eb86030cea1d9c3b28763068e0cf45958b290cee19e458e8f8d153a29fc5018935204e069410081f70baa21641b386251601234e3038abc900f16e42d78347067a07ec1fe8b7f07c61e1c63544d9881631aa1baccc31f3a32ba061c7210fd902f63698c51017a2acc3b087670cba08544d940bd91a60dd405e860709b216e42d38403085e201c013834d0b5e0cf41b8836d011a016400380c30256414c0ac48d38da6274405e85b90b5e0ff446984030c0e25a455e48d38ece1d8432b860f11a625a61f18b7e91a73144469871718f1234e1a3833d03f61d8c1a18335149a269460889988da7274405e80b10b7216bc2d3842d0da60ff43d3cc51068e0cf40fd8c6b080e1b443c346d38b72169c21689d106ea02f40588a1718a20f641a3833d066a1b443698409176a009c0468f9b00f2016402d821b03ee073c46981ad01824292369c7650ec60d1c19e86d30c46187c5298b2f03ee176c3d38a228da7181c3b387650ec22ca43658cc31f1a20f440587fd0d7e12d44b446d187c20f6c30387670eca1d8c3ab8347067a198c203814116522cac36986d10c4a19e43908a51153a3e3441e81f70342280c3fe8a1f204e4054112830b0ae62d943f64a178ece285c6288fbf18d5285e62887670eca1d8c6358663080e2ca45958af10cee0d8458e4a158c0e41fa4e8c4d918dd0dd605885b90b5e0fe42da85d7076a136405e8c6f05c21d9c3b28763068e0cf45748aed15d6281c33c85db147e0dd454b44d9817a02c42eb87670eca1d8c2dc85b50b5e0d1c19e860709b227441fc8c49076a0f745748aeb147e176c0fb8a1503421a6a4e8c7650ec624e462f8ab10d32263480344d98bae1d943b185b90b6a169c4e883b512721a641b08ab109b2263450b86210c462c2a50bc7670eca1d8c3b086bf131a2d1c3128b0893a302f430380b1142e409449c84a713a206fc51285e5145b210c41e4a258c42317c62887630b6a169c5f284db097e2bd24e8c9d10045285e2dc85af07f231241ee8a078ece1d8c574862115d923f625e8c3e8ccb169c2da84d9145a23f46634375a32a285205ecc8d00222fb2058c7670ec216e42d38173016202f43078657085e42644d98c50817b05cc1a38335017a16e42d3842d18d627bc10f86030712175c3b387650b5e281c89e8c8d0cc64094594847b0cca3edc1ba83fd1f8e11945a28b2508da327a503ca07141f101c6284a078ece1d943318b28935f1d8c3b085af0b4e4612058c0b118f123de3038f8c82e70e24058817311ed24b630383bc91ef23dc655860717f923de1ec836d0e3905ce0b9860f1fca100c62c86071f1a3fc44058b3318910a763038bc282e705cc62c829d07120e0c20185bf1fe2456c642417398b205cc05e8389070a12d43318b77053a3e3441e8fb71016280c4218fc7204e178c10081bf03723e5461c886318060ef47f883e3189243e45bc429d8c0e180c6524173853a0e4405e838902e631ac0d9c34706860cf419a866316ee3e3441e8a03108621b41c290270bc612d410081bf0d6606e40d98c3087230d3c80041739f3a31ca05ec8f7017a0e440b980b107120a74496850d0ec61d843878c37135e3e741678f951806147461c49af9f2a310c7d686cb232524b6655838308062af4482c3d913621c7247bc39107120e0c05885d9017a175c1a3834303ce177c3b3833d03ee283c63c89a507220e242dc85af0b4e241421988f714320fe404687b0920b1d9c3b08347066a10a430782190cb11cd61a3833d22fe092400381af0ca7009c0fd40bd817a0e242ec8391069e0e1439a838302e613cc05887670ec216e42d38653003e24b40468433120a1962496c33d068e07dc0a0856f0ece1d8c3ab85b90b5e0ff44d2809b14d228bc4968a4900da152c185818b087e001c41a917f11461a9439f4653817a0e241c8834f070616e42d3801f00e210cc32985c6817b0e241c8834f070a0e0c05e81bd0f6645fc00380730b8d269660e81ed16fd02f61c48391070a05cc28680bd0eca1d8c34d87b30ee71dcc63949058c1e31e242dc5af067a009c016815a80e716e42d3865300e610ca05ec38d0b6a169c06580bd08ee1ecc26e47358f7a073c0d581ad03762a4c05e838c872305cc28687650ec61d841c8885b0e1e1b0439a82490d351cd63b083910eca1afc2da85a709b605cc28689050e6a242e0538476920b32540088bfa8e6b0e443b087650d7e11b462885b90b4e216c3b0876302e61434385860f085a18042ef85d907120e3c62c87670ec60d1c19e89050e6a0ee45958a1f0cf2189454e919514a11cd63b38b0106da1cd2482c5b90b5e0f641fe83f9001a41fc469cb251769216e1c885d701620e243b287610b7216bc655913919360a741a6902508f60db41ec83fd10b6171c35f846d001a3e445e0485b993632d47db8abd1f8e0dd423243918bb2050405883890bae0e4489c8ccf053a409436586a708f63edc6658fc71272119465a43918ec605cc28687610e1631442ec81410b8a183c1c886a70d9616e42d3842d0bae1d9c2da8a7d18b231ac637840712721364590466587120db489e43918b72169c21685d9028205cc2b784f301621d9c3b1875716de32a464b8cc31f820e447f48b2b07b2152c33288350616228c39f47bd839e008a1e1c3cd0955))))) (q (q (q (ReplayFast.packedGroup 6 0x100c49a860307060e243f8835b18910f961d385fe83d7406441741c398d6100c49a822904421d9c3b18b69183e200c04086330aee289c1c18389073e31fc0e183a71945070e3b387630b7208842d783f916260f941f4876516b20a9c30185d7038617540f5847b0d2e0d7455287f50332211c31441eb8cea1d8c3b2876716b202043ab8b390d3a13bc12c88350b3e21fc36c873920de07ac3f74803880624d47c08c6b044216e42d783f9143618cc4014a1b844208a460f8c7f18d6180c3b387651436329c2ea85ff0712417c312884510761dbc7cf819f0cfa0d7250dcc6b044231fc2dc85af07f2100c30187670eca17246518a1b0c4a286650c8b110bbe417a50dc22118fe08a460f893518d6180c3b28763107641bc7cf82590d3a11ec5a6835c926b08846358935141f283c62c493584520cf41a381f7044216e42d3842d18d61d9c3b185af126a294c59586630c46286c581493584520cf41a381f7044216e42d3842d18d616bc50f86250f0e0fe41b185cb126a319250fc229067a0d1c0fb82210b72169c2168c6b0ece16bc52886630c3e1e1c50dc3f90b963192357d1510d5d08a6114887984423162114c5b9044216bc61985cd0ba2174c63585c10ece1d943b18761045232e464183dd04be18fc2028cbb0e6632fc385884116262c443b686a722da2c22420c7610ec61704385850d0c0618cc41fcfa3077518fe2dc82210b5e30cc12f85cd0c061d9c2d3842d212e0ef4580880f228510163b087650d7e12d42dc82210b5e30cc12f85d30b9a320c2e887670b6a3e742548cad229e2cb4582422984520b8e1ee85d3189108a633181410b7208842d78c330b9a17442e986030ece1d943b087570b6a18fc5888a19054e177c57483b5107e2db44208b0509de153c1148cc90db21afc43f8f7d160215dc202883484530a9c3998739224e0b8c114911a9083321c23d918c907f1d9c3b28b110b6a16bc365876d0cee12a441d8f9d1f3e0d64644476d8ece1d945888677160918fe3b387650ec62c4c50d85db162d14e65038a3e844317043b38761044245dc32b842315663142110c22118d50f0e2ee819a844321e462f83c30c06170411086630c7e3e34423862707b214e43b685d1107d1db62e08603078618fc11086631f1a211c31383d90a7221e43b6883f934a00ac1ea850d11211db63b187670b6a16bc2e984a91fc22ce229cc5390dda18bc50f463f8a720884376862f143e198c0a086ef0c062242110c53918ca1724511853901021ccc2d78c650b9216d443c85cb09520f0c30187670ec608846648c8908fa2ce441d86231449088643c8ab118ca17241108bfb0f66003c51e42218b821ecc31f822122fa1ab604087670ec645545404221878607a431f85af0b9216d443c85cb095218bc2e18763068e0cd420e8221150a29ec5e483c71fe518fe57f841d1fdd0f0e29c863f13ee1db429c88790c7e050433180810e2e1ab44fb825f0ec21d941e186bf096a170c2dc85af0b961724643840116e600ac7f98bd48d5b32b42e48cb08c7f21e429c8841107e1bb430185c10b5e169c5268cad0cc618ac31483d90e2e1ab4658853f0ba200c461083d308063e3441d8a031f6a18fc0cd820122d5293643c8539108220fc37686030b8216d42d785a7068e0d0c19e83350b9617242e684a9190232c461087170c5a20ec1ec83eb1f6a1ab45c4904f033e14fc5e78259028e027406a483f908e20fa51ecc3b0b923102420c3c3108214e430188910dde424a448c7610eca2afc35f48418a721d843b283c30d7e12d430185c107b21ab4286893a8d5b1bb43b18347067a0cd41ea803100560b440fd87d5112221021e1c5390dda21e42e08763068e0cf419a86ad07b227dc399914b07860f54018802b05a2305c0fd851f0fa90f0e37686ad13ee452c39986030ec616d42d785a7068e0cf429f83c319921c5c51e85cb0b9a3224254847d03ee296251ec6031976198c85043c38b861d943b185b50b5e173c2e88c8918520fac8378b9304b20f0c34e49f78282187c04046ad8c061d9c3b286ad0e66020438b876d0b9617242e68c87184e20ec7da8f9f033627dc1ad476d8282198c30187650ec61db42e785d11906308c41d8fb51f3e067c1af825908f61a723b6c1410102198c55346ad8c0620ec893884d197618b42e48717199114e63b087630b8214e43858c788a7314e451e850d10f217043b187610b5e169c29f870d18be180c63986ad0b9231943318141107a3edc4218fc708d212d45268a4e8d5b180c3b686030ece1d943b18c6f18ca198c365814116b220f47db8fcd10863f1c55191230bc211a412486ad156d1db62e5876c949b0e143538ae68a7328f4286860310f214e465a8ccf1f6e3f1c23484c1180128f6286860310f21d943b086bf096a28f449d8cb4947b1d943b086bf10f217042da85a7066a3e5429c84db02fe1ecc8be8bdf00122e8420e8a2f805e01fa29cc5c10a7126ce260893a90f3170451e89b30c5e21e2511c71718dd26ce8c48a23149a28bc4d98a2308462e9a526cbf708462e6a522c9db139a038448f4a2f944617048bb9172944b3e7c1af4a238b823f9451e8879868e0d0c19e8335143e3e743d98878943f31ac8a489d10282285e2e4866318c9274663c9149148a31ba4d9c0111925266601583f107a525a600e85ed003d) (ReplayFast.packedGroup 6 0x11ec1ee918c89e702f41dd8f9d18ca048c0588c590c1a1c5c63986cb107a3edc42188490bce1a040df8259035a1d943b18347067a07dc60e819914d9110e4d88aee877731643068c5f0a3602f462c81231f9611ec1dd83d907ba0dc462443bb9f1a202c7db8fc708860eea238c81d0782110e2018fcf208d10c625a8feb208d02f67c28123017a25ec218833506860cf41a38c308863048c464440582460e421f2c431204d0f2e56f80f913550b8e0508ff882471704091834706860cf419a8f95231630c2153c0fb137508863b387630f15070e4268808834b0d1c1a1833d066a0f8c1ee8b828247069409181cf068e0d0c19e83351f2a30c20d2c1a5024617b40e182210b821d8c3b085b90b6a16bc2d3834706860cf419a81e70032006c0fb82e3085a0ed453f82a7134a2b8402d805f2082087c0008159037a034c12487b30e1a42bc26d898d14e2150463c866510ae2822153c1a504420cf41a381f703860f2c57082a718d50f2e2da85b9034a048c2f682e3076a173c11085a7085a0cf41a381f70686079c0e183890eca1d841e58859036a1b041e585b90b4e10b419e834703ee1d9c3b283e5080a328c6538ca90cc61b2c533440587c62e345c886d117090f2e2dc85a7085a329465b87a719810b8e19e834703ee06940918019038608842e18c6b05c641044d282a7072700b483042e3844231640d287610ec61704171870b0a1a0e7c63586031f4d0b8e1a381a502460d0c2f681e70f6616bc2d382210a820cf409181a50bda0d1c1cf85d503ee00640e18389037e16e42da82e315c2017c2198159208e08b426e42e38b5e169c2a08335067a0b441a381f7068626941e587bb05c60e4c6458639157630aa1c9c73315de1f6a171c4431955069611081a518b10a9e2dc85a7068e0cd4219821f10b1069663581a50b9a0cf41a381f70b7208842d785cb07f217241c983dd07ca0e0c63783dd0b9a0cf41a381f70b7208842d785cb07f2181c15385b90442169c21985af0b960fe412f85cd067a0d1c0fb89a5004e0b8c31a862114f601c402d43e58b72169c2168a0f0f0d0e4e0d285cb18910b8e2dc82210b5e172c1fc85cd0b92170c3b3876306860cf41f28b1315221db2170cfb503390a9e12f8767149218cc55e41a5834a17442e782e1184a0a9c64242e185c6198c17042e3834a17442e78c23054e320a170c1a50ba216e411085af0b9e0fe450882e105c50a9e0d287650ec60a9c34e82590c0e048c0df87c103390a9e63581a50b9e1744508847b07ba16e411085af07f20a9c171c34704421d9c2dc85a7066a29244d28ae10866087c3c3863714f10a9e2dc82210b5e06942e783f907ba097c30386331f422cea0d2c123044216e42d782a70ba630cc0d282e3196e32e464183dd0c7e097c1f284050a750b8e09182a7034a16e411085af1866068c2e9839305c632141ee83e508e2176429c44718eca1d8c58b862114950b8e1c98123054e06942dc82210b5e30cc33182e307cb1d9c3b2876316262c4433c8a98872716e411085af054e30cc2e986070ece1d8c6608c870cc60f740a091271626281c53e83831006100c44842a7983a31ac09181bf0c0e20ec7da82a718de46444d2839307ca1b4c5e843e5844216e42da85a706860e0c219808d01ea007a1c9c6070b7e203c2ea85c3079a31bc6328c090da642e45e1849918bd0a9e303883b1f6a2f2c09142298a3a119a091c7670eca31ac0918663045217fc6324229824631ac3318935074e31920e1c2210b7216bc0d9c36307f1048e0d981c3126a0dcc11482210ece1d943b187610b7216bc2d38b591656289c21982a700c2048c35286bf06fe17fc57d88d709e6328c36d887d10360e4c58983f90b9e0f921c9c43f07ba0e4a091c5b90442169c3b187670366070c59584330eca2d640408935045231ac2d781230b9e17241fc8b1315de1a9c5a388791efa0f7446b8c828247018411087670ec60d1c19e83e5162611c4091803507c607fc60f81ed14d111c63b187650ece2d6404082210baa2bbc2ff86a706fe2d1a091c39f0b9602042e087630ec2235c1c28b8d228a2c94091870a87cb08843b387630b7216bc1fe83f906c60d9c01a85cb11ae19ec59c41b3926a08a43b38765036611c41f285d48a7721048a2447198d6285c238887903861a5c63544718282172443c85b9044216bc0d983f9038624d463586030ece1d9423891450e3a088430187330dde2bbc41f4471828217242dc82210b5e0fe43b385a71f3a14ec2388c83197e0f743778b0c88e316bc11085a71f3a14ec3b087650d7e05042dc83f90c061d9c23886ef0e3b322c38e8a1888e31d9c593837f138906ce49a822118d6180c2e585cf08e2328c653871719561ce465486cb073e06ca39cc5c104423e744d7447188e205042e781c3126a31ac39c880311231a5c66548038c061ccc3778cc91f3a2244658473998d6070c38b8c790d2f1d843b185c10e16143455444718b9e172c0e1822118d6180c2e087630ec2198c30f8ca319721c5c65f870b0a1a20fa0e1c1c308063e0449a4123844217043b187610b5e169c2388a210a7a048c386467b8ec61d943b38b59176232e45c68b250cf6429c55241c38d2e16e411085af07f231ac0e1840b045216d42d3834706860cf419a83dd07c62eac5c18027011a284402d469798d6)) (q (ReplayFast.packedGroup 6 0x44c65b416d8c0e18cc7f8410f84be1d9c3b28b1107123164303835b0fea1fe44059143077a100c7f38c6a809711f444140498096031405380a30091042e41e884320b901ce1008ad6809301240258073027e02f409187650ec61d842dc85b50b5e169c089853d0e1e093c12688c10d36137462f816d208e043c0de807100b20fe4085877318c905b605e85a70b6a1374823840318b2181c7ca816d180505164c989e901f22b0a039c04b018a01440518347067a07ec2dc85af07fa31642d3853d02de0882028c0bd069e0982025c0bd00a20514024804b027e01cc0168123072216e42d38433174e316426c880680e70d1c19e81fb0b7216bc1fe87630ec201cc387850d050a06943b38763054e208c3b38763132e18844f580f913290a9e51c896301f226ea142cc5909d23eca039c11300663e541a3833d03f616e42d783fd000202f41a781230b8e1c24110828506ea01cc6048347067a07ec2dc85af07fa0ee40d282a687730d1c19e81fb0b7216bc1fe8c590ece1d8c63584050c4a188c1dc8b2a880b1d9c3b1877b13d603ec4ca4375868e0cf40fd85b90b5e0ff411080bd18b230241ba851d1f3a45c21bac347067a07ec2dc85af07fa088405e834f18b2048c1a1833516fe30c41f181bd054e1cd44d241a58b7216bc1fe80bd18b2048c4d881a4854f0a9c4b14285868e0cf40fd85b90b5e0ff41108c5908f205be62f851d1811012e1dd80270096044c5634115927e26fc07e89b88227101405e404b809631aa087cf95017a16e42d38433208e16d422f84dd0f6600245d0404b804e0d1c19a821f0b72169c2198029028a012c3c78ba702be3022025cc5908162e9a024c14500a202f409185b90b5e169c1a3833d066a04fc087885b02262c6408a804b009214f41c88433043e3024823846b06e231ac42c828502de24c2142c63714620dd2089c85b028a014462c80bd02461d8c3b085af068e0cf419a870f022605640ad804b009208841c8821f1812147414283b918d60dd63b3863714650a162dc85a708660004142815f02de26f2142c5b90b4e10cc5d78bb51ff224c20b7c76302be1ddc31089f4821f04fc05e834f0ec61d84142870f000e16bc19e810f02dd0a1605e834f0b5e169c19e800702220564050853c82df027c0ac416d9872179c621416b877602f40918904828b169c19a817f030600b405e834f027e03740034143811a007a09fc3bb18f104662608c3e81bb1d8c3b0811b02321c3a062d02301790306046805880a3169c19a808101ba01440c1817f01820b9406240c18b7216bc12f83fd028a01841fc8355006a05040408621077602f41a78c590ec61d843ab814300aa24640608375031613dc08d8119014a112409f84bb135a1c3c0b78779196a144c2cf41438ec225ac8528b24818b16e42d7825f07fa051407b8061006a02040a083bb017a04c42aa81430f6e1ee43ba889509761c8c33a867702d6014c03790e5018905ae3b085b50b5e23fc50e84ac828b16e42d7825f07fa02f41a783cc81bb16e42d7825f07f20ff401a8141010218841dd80bd069e048c3b085b5068603d41cf80a9204a0a1406480cb01820b942aa81450f7222543918679211628d2060d08b12d501462dc85af04be0ff401a8141010218841dd87610eae030402880dd12522464497818705ca15540a180530f6e1ee47fe88e10eea2254119844909761c8c0b5816d06561b5441640dd801203721bac96b00a623a20b7c5550a9e26441b089a081bb014406085b90b5e097c1fe803502820204310876101ba27044ad805305ca1554479814309761dd43db40dd89ee0aa40c585b90b5e097c1fe80350282020462c86070eae036c06e80c5009a014c1ba8233089212ec3c48775203205bc8ae86d882df1c8438f87e902de20c21bac4f7055216e42d7825f07fa00d40408c590c0e02f41a78761120223a41728555000e050c8bf87b50d4a3e7480c86d90a7619dc61f40c58b7216bc12f83fd006a05040408621077602f41a787610b6a25ac52e82e50aaa050c3db87b90eea225425d872311ea19d433b8679008e296c51a800708da031425640518b7216bc12f83f906aa0ff401a81410102188405e81230eca1d8c3b0804b00aa01444e0892f11ea037409f8a5d14860dfc1b0869914aa01e452d80650cee2ee2060c5b90b5e097c1fe80350282020431080bd069e1d843ab833d01ee0dd40ac804b15e601444e0892f11ea001c0c3815f02c20aa411984bb01821aac51a82df06550dd62dc85af04be0fe40a083bb017a048c245893906ea17b4365866319960e4466045ed817a16e42d7825f07f2042c6324375817a3e7422f85b90b5e097c1fc810b02820eec0918ccf1976198c1c88374891703dc04085af0b4e14f42f6848b0cee14ec62c85b90b5e097c1fc8607017a1d845e1851d06c22cda2f6cc590c0e02f42da85a70d4a137482384030a76179e2608bbc891716bc07b85a70a7a02041dd8c590ec2122c28e853a891726b449b82a909ee122a29dc0bd0b7216bc12f83f9021605041dd8123196a32b41c88663195d14e60df85e689e7210c43685e71efe1aca12fc9f704bd08863b387630442291c531861f14bd08860f487670ec63e2411043bb8eca1d9c09183bb0bee0e9c05e43bb89e60eec63281230162316430687650ec631bc49c86991892) (ReplayFast.packedGroup 6 0x420c3aa49b98b1205fa4d7c2b70d1e1baa4d6c385089a411a4d2d04f04ba16fc30dc61b0d0926861ea844b07ad265e2ac83fc932711ec06a49918fee3f1c49b498d84e21a824bdc0a304aa0aac12b493b87e20f4249cc613218918de18781af0c6e2c52289c44b054e11e42898476926f11fc23349358c0620ea498c61107ad0dbe1a6836e925f0b3414890d292131e5c3e34905873a172c2fd490383da066a480c7450cad23fe1388b1491ef06540c9801e91eb180c89348f3832a063c474c41d00f1238636f869a91af1c5c84948c9a1621f9a460c2e50e4522462e486df0bf921e6164870c80e31144038485b85660aac0dd485984de40d242bc51f08d1210616380c483fb0074011845b0d8907e60fc833903f920fe19f8337055607ec0d4482b8046007427d845b02d9208e305911e903708cc224848489c70aa427b80eb1516022226fc4e30b46137a403c063061205d2401c34f06a2113421747e185521b620c0c58f030505f6053818102fa095a0c0c0a7063217b40c0858308f11f6e28f84668f83140427c83848f7b1b1c36084cf0dd507c60f881f301891eee2328fd306b91ee618d85870d7a1d523dbc027042201dc18c81bc8f6b00bc20e83d28d5b411c32d865d0c1e0e82338c6ad21de19c23d9c67321de40b22cec23b0b3a1ab41c147a7897e11923c7c79b0ff51dce0e78c11182a2f9c0d682130ee60122335c44f0cd51e2e0e785cd21da06b460881bb062e0aac02447878ba606b23b9c773003a120c3de477b8e521cbc2d0855b0eaa1c4a3bbc55b0e591dce15781ba80e308e4038809a8edb168420047678a0e140c1b747658b160c6c3a847638cae1d8632f8757847640b239dc5d316820f541b685010afe155c226816c8e730e0c82382218afa088239ac6630c551c768b187228e13146c23346d583c206aa06ec0dd191d1b4e0f081ac8da313e427046ad88b219c2353c1cf07fd1a5e10a81bc8cf7157c0b643ff83560bbc0d643fb87fe16b41fd46658d821b1c27e86ea8c8f162c89a463f8a6611e2110c4fb044118e61f7839b02d918de15685bc8bdb0c642c481828bcf16342c7865e8b7b08f417480c48b73121c1ae45b588ce1e6c40f45af832a064c0e7801c8b4f3f4c233459d889e193411d86708a771164335451389f213a62c2816c89b3196432f8bd90371130e29983d489730f741de41218626160c090817e891709c4128446d804e0234570805905ea0562221c02f0c260f52202c6bb217d0f8627e86e887b716542cd859d0de20c0488d43bb85761f82151c2a30cf21b621d0c58707410ee603e807b0b120c6489f43a186361af43a8437584da09421a5c6470cdd0d26816866f068f1cb43078343911a1cba19ec50b0dd50cd617985c70c1e1cb2153c5590abe11da024c04922150a1602483a084bf0124865424d809242a2110c04909850696024834882e70124415416f809240da0b6c0490b790316024834a810312f41be40498092020430980c48283143420183d6827f0f2c500412381f6262a089ca7514ee1bbc539410f8ff2219a084c68508ce037640e8866817b2e742334081810202f402480c586a2048c2e3408198f2031404087170dde05044fb825f0cc6188409187670eca1d8c6378c650d321a6c2fb847b04b20e241b08c4920da3eb460e40818c5e01241a38343067a0cd4040914901ba2bfc3d98c311fde10747c240dd8c5e02048a481230ece1d943b18347066a042410d8a890cc603748b041098c5e02043d9914881bb1d843b286bf0c5e0d1c1a1833d066a086c61880dd00260dfc62840dd95fe1ab2062c12300920d442e3862f0ec20d1c19e80dd13a245247d681410102097c0fb86210189037663c86050eca1d841a38343067a0cd435f87b3096a30c40098c511f3a24ec62f40c58792299205ec0490c2231aa058c41d07ad01be3108b0680a312047e5404997ca1d943b1804900de044c0588b4b017a03140518050817b012405887650ec6037450580bd02260d1c19e810f0ece2d643118a6d03f6048c1c88335004e011409f821f12122ed40318a8c81bb044c3b18765009202c41a3833d021e1d9c5ac862314da07ec2d3833502fe2a6c06e80c48163044c0378c59021e0f741ec8049017a0d3c09187670eca0d1c19e861f0c4a2d1453381fb03ee0e442e390dd1362320c64280b1027e2be4013808d1f220dfc02c8051021201e20b5c57b061a40fa089c16b021d01be08783bb017a048c482806f0982317c08780bd096a411c02481230eca1d8c2dc85a7068e0cf41c884330226187c3118a6d03f6029c01380c48227043c05e8049069e048c3b387650ec60d1c19e8b590b8e189453380a71f2207ea037c4b5021e0f6405e812300de12e40898f9d0885044e0898cb280df0eec25a816d017a411c08789f70ae631641f083e307b601243b287630eae16e42d388351062228c3ba873b0e7e18bc192830d061610cc030808700de187c5468071121101be3b38765140a01bc481416d96de044e3b287610d7d043e0878c590c0e044c1de880b11ee3162028c7650ec61d842da85af0b4e014429e84dd0e1e093c36040518002014209fc62f009216e42d38347066a10cc10f89ee822716e42d783f91f0602f2087c0bd024626c462480490ece1d94588813f04be02f462c812302da043c2fb8aeb02e6))) (q (q (ReplayFast.packedGroup 6 0x15ec25485d7205a269c11986631da912a60c7819112a615ec3ad819511ce061425489a7046611243f787ed11021c7c36e44a9831e06444a9857b0eb6065447381850b760d14337862f0e82227c45188a520321fbc36e82270e3e25c441a864d087a266a193c75b032206544738085031e06142dd86a5064e175c36d8875110222643f7822b044e08cc4b28971134e43ec325862f0e7a1e82193c6a5010a1d6c0c8819511ce16dc0c781850b7616c41a2902d197a269c33182330bb2187c3f7898f028a2294440873d0db213bc3d08675133a0d842548287814e095c35e844081c30b6c3ad8715031e06444a982ff032a239c0f580850b6e0d040c285bb068a038438787a1022640b437486eb197a269c35286750cc608cc39e889d114a41dc3f787230542153c4ba868f1339044e0ca819311ee17d400e40e3906e17bc01240e18e2a16a419980e10eaa1d44307871081c3063c0c8895303d61ae44bc80db17c502162d4819106661bb4042875102261ae435b8287064e07ac07080f9134625e40718be281c3063c4e789fb01c22f8a193c18f032616c419d86ed0e5a06540c281910b760d144ee88f915be26144998ad315561d6c2aa82e501c613ac2ba829b060a1c5c5fc86df205a2b6c11984490fd90a1e37685a906661d4435287530b620cec396818f030a064c288851f0a320a1c16081230eb61bcc07d8327148a276c275882f104e131a379c18f0322251c4bb898301b60a6c27584c710521ea40754287831e06443794113810a16c419d86ed0e5a063c0c88113050e1bce07f80fd0de62562143c6ed0b520ccc3a886a50ea606540c8871b050e1c6419380fb11ca112421e89870c9225fa38cc2c109ee0aa42d8833b0dda1cb4091875b0a3214440ca8185032216ec1a2813f106a175c43f902d0db21c643f684e501f62394119898689cb06540c788ed0466277a143c5b106761bb43968123058216a419987530ea21a9427282868e37063c0c889e101f62622091c18f0322048a272c19503220c9c07d830911ca25bc224864b130d0c9e0ca818f11da112421e89df0c92275a160c18f0322064c48880fb123d0a1e19183270a3214440c284f7106a21fc14341138dda16a419980850ea21a942d8833b0e5a06540c781850b760d140c98113205a1d0c16089dd11f22b7c4998add15b61d6c17282a909ee08cc27287790f521fbc0b28161058712ec09980e8858306540c7818505820b0c0f580f913fe2804478871b13f91d0e0ca81850322064c4c289ab1352239c48a89a705820b0c38dc75b055213dc11987ef09cb2204143c7170db1044e37685a9066602143a886a50ea616c419d872d031e06442eb811305820b0c2728287135203e44ff428783d61a940ca818503221d7415484f70db621d443e88810fba2abc3f7871b027e1d0c07c85790aea058c473899b13460a1c11386550d7a25b23a1c62f032a063c478881b044e27f432589c68e3718bc0ca818f0be203e4478881b087a27f432489f08be318bc0ca819111ce206c21e89a70c92266a272c5b106761bb4396818f03220ca438d89aa865303e42aa8a0083d7063c0c88193124603e448a413f8eba0aa427b81eb0db5044e3178195031e06140c8819313ba23e456f898512662b743ad8555055213dc36d887d10fe2abc40d8adb0c922b2c2bc843d106902162d8833b0dda1cb40ca818f030a06442dd834503261e843ac813f0f7a277447c8adf130a24cc2bd85550f7e13941158233045e089c3ea8adb1426044c87d902d0be217cc3268add15822b2c27b844700ca20c4194877502660212272c191130a16c419d86ed0e5a2b7c2aa82e5031e27742bd830d032624cc0ca88f90eb206142dd834509ca1fbc45288810e861a9443c8adb205a175c4e08add0bde2b0422384f50fd927062d8833b0dda1cb456f8193126613dc38b86dc90f306143f78861032624cc0ca88f90b6e0d04224881b0fda175c27b86e915b913960c789dd0af60c340c98933032a23e43ac85b706820614152829b05520a845098aab15ba2a5441b8adb089221e437489af0d4a1aec567874315a613945a948798bae17d42428ac110be13d441a48378b760d142f8902c8f7f16c419d86ed0e5a063c0c887a1027e1ef44c28adf05ca27742bd830d032a23e43ac85bb068a18bc3378adb0c6a08cc22487bf02251fa6418877501111efe0c98933032a23e40c789dd030a0d14199821b043e01840ba8aab036a284c15286f581121dd43f4417581b60a6c3df8174827f063c0c886f50de204fa3dec18f03221bbc091c12313c51a3619d834503ed02fe05f80f48bd70a4c307874520061b0443c84fd0d1a40341298005014e027c0de81bb0b8e083415d85eb018a40bc09e819509b61ecc00f837f0cad1a36149860f0e8a21e4360905520060adc4e087bd0e160b342be81bb106e1a342e3835106a614f40de85b1041a03124e0c74505261b0434581bb106f0a4c3a286c1200613f4375860f0f7a0b3443c86970bd620dc0ea85c70cae03148178351069e16ec21747bd85261b0427e825104ae434c3868713000a1a2c4e081bb0b8e17ac3de4879859221e4179825093d30e0c8238389096a1eea4e8c09f014616340bf832d065e0c64189827f04a1271605182c704a927062be84da89df13bc33b86d8937f15740ad49bd8ea2) (ReplayFast.packedGroup 6 0x8cc0b4816702c60cac355909d058503e60f580e11186064c4998191130a065447c818f13ba02142db8341030a0cec2d882d901f20a9414d82a114262aac54a883706962b6c3d084490af60b7439786e707760f2c3528ac10aaa13d40b542dd832624cc0c88985031e27740c286750d1e1a2c56783cb0aa213c438e41eb81c2230c0c789dd010a064419d85bb0b620d143af87590eb62dc456d87a10796051637f8343205903e607082dd05b203e40c98933032226140ca88f9031e277404285b70682061419d85b1068a0cac81487e70d5642740ba90770f9e2b040f58a130ee22b3c0a2872f0dd60f2c2eb85ef03922b6c0cb84490c42022c51d803503fd07ae07082dd05b203e40ca88f9010a20dc0f5844915b50b76461818f13ba064418683050f420d2c55542d9832203844c2818f13ba0cec2d882dd05ca2a5425483ca83d7064c4998191130a065447c818f13ba16dc0c2832b2052427483b817515820eec0a28acf0aa213c405687ed02c603a20bad09d0d5613d420741458cea1a241e585550e4503e60ca88f9045e08cc509883715b503860428195031e06140c881eb01c203e416c88b711e205142c8859b0b2a13c427584f509ee27e44fd89e713fe05d416b87a106460ca43f7822f046626dc26389fc865316dc0c782a5054226dc4e5868f07750c8e2db8341031e229444b873f0d4a1b9c33a86890a9d0b5e2db85a906820ccc35b82058dd226f43734175831e22dc0c882fb0602273c1a587a0828b063c07080f9032a23c445b82d903d602141a0818503220cec0a289b7045e0a940ba87a1064627f43af8449040a0bec4e7834b13fe176c16b909f011602a40558789139640643e786dd087619d40cb827e85af0a94117818f03220cec1a28035006e04cc08a80ed03fe1e940cb87d108750816152822f06560b5c3558204864706540c788f1030a16ec1a2866f0c9213bc4f8807d138e10f43d182fd16c21bd20bac1eb054a06540c780f911e208bc16c81850b760d143ac830105ae1fbc1958133114a1aac045859308921d044fe862f0cdd05160c780e101f2065447888b703d602140c28191067616c40ba814506460a6c15482a1139e27fc4e5883713fa11241a587a108de1a9435d89fb0ae61cfc4518835065212a6345872e88df063c0c880f9116e0d2c3d0819511e2112416c85b70682061423786e9217e0ca4500870f0bae19d466687231126225455788350e6e206a1a5c5b70b520d0419986b90dd226f485f414581c203e40c788b7010a06441a582fd05f60c044e389cf0f4206d40a284a90ca214642d483330e221d4228cc74518ed12a61a28333043505160da8341067616c41a2872d0e5e1bfc0a284a889df16ec1a2864b0cdd0d2e07080f902ea06540c788f1010a06140c8833b0b7616c41a284ef044e08cc4e389fd069619bc263862f0c9a192c4f389f10f421c4c22385770e5a1d041948b5289df038407c8175032a063c47882d903d602142db81850fde1f9c195889721621aac20789e70a32272c27789ff077619d434583290a9f1c8c50044ef81c203e40c78519139607ac0ca88f1030a05d416c87e721620cac355840f13ce131c4fe87ef112e0cec2d884ef0e5e1a5428889f88a33061407080f902ea0b643f390b1215607aa288c0ad01d913be07082d901f202140c7819106760d141948a010e4619e431089cb232a0452263c5bb068a17cc816440f888e0bfe07682058266022a0bac18f0ebe1d744fe883713fd03860f58195031e06140c8833b0b62064c4a988e705fe03844d5872f02ea1a2c344897501ae267416a82a1015e13c45b182d712be20dc4d3823304090b5e1178205919203b20bac5b10676064407089ab0e5a1cbc0c7895305fe22c40f585bb068a26a415484f705ae40b44d3840f0dfe05d416a89750d26171a0bac191032a239c224823309ee0aa43ae8675031e254c2d4818506661fbc3f1832b11021f5c35586dd0fc2176c352895f0eaa13bc0ba806300ca25c4323899a82eb18bc0c7819112a622c40c28175040a25e4263897089df06440ca88e7031e254c0b38088898f0d041a281b509533fd40f3440f83220d142dd80e1135607ac4d482a909ee0b5c81689a70b620cec39687130c1e0c9e634866318c50b5e0c889a90eba16c419d872d0e5e19d40c7895305fe065447388b1030a16ec1a285d72106172436e866f1102269c11987ef05ae0b544b28975232a17e20a2c6ff111903860c7819112a60bfc0ca88e703d616ec38a82db01c226a415484f7064e1c3c0a285d7081e08ac113823312ca25c44d3864b21f5103e38a870f09ee0aa43ad8191032a239c0c789530b52061419987ef0fc6220440988610fae1b6c35287550c5e17c47fd89a70c92192c4cd89710af201942078013040d051638a82a909ee0c9c387875b0322065447385a9030a16ec1a28333205a269c11984490fde0cac44086ab213a051436d8ffb0d4a18bc3aa41458e2a1c3c0c883450b7640b44d385d9131e225c440819511ce112427b82a90eb6063c4a98085030a187c30b814509521c8c2cf86770cf2059c0b18845097603a43cd8fba895313dc2db85a9032216ec2d883330e3e153c3f0899d0d4a0d843aa83f908020ed4015841b12610c9e3ad8191032a239c0c78953010a16a40c285bb068a0ccc19387510f42)) (q (ReplayFast.packedGroup 6 0x23b407d816389ca03a63d4877905fd02ae07080ad0e36063c0c880c3128e153445982c1010a0cec2d883450ad6145c28a856d13b6275c07d89df01d202ac327816302c21cb465e81230c42176c08a85c7136a068c0fb41618e8a05820b1c18f06fe106c4e985d9194105862db85a909c102ae27b818f0322251c45985a9067616c419987550ea61a9409b86130e22171c39786930cea1a444e487e113b202ac83941378b5216ec21684d5193903a6061818f01c215b44eb80fb09ca15ac4ed82c1015a1c6c27b82a9032a23b40c88947116616a419d85bb0b620ccc2eb80e90eaa1d4c35286db10fe05d44e9837f223a184c446872f0e2103a62eb80c309ca063c4ef80e1058202b438d84f7055206444a3854d032a23b445980850c5e04d440d812310be0b9435581370cee19e430f862113b227244ea80e9022903ee2dd83450c9219ba056c145031e030c45980e1032203ec0b080ad0ad615bc4ed82d70f4105160c780c3116602140c8833b0b7616c41a2875f0eb21d6c5b889df0f4205144f14161831e030c0c889471166038416085b7068213c427584f513b2276c4e982d70f42038c272811302c21ba437589af0d761a244e489cd02460b7c05582a1060e21720b0c0e309ca063c4ef80fb032a23b41a283330bae17d44da82a501161e2435587cf10be071c24281b10c5e18d410d89c28227063c0ca88ed0322251c2dd85b1006a00e444589d481c716ec1a280e281f7063c0ca88ed0b760d14224844713be274c071c5ef205902b6070818f0322030c4a3854d032a23b416081850b760d1441a882d0b3e22543e98ffd0ef21ea405689df205a20dc2f789b513a608bc152840e815b03840c781910186251c2a6819511da0b0404285b706820cec2dd85b10cc208cc07186750e5e1bac09185d70c3e18844ea8115015a276407489c905421f3420780351116274a074c18f032a23b407480f9806a022a074c33b0b7616c41a281ff080217340d083610bf502b60c78191128e0cec1a280ad0cfa213c4e4803503fe065c0d089b5054a0722071c18f0322251c19d85b11182278c39786890d1627644e482a10a21030e07082c1032a063c0c28191067616c40c980fb0ae2239406187a10eb2038c4c3844901d21cb439787130cea184c07c871b0d121a2c4c0897301ae151c27880af105a2f34410851d091103e60c880e101f6038c4c38571031e030c3d087590b620cec074872f0cea1cb4389861305820aa427b85c1022603e419341138d9206540c888e5130e11240c285bb0b62175c2fb86dd10fe20d42a4854712fa3e644c040e981f206540c880e101f623940718987089208cc0c780c30f421d640748571058202140c281230e1e152c6628663197a044c38d82a909ee1fb441a872110fe1b7207cc1950322038407d88e501c6261c2248233031e030c3d0875901d215c416080850b6e0d040c2833b0b6218bc3a088a111462abc24285d702761cb4091854b106a13dc38d80f90dd504ee307871281f319d444e9077114606140c8854b0e4620d416f84f112e61a3c4c040e3831e064406187a10eb203a40ca80e101f622bc2b882c1010a16ec1a281930cde40b431785d7026a1d04091889f114622942a5901901f2038c38d40f9832a06444728185055213dc36e88350e4210f43f7897f044e19344b740c381d206540c880e101f623944578571010a16dc1a0818f030a16ec1a280f9130e19bc81684ef0c92190c09a896f12fe01f409d8123044e018c21e8bbf0eb61d148418bbb0dce2edc38d86cd0d9e030a07cc19101c203ec45782c1010a16dc2d48341066603e40b081630e360d2c4bb80db17fe1d141024163832a064407d88e512de11243af85710582061427b81630fd6422406c880682c7064419d85b10a96262c0b2872c82c3038407d819101d216a4199816081f303a407080fb0b52064419980f902c31d543a986a502c21c6c0b1854b1316059637f813a82c7038416084f7055206540c880fb11ca1124119875f01d215c40c2833b0b620d1409f87ed106a176c43f895d0db219d4397812312c20b7c8ca897282c316a41998755032a064407d88e5089208cc3af88af0ae20b041a08185067616c41a2834b05ae25dc4c180db053613ac5fa866317e21b7c3978bf921ee048a07cc195032203ec47284490ebe22bc2b882c1030a194432a897f00ca04ec07c871b06960b5c4bb898301b613ac12d40f989ee03e209dc191115e0cec2d8854b0a8e262c4c081398dae1cba07cc1950322239422482330ebe06143f440e9832a064407080fb11ca22bc160818f064a0c340b2816106120c143d0896f12ee13bc1a589870e36112427140e1831e064407089dd01d22b6c07c830d06121e842778a7281f306440708985031e277446185bb068a03a456d866f205a04d41e582e50aaa18bc0c9893301f22b7427b82a903d6065447c8085030a04e43d0857b0e82228c45288350fde10f41138acb0c9a29ca09cc5bb068a19bc0ca88f9031e27740c284ef0c9229cc56582270af210f43f6413790ee1b7209ac33b0b620d1a074c19301c224cc07c8add09ee0aa40f58191130a065447c818f13ba06141198449026e03a409a8139213d04de0c98933032a23e40c789dd02ca058427140e982c6112411987ed065604dc09d86ab213a12ec0af80e882c7) (q (ReplayFast.packedGroup 6 0x141405f41ff8ba226320f5c5cf094e40920e4c60f1201068601788e8830300ac49d4175855e03d20b5c613098505a618c89b882cf00bc4794165864206020b1c5af0f15058615e833c828b0d343b3413f89fa101209dc0a708e904e62e9836c826f0ae407a413588a2026a091c2f7022b158439641138b5a16cc226836d06d6173c25640ff8a8a16842a140fd8ab61caa07dc235043103e62c0875281db20ec41c868481d300ac1ea40e38d9613ca070c6092301035e26a84788187108c49840af8e661ad2033c18f032204a40338c06815b16ec2d88351069a0fe2055c5c90dbe17da045c437077d021e28d8fa4810b181446b40678b6e0d040ca818f030a064419d85b103260214070806701fe03f448688e3010e25543af8233089202ac056862f01161e8409d83010e5a1d044ac889d114222642a582db20ee2abc3f58723090a13dc33a85d70dd6255a045c0ad0c5e02ac0c880e100ce03fc0ca818f01fa238c043895508921d7c4568185067616c4057808b1036217c41a854b0a8e25644a7872d0e5e1bfc36b408b81c2019c07f80fd015e02b40558191032a063c471808712aa1124119875f0326243404285b70682061419d85b1068a175c04586a50e8a1cb44ac854b05b61884416882f106a045483b90190e4619d437589570552176c151832b127a250c17d81a1128a0a4c0f3408b8bae02bc0c88195031e238c22482330ebe22b40c9890d0b6e16a41a0833b0b620ccc3a886e90c1e255c15485d91292022c061854b0a8e256409c894e818702bc0c88195031e238c22482330ebe0614418877500120222045c191032a063c4718193121a06142dd85b101d61e948588775105e022c2a48547006a252c445894e815b02ac0c880e100ce03fc0ca818f01fa238c0438955089208cc3af88ad03262434042833b0b7616c4056872f12b2152c16d80c30f421c3c1808cc50c3e18cc331894b129a32f406b84f109ea13dc4a7894912ae0d842f483f9078a171a06bc18f0326064448685b7030a1fac3f6889905360aa439f894512ae1a9485f40c38322038403380ff031e03f42d8833b0e5e25642a580ab032a238c0438955089208cc3af85a9030a16ec1998753015e1c4441886130eea187c4a580f907f902be0c8818f115a064c48684eb09ee254416b8956815b02ac0c880e100ce03fc0ca818f01fa238c0438955089208cc3af88ad0326243404281850cea02b44ac854b05b61c8c44a883509e213ac27b894f12a2255c34782d712861e8415083da815b19d4055819101c2019c07f8195031e03f4471808712aa11243af8193121a0614056868b0d2a255c4a782a909ee151c41790190dba175c19340ad8b620cec39680ab0322038403380ff032a063c07e88e3010e2554119875f0326243404281850b760d14199894305aa0a8405687a10e260c04309832b0fde1aac45287410c6a250410f8061097600d41fe81fb129600ec08a40ad8322063c4a185b106761cb40ca88e3089222b40c9890d0b52061419987550dfe1a942e386d70d0e253c06b89570a8e02bc09f866317a502ae070806701fe06440c780fd115a16a419d85b1066615ac2b785170a2a15b44a887a1129a02ac3aa87530d7a04dc30985c70e221cbc349825081570644070806701fa03fc0c788ad067616c405582db05aa25644a1872f0d260cd2055c06701c203fc07e818f032215bc3d0856d129a19544a082fd0c5e064c48688ad0ad6254416b895705520654471808712aa11241198085030a3fec2ec894906fe05841d08c99037a004c622408781c2019c07e80ff031e06442dd83450cde021c2b7856d0f4219244a6408781c2019c07f80fd0156021c0c78191115a16ec1a2866f205a04d44ac82db0a961d6c2eb8195032602140c288350b3e20bc44a87d30f52200439180ad12920e5c1aa80c312ae20dc01240c38cea063c0c98191121a16dc2d882a90cee03b4351894e815b19d4055818f032222b42dd83450cde40b409a89590bae06544718193121a0d0419d80e3098e255c49e82a90cf208bc21d894301da065c054827e8157063c0c98191121a13d427b894901c6255a043c067031e038407f80fd032222b42dd83450cde40b409a895905b61d6c317819511c6064c4868085030a164c21e8447129a252407d864d01c61e844a089570602089c1548ed480cf03840428195031e06140c8833b0b7616c41a282c1018622cc4a388ed028a02b438d82a900ce164c224843d13be275c33780fb0c9a0d2431787a11386048c185822705ca3b52033c0e1058202b438d84f7055205140c781910186251c2a6819511da02140c285bb068a019c3d0856f106a167c45180870cde18bc3a0832501d1021e07082c1015a1c6c27b8185031e064406189470a9a051403387a10ade059a033c0e1058202b438d84f7055205140c781910186251c2a6819511da06142dd83450156167c033866f02c5019e0a280e1058202b438d84f7031e064406189470a9a0614055859f0f521de441a887f0552065447688b30b760d140b289d702d240b427785d7026a270c36e8123044e019c33b840f010e276408989d282d3063c061814501c20b04056871b09ee06444a3854d030a02ac0b3c59f055206540b188ec82cb051407082c1015a1c6c27b818f0322030c4a3854d030a02ac2cf82a9032a) (ReplayFast.packedGroup 6 0x16842d285a308da06cc1b1c08d0d15079e02e80a3013e079c2e485cf06c5079e02e809f13a2079a1b1c001011a0d8c03b858d02fe0cb419881f70af50d8e046868708960fe42d58651076a08541078143214600820f3c001011a01dc343844b0d12172c1b1814300420ae411b81e701ea08542d1842c8d131a242ea468b828604de09b80208d13000404680770d0e112c1fc85ab0ca2159c107805703ee0cdc07a89688d0f023400090b715c119462d085ad0859193e12e8487016e191e3c7835e80bb029c02e86471e3d192e284801c8c6f000431b464780ba029c1f9c0111c39093e2438fb080bb01742e7824f07e63c3231bc08d0bea160c03c43f38c6e00042e083d307e60f5c05180a70c8e14c42fa464984720312323c0010a7e160c56c46398a3e18247e546378846093c04f848500020b6423f8dc0890b180c791424f80ba093c24245f5800217d21e1c3c30c5518ce14986c28c3f17043a287610391093e12785cf0c3e18860088e168c3f17c4008861b813e365a127c5cf0806108c30d861f0b9e172405185c1002238bc6f386631f5224d415486031f8e20cc100883d10a618ec398862108d2215c009850d1c6e382c389824f0379188625a84bd1c6a1afc36386c90526178c0e08e0a8c3f0044718461b813e172421184030c3e186c0088d9f071e0aa40858201037e07040dc8d948c37027c30d461f8846000423f801105b204263018e2080bb121404f81090c42187c4e886370c3e108c201800100ba3dac3198f6c80bb1704000805d1bb218cc6ed463787e2175202ec48101d2143423388150f223ed4000825d00b918860848485013e172c3108f591c52374431b8f570846003c85d8eea8c6f120412e8fa90c061e5c61f80df016d188604f86350c420b5a31ac47d08fe3772310c09f0002108c3108ddd1bb611f430182d88c43108c000847f05b20c943018f6c864b09741924109890a042430f89d10846100c04f80010c4200446cf86331b411886084861f13a2108c20180010c4200447298e590c6701cc15446218002170412e84810baa0fc4074850d08ce20543c88fb500b9187e2e089990ba9042608485cb013e004c0088e0b011a076c00e81bb05121422084c109013e0b5c23e847f0c3d0426211809f0212186c04f80010c060b6423e861f8022368a30dc0111b410426211800108fe0b64008847f0c06396412e8108890b029c2428ec5014e4342242c4850bd2173c75e809f1b6611fc00085c105ae108c76386178c060b522fac08d1f3601e42f9c31d02fd17c623f82d6890b027c2e085e91d9236cc2f884851d7a26641f8842301d23b1c286860300a117c604f8db3090200042e58ebd05ae108c76385ef8c060c1a16bc0010b820b5a2f4c0111bf5176e25f8a2a8bb3147402845a78ef6431a2cfc481187d166e1c78fb51f3e20cc0cd88050c4617922cac28903790c160088d2c85ff0c1417f45938c0a352a02ac15900aa1574074450981ea142401045918b4216ac26d457b80ae016c2b381588af315fc895423ba022076c0dc81bb027e08ea2bbc7f9103a15d686d835c8ae7112c1fc410f821e1a0a2b8c3d707a615f42ac853e8adf0e9c011404389fe13ec0688043003d15560c8819500ad154642d80c4820f04c408340ed8e2e1814076454f8a3a0caa2a6c7170df50eee42387c4821304241af87fb0fee1fe41dd454b874e2f0a2a3c5b309c115163038d688a870c7c3604511861e144228cc2eb02b1145e26587c108e914560088d448a27180c1ee907e89d30f5c4d084e88a230c440de44b38b42168c25944f58b5a16cc25944f38e8a1c2a278c1d7037513ae23a84eb08f113be0ed81ba83070c740c1423b86fe08ec1bf85ff089e193433744eb8aae12ca1d2c4cb074a0e12272c31f0ea508ee11d85fe88c7029c23144e3896a403a263c0111a85130e25c8d668977169c1ae44b9802234ea258c8151f6a3e7c41c819d06ba177c34143cb87b20f2a257c51d077d04262e083d901d214342338109102a18947ed44a98a3a119c86f8814890b0d542ea446f813e118e149825288a3181c3f88bd6860f16fc3fc85c1060e0142223c74505b910f61d183828877029c12944378c0635ba207c4cb07090d0e1a18384860f143418344058aae157c1ea43e5801e352217fc2ff1ac50f6e20d90468797143407443c588ee15f427041418282118a1ddc76f109226921cbc73907ad0d2e299816b0a260f5a1a4c55702d90d1e0078d3a868712d461f43418c0e303a19ecd53001e34da19ac4b10b5612ba195d07b077d0ca6303832787ba3ec2192c327064a0d7c3fd87f70ede212430d819e864b187430c819f064a1a12193cfb7108a3ec4424876f0d0a18940cf432590921f1a191c6050c0e3632186d0eb0fe90c2e28d860d1f950c263028d8a860f3f7c1ea430580260c0216ec02b0b820b741ea4301802234e217fc00f1a7d0bee0078d4285cb106c1c1904707a608841eb42df8b86001a16ec3f312710b6e3028d7485b3170416a42d787a60f5c1ec850d1fad0b567e58fb10a1a0f641ea405d8172413c09881e900b90b0e28f86051f950b060e08d848553180c1f242a58c121aba151c30f1081042e301810a8537181c7f8427f8b5e1dca12dc5d10c6d08ce1cc8638845f1cec1e941138896044a10fc2ad107d081630384b8817f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133c22887d105b20b5c267847f00aa04647b0810b0ef5039e0df80e70add0b66267847f05ae00241a180a300aa3a3c02e8ec31a2e07b42f242d7899e11fc16c860305ae00243ee841b0eb91f7602a8d67084612123ebc60301463a123eac0a31cf917961f581330bca0d7a3e8c343099d1a4e349870c85b3133c23f800105b10d661ee851d095e20244068f9f1f8e459c1ac47bd8c0e370a3d0c5c100020a82267c4cf07ba181c3de87a10f9f028c04f8da88f9b027c6e044cf813e133c3dfc7bf1b851f1e3018dc88f7f170400082a10ce508ee11d900e8f7b027c26744e388fa138c44147a9801201723d2c3870852085434b8b97077200641c147a39b82027473e47a1895e2f0c40483892109186630c8fb68f1f2074439478b88521e260048d688ef7003c779477980aa3c723bac0091acd0a860b382a08ee700246b84771903e1fec2ba476b8c060d0e23f83430e791d9e0048d5886870e241a1476180020e1c10a8697085205a403f475f80aa3ab23aec5c1000231a41508d6e8eb30f6447a458f8b1e05fa39bc60307d607b4893471f9dc217247724673801234ba267c0551b810e5e267838485431ed420e839680ab01542e986728457029c71640898c0e08aa039c5ab0b660fe4236405580aa0dcc03980a7013e028c0088e031b2638046f0851d0c0e02241e083bf08120f741f1805d05410226404880d1f3e3f1c5eb80890d6f120423343c38cda14ec1238245004108ae1ee873680e701541b9867306aa00440398449014e390435b83c3001a017467686db0e3e3e4a039c0110ce60d541b986dd0eb201cc303851d001a0174028822b0eb70f8c7c98783077d01ce3ac86730b9e004436e805506e6391c12e848100e61e640068fbb00ba33aa3acc0110dba027c02a87431b351bae15886ea8ce700443398e168893029c22446738ce61b74053809f1c3a0f74303851d077e365c4048f9f17ad19ce02a8e1a8ccf072430f86670ce51d0e303837a896f12dc70e47418c063cba39fc08d0c951cf623f915e840f1f5c10340b38312062c059437b8a3a16fc7d5881d06f6218a39dcd9b013a37aa39cceb30b923ada39bc51d110a1c8e23e82288c8f191c7dd47218022383a38fc7810f911c760078db88e3711f419447198022386a37fc6070deb0f7489b46f39d62174479d46cf9d62173479b46b7813e36722f2d045008101560538054896f02846cb4449814637b21e1ce4f0b9e38b202ac01100aa38721ddc5c91e6d0d762c6817e811302242e985cf1c0d02266fe85d11c650156044801100aa385c192c5d31bf50c1e3a287128543338c2e98ce6845733c42e78ce680ab027c008808900aa385c2e78ce50332365c711825d090201cc3cc8fba8333004436e407390ce1f24039414183da0f0a044c09f000202242e685c90022365c23f800d1c460eec1838603064a1b3a044c5c100021adc0088d9708fe387c1c7835d0fe61fd43fd87f70ffa210c3bf879b1f8e00340098141096e1b740998fbb016a24dc150850d01d60f543d283d90eea1f44020803f0456022422485e50332071236ec0a31bc90506000814106f90c4e189817e8db707b482746d987d63ec2367ce05084634da366c21509b11536302876b0a99185e23f86168d6f004402a8ce48d5f090481646ab9ab6174c6bd46a39d66174c78941c795fa071c51b88608d230fac402468f89023eea345c1ed19f519060068d348c6f00446f2461788fa372a2f8c5010a0a050a02ac0a700a917be0088e128987121c192405580aa0fca25dc0111c4d12e600684b885bb18142df40738902269202ac07300aa174c31041098c063c5202ac00d00e60dcc02a83f10c410206046801c80e701cc23f868b0be2100c0088109071e0d7425d87f30ff23e7c00680808213042400880730be21a2c2e68001001a11fc6a284230bde3942085c2931831042600880730be21a2c084838f001a0b72084c0730be211fc34585d10b9a1704000800d1b1e108c30b8f7880e700042e0807307ae0034008868b02120eec0008005215a174431b8d46821300042e0807307a60f641eb800d00221a2c2e885cd02120eec1c785d1000234cc2618ddf021623d40df81e903522bdc2c9c08d00ad130e2e880131b7a111e0e78b9682130eec729407388060034008868b00e60e3c16e847d06ba12ec3f987f91f3e020628687fd0b7e020408485d108463524223859285bb100c2e88d4708463964154810b040206fc0dc80131c2501ce347868b000200148568403001a00442e885cd0986394c6a2847d08461084728860305863e3461f8fcb1cae280c25e850d05ba395439887490c8205fc039468f801a0044345868f071e1a4423e835d1f3e34b421189351b911a4620185d11a66108c6ef82a9021608040df81b9002636f2347c0110d1617346cf427583c209d40d4468b86e6003402e468984b20672261c005098517d62e08762816f039c05b44c39b3e0f346f74109821220ea1ddc47d05ad053e30186051dad02ee0e0919080ab130c00085c1011a2b8402c80550176053c00e823d03ed06ce2df8f8d10761fe44238fb507860d6a074c3bb0c55015600080e900b6016417a80548223097424081b281d30004074811100b10c3628e860707ba0c345eb41e7973a46420d9c0b71212464202ec4c300ba028c04f81e70bea) (ReplayFast.packedGroup 6 0x42e184801102161b72184c10b0146068473e410b82160c2423f801110ba22bc1bd430982160c24008847f08d90de641d8c3f1f3e0de2236ce270c723882184c0010c22210421184b8821711fc0d0810b11ce3f2c16acf290c1a3c72085c1a1061214fc16a847f0146027c7e585bf0a3e1fe471f835f00120fac1ec8d8b1a46003c77e810b08d914fe79486091e450b5623f81a105aa18047e58c3f0a3e38fc2608f7085ab117c0d084df061211fc051800110820b544648e1909822dcc23283d91f8e14fc1ea430980021844420842303420b5470c80090611239e28f851d1ec523960088e968c33147c7b1453f8afe14fc202855b0c322cd246bc4bd10ae18347e448c99ede18247b846f78e661bda461c2830fb9230613888ff035e07840f882cd0522122a038c1b900e2008245bc5870e9d22ce71086091c4d22c67e48936915f183471348ad8c163ce2452c00b1aa9228e3058e2091431834218444988f6112237ec6090df91f7630487dc908311fc42083d28f6b11fc20e87b510830f5c1ec850d108121f620c904690eb002c6a748419faa24da30fc79b0c3d20d679f86091e712096795860d1e7d206e79a86091e5d11c640784708aeb11f42ba44c9904a1322218c51b0862455a3fec60d0a361f2a3fac51d1e091f9e899869e8faf1d5438540e981d2066a339c7fd0c4d12de0518de285ab11fc16a42c388fe04620d0c0a70586068476f8343801e3872161c00500ae1f5c32784b70ce6206c23f887d083a0d0c16186030fcd06863eb881b106a1fd433980f70fae206c41a80010b7e1fe470e80091ad610741c19047071213ec1ad83d907a215f426e8293034120d63eb84b710fa0d0c20e87e38c0620d471047d7814e015c00287e30fa212dc1a18f2a8ea7161c3a94673814e19ca311c62306b51dae0048d4e8e3b00148004673900a19cc25b887d08361f5a339c8050ce612dc43e84030e3a10a43b58451096d1dae3b588408faf1f5c1a1471d88fe054c00480a31aa119ce70e84b708a2386a25bc0a70ce612dc3db861b0f9e0d0433986010e3a184c04f8db510ea16fc005881d1a5e215c20e90e48e3b027c38e46738ce6015c3f246738fc218043e780f70682228430988750a3e186c4d9809f1b9a0a4c0d086729143027c6e1489f883a411a40dc057103522760048e249133003c70d47898f12386a44bc6df015617f4122907c85ab000416a4895814637d23eecfb710e202ba0d0c1bd037610743ee8211070605fc00c81a091273554445c0091bf5221602b80050c9d220e30983d68aa316bc2a84881813e36ba43fcbd70a36264243ec47f13d121e60058d3a90ef1b7c34f4875813e373a433cda1013a37c2430c0a31bed217e0058d4090bb0b0c725484f81463a1a420c0a31d3520fe23e8118906f1b7c35f46a78a420efa0e8c1d10376092c0d641238d3e048c34d45518d4e30540e78c11037606b411a83170aa1191688980050c89206e002881a906b00246b746458b8e404432290dc906310a48084829883a40423e2c3dd09aa1f12413c85b00911f8604f8dc4896f1f8425b481b8c22171a409c3150ea920263038f2a900f10a410a86ad0d2d20160518e808ffb1c5486a47798ef2050a3fbc6a10d320adc1f047f58c063ce23f9cd6b0fdf002470e47ed80160bea172c61105c91fa60f48c108fcf39740048d908fc718042e347c5a2ea0e123dbc057000a171a3bdc6050c0e3cd2327c6130b8d112612c86a086b300246b5405786b2015c02a8e1886b3027c1ac80571b2d0d661ac805708921dec327860706851dee02b844908fe27a43b5841b014637c2327c0a31bd50d6602b877b08fe27a41ac841b0ed638821acc3590c9d1dee02b8771814e3872102c3dd04091b3e26a838486b3181c23f83588d0f002c7044675896a215a327c0571c3506ce1f581ed0365191e7e9835a8c3f11fc3b845f5814e3c7a02bc00f00ad0ef610182a887770bac0aa4057814e015a16bc5f50c3e44820a0c23b0ba9015e16b8edf02821edc343805705ae3ac436783dd0c0e027c6e2848716761fcc3fa880b077a100c8238383096a0e24071810b1e79050602b82d70de5039e301902680af015c16b809f014e3714243825d0fce19d40048141032e0d541ee85d50c9e039c47d4057801e0b5c05380090fce05046b583b70146027c1ee86070fc6214402b81ed0c563b7c3b08f391e76198c1dd40579dbe065c1aa87611e723cec68485c900ae3cdc0f487348283028c04f80a7032e015402e8e911bae34640a0825d090e191a0a0c3df0ef6181c7c9877f0f021f143fa885102820d6a3f3c2d7014e1f9c3c5c0091e56029c3c547e7814e1a1a3aec1db0ba9191e1ef8646840b2e542674153a1c20812039c4871b89015e000875d011a01cc2bd805706c6054c1d183f88e83181c3a047e387ba2e523f0c00f1a99109e213841502d91f7626b8427208d1f4630390b28f6f1a1c16b80091e560b5c3c5c7a11ad51a1e16b86868ef73d9c2e48f648ef313fc1b1468780aa3c7a2b7c51d0c1615ba06fc0df08c911b6000868715c211b404685a100b201dc17a817f066207da3aec001011a1a1c3db807706ba3e6a2f2c60b08163eaa2b7c4cf103a439c7d544cf8c1616fa16cc51f1f950b5e267847f05ae0b64303856f05b2181c16b87788adf27a43c5874085b3)) (q (ReplayFast.packedGroup 6 0x1e52033c2d10a82019a3cec3b5068a0ccc317821b032a063c03b80ac8f2b02b41dac00b076916de2dd85b107f10ed60048bdc815b2e640078b9e809b013434680ad06aa16dc0ca85bb0326001c00f801d03c606841da44a58342001a24fc49f094a05b23c9c5cd10cd1e0e18a82d0827b0ae409e472b8abe12b2394c1cd03751bbe2c284dc828b051437446b3894e173c34f446588ca1e3c35946ad84e2174434f40cb8ba6077406580248cf3057407a46778b021102324c441121613e42c284e08c330a4c22e45ed8e521cbc29285611215166627084ea8a331ba41f0850308e911760dd8237037909960e9820b0371091e10681b9048a1ab211fc7290eee245439641858cb210943a8417d8eaa16642c3844082d30ad421d415d89fe141423a413f8a0a25c2094c4f90ac205b2092c60f20f904860908e8f0c323d7a090c1211ed2148474841218a3a146c74c411d8d7a0a5a082c3170c91040e1878296820306e414b40fd8ba606aa077d0432259039622e8246807f00fc5f040cd84e2257a065c23f035503262b184ac816708fc12181a8807f02cc62d80c9178e003c617803f18da120405a82930f2231c440a9118807f0044625834f00122e8c0c280cb188e042c01f800681970e7c2e7836d070640942af849d084d03260598c5b0502027c06580c8807f000c01f40cb8196311c0088c4b0006027c01fc189031a003c0048c2f17461cec3d28f8f005a314c6338b7b180a182c1ef851d077e1e0c01f40cb818e062c0c3839f21ae03943cf879d1016205c232847b06d60f641c18403078e24b462940c9a046031e0088c4a81670a0405980c7180a0324132826b023a032c07780cd137e242a077c18b031206140c68187121a236418c817d01220312065c0a7031606240c380cb08ea242c5f084b50a1a03943d681028193031c05980a706a642f4064890b01aa0bac08289be819302cc06380fd217a0c3c0538189030a06340c3849b18da0404220813f01920bb408e912d02b6238c07780c517c2024408fc009174504760538353020b3e3c08e41018a1a029c6028187031242f415f81050f561df4080811d974600245f0410186a606240c68f8f000e2dec01786ee81fb42f40b481210881031e05980a706a6031c85e89c516620494116844112161254636813f0e560474064c189030e03f4064894312b219e44ab40fd8316061c616891a818f02cc05383530316061c1358273049231b4080853701fa31d408f8129019a031c23a8921124e04fc33b89248253062c0c48187121a251c4ac80cb0de211d41d0895a82030924053844112160334094812d005a17b2059cbc702020964059815d143a2dec3ca877f0312063428c85350ddf314c1f1803e8a332f1c080825901661e4c3ce818b030e0a0422084b501ca2f820aecbc70202096405987950f5e062c0c48187180a040c2868441121605a41c6890d05e22582080c189030e42f415f815d180a04043d587910dde14642ae89168ddf2f1c0ae80a7123205a43774919978e029c0c58189030e24341c686ef88ea11ec05a415da17a029c1a98b3118ea0574092818b031206140c681870882242c1d0838d09f2236448686ef0bda16242b0809302d9057685e89c5022e242c2b18a1d02b9245e2b1890a922b124c23b46ef8316062448a89170dde24622dac4810b6a3eea4b9c28b04ca094a0b7c00504a60954156816e82b7033c069856302b525c606580f492df25bc7368e650a36398a4b7ced30a42147c76547f59dda0fac67f44e989d23c2c73b85211dfd13a6274851f0a3639d2274c7f51cf1101620284e88c9b113c32689ec92db25b47778ef1090236da4b6c96d220236ea4b6c48708fe3c1a4b4d0c109bd0d7603b835d00f525962b4815a92c3158c0ac4247848e026a4afc25b04a91b8e28386e289d313e427444f38c1e13ca4aec55709f215f40b64941928240924aacbeb0d3d254e1ef83be92a33ecc76e46f98c0a1be24a7c9a1209a0f5a4a6c2ab05621a6a4a4cd61001238224a2c863200a12ba4a0c371044211da49ec8411db519ee812836d09f219ea258c47d0962119249dcedb126700346b0493187e20db2039c47d00e521660f18858924709f458a491f8ba217347a147b78b921eda021c4f9008524461a8864e8697184c1a548e18b922382236c5c908d9242630390b492030d3c7c748fb811a009c1c3842900f23e6c2c485f2900f00ac17242f7900e2e5c12287b283f708f417b81fa91f3169416b475788020f4222ac1c90cbe11543ab48f781123c92478c6070a95225e3068ee8910b058c757486783c606b23dbd011074e225a3d1c009001e3582038d011074e076c038473b86a2426a150c02f0541144e30584070b7e30fc3ff901506ae2af2085c057000a042c80085c70f461edc44288f10a2611fc30083788a271cec28988668f6f1e8c478810b0f6e184c70d860106f523ce25e87ba91e3068470c87a380220684478888511e611443d148f381463a3a442c885021523c6008810b0f6e184c0d083411e3919ce33186730bc102d60c480b491db11fc1bc40b5831602d2474c295042206f2464c6050db113960de86c10d86161c272485d8bfa091433748418022382231cc0110026382230dc00f1c7911b636f86988613002c76d410b86120044085861a8613042c04f81a11b81) (ReplayFast.packedGroup 6 0x216c06241518e0a1eb2063c29320a901d6000847509a211dc28b895b0a460e640b6403f870a1bbc1c1401b818e312c01f8151031606340c38be1001e30bc1c29047037606f400c801b11b6163403a818282a3031c625803f016a316c5f084d518e21344265800f001230bc5d184ef0d2e06f427881bb04221d541f0905302fe16f409e801b002a05441c145bd8316061c48e89290d522492063c01117c102d65f080b5018d047e30685bc816b02d4623839f023d104e212841283133e2c4958382823f02d462383a918c200fc5f08189185e0e0c0de840304020aa463387a5023d06260078be0816b02d45f04151831206340c3807504160ccc4718151018902d605a8987183502d605a80c6896309cc12940b58216003c2588bc70c3e11fc05a44b1807e30bc2778c6112b231c4260825304b209cc2588c6c930f00fc0078c19185d2616474845d018911be137846e930714845624981813e00da109c21309b20c6c0de491b87ba246a4bfc027211925f6053803692f3146c562497786a640024bac297039603124b8c40b05511906008864092cb35944b0c0091c2d257e78e8f1f1cfa3c940448f0c8e530a24394495d8b66404a05fc1db017d02c601780b092b70dac1e3838292b325cc23782930c32095c41381bc85d7135406c411785d6045c4b249578afe112c0b645078a0e1b9a4a7c585093d0ea62e5900f161e26c480884f90abe16141d4816c8d9f0e74367494b80560caa4a3c30f035e06b4156824c91ab174c2a843e78c262352089c113207102fe0dc834d075e2c3c1f380bf0042115c003806b008e23ba4a1c6790a0a05d40b449419032202c866493f865a0ce410c492da01240ac1ce892b8b0a1af2493c6cb2281248612490c688ab1d1430784548d7b0db4812844b084d196e32d86bd0cad043e087835e81c712d407144058a6a101423c491b8812234a341d1970d0524667cf880f1211034689780d0880b170429a8031080a11da06cc0d908f1245e29984768d27170412486928b1f0f8c0424049814609544bd804886430c842c74913848a0ab4062490f8e8a183c32c490d859a1c4c18d825691df08e404d46bd863e1d421eac49106e21244239836b06fe16b42d585a10b82172c23b800100aa0f542708651085e1af4475cedb11bf003c70c46bd8d2e085435e84d891bb0f3c2e0837091b3106c81c8491091a05b426883da9183172c7e2890505763f44804487b89f605b201bc03721d121ce24d8b1e90df157c229816c85eb009c57082f500b1219e28582bd0dcd215675681ed1a09212e79086631e4520ae2698478904f0b9c18880c4902f182c0f683e30cc603a21dcc42907720e1a403c5c11fd91eee226816c8f5b11ac35047ab9c1a385425e8e108f3f00447124413882605b23cec00f1c4901ce0398f11090236fa3cac6171e2d19ee0078dfa8ad3028424c85ae808b011400e42f98b06162422041d783a6075c06241598ad20be40ac436586ca04a41c243078c1e0c1a1d4c44b07520db2339c58506da112c24f457988ea15e423c4653892e16ba321c34f220617340f18645155a18c61d380208b7b146c7d545bb802616de0058d668b63184c15045af8b5e11d20e4c44d08b20722066c25704a6144417380c4806f00dc06645af806e250229cc037104d041601b8104893f00dc33d4427806e127a094c0370251101601b8404877f00dc4a7434b806e25721a4c03711810cce01b8426865700dc1a542e5806e201a151c03705c907c601b81f0850b00dc151425f806e20aa110c0370441096e01b825a849b00dc2de4233806e08ca117c037045d012601b8048834b00dc1424195806e097a0c9c0370499064601b81a4831f00dc8264173806e05ca0b6c03702d9031601b80c482cf11f419540d9806e411c2bf89ad08ea145c1a440c390e6212c36580c30c62448c2f081bf071206ec1c28281096a29aa061c6cb10e6212c8bd86b1096a0a041c281bb071214e2045c60d0a36022a05fc4ef21860abc05f4067a0aa0b3c14090690e25017e01780c2809b182c60540378b5e00dc0ca819302e100f620389f28077146c1df4037807a00dc01d85bb0b620134200403d8b6e00da01dc0370ce616da01cc49b04e61a8201bcbe302ce190c0b3865302ce2f8c0ca81910326019c02f818f1702036401b803b007200f446e403b832a06440c98037121e00ec46c418f82ce06540c8805f031e2e020b3cbe300120ccc2d7816717490cce199879507be31523cacbe300ce00dc06c818f831e1e5201bc1910326244c0ca8193125600dc46f418f832a063c0c8879d129600dc477479d832a063c0c8803d0076238a199c19503220ccc5be45af8b5e2f8a3cac195031e06444dd893f007223aa346c60d10a919ce5f186430ca72f8c0b3801118f5190e0048ba8809b00ac02645af802231322d4c361003d1556303887a876b3ed48c8434588fe1eea19dc40b0c1621ba026c1950322155402680588667019c02f41a38c0619ca056c6c10c8617da033c68d0b5e019c0568c3500222f72056c0670026003c5f440678d1a02b4033834f032a064c199860f0b8e068c00e43338ca630f40078bf480cf16a419d85b10666019a056c3b5015a194c1a28ba5032a063c2148078868b06540c783450666086c5d9802d00ed02b601680ac8ca70cec1a2879d0ca6))) (q (q (ReplayFast.packedGroup 6 0x15e02a829d00ae1d842e98880853b0aa4301829c8553181c1ac80550ec2174c00082a31d5d015e1ac80550ec2173c2e980570146029c7348e650902272a02ec39b081d015e02a8057014e1d842e98eb080af0d6400082a9076e0a8c3d0835900aa1d842e785cb0ba6015c004800f00ba357c35589b71aa50aa61ac80550ec2173c2e98009001e0aa44de8ed0855301543b085cb0ba60aa45e28d591d521e944db8ece86b31d842e980550ebd0aa64de8ecc853b1d842e980551d69017602a87610ba635743d08ece80ab0a7402a87cd053a015470c829d0ec2173c02a8f25053a01542fa856f04ba0d64154829d0ec2173c2e5805508be037c0df805d03760a24149824b0dca137c3ba8f6f0d96130454f405d81be070422f848104ba0a743b085d300aa3bdc279879b00123eec02e877289e7207c43484f28adf0d6414e87610ba601542b780a70ef21ea43b94779814e0974154829d00aa1b6c3e48799001e3eec2408ef48ee733f44e08d188adf0a7402a80a71e3e180c12e829d0ec2174c02a848101be41bc08c81bf03da00240dd805d052634821acc0550ec20a742e58f2085530a7402a87d4853b1d842e7829d0552213c05b87ce85530a740538804853b029c14e8e1d0f16029c14e8e1d013e0aa40f68d090ef20d62154c0a7053a1d842e78f3b0fc2387404f904f0f9200243c08d6b1f261de4684429d8ade1d842e7829d0c060aa41cf80b717863cc2154c29d0ade1d842e785cb0f4226d420187731c3e388c69d8481077a0aa470447738f421d842b785cf016e1dca14ec56f0ec2173c000829d054602dc7a4429d8ade1d842e7839f0f7e0a7470d47bf816e3d245c787728adf027c3b080010ade372415187bd137a370a2b7c09f1b2e15bc3df40b79f1612d405b41438b5613fc0a181f4939f13045ad47918a36153205bc48104ba412c4e68815037e1e4405b890690bf003c42f49cda3222e7482549cb9f2e30fa1cbc39b072d1de63b0839f0ef23e2a4e3cc3f16ea234a1fbc3f706d526f61cf8bc28cd7002470d453b8a7619ac1c148f980123862219c585022610ca3bacb970ee913ce24086b70a1a323c3428efb0e2a1c5c2798efc85af0e0c82384fb11f225a40e482d68c7b102c19d863d01cd1d863b089bd00ae25824dfc0091c5126de24082a88ec3271c02b8ed9136e029c05189bf00ae1d847888e7b0ade3c524e4c00f1c2d199e5c784290ccd271e00780571c2d270e0078de683cf079c35b49c18382037a4dfc057136e1e8478749bd80ae3592154c603126a30fc41984b5070a411c1c48403055241723acc1e90eb126ee28e86b68223080483a40dfa3221f2440e848101be04424dcc607178926de02b80551e19153e1ec854e936b0e0c2e08001208e0f5c11083d290bb21742fb48378a4605b2361c3dd16760d6c23d8389015503e636f88370d860c6c07c40e3a08e0e2407149af8d361a84281913293571b2c5438a6a9353060c12b49a7801635924aac31902fd253e105828d1309061e0c382548aa73e2c1cf8113129e0e0a13cc2790aa502b62e080ac894312844aa4975855a25d2043c60d010d0d262e883488def182437b491f873e062205ec48101791ce648f873880870004021427f888e09fa4acc60d15911aa604e86a8925b027c4ac427d8b9624b212dc27d04b525ce04f89728d6709cc35946458b9a19120e8c5cd03a11bbe04f86ee8e0b0bb438249578ab2255a437c50110dd02d605a8c5a90ef1b7c2e4869905e621da4d2c6c30b0e1b022cec59d03711f5e48687d68b231cec1a88007003e00ac89845898d8e1b042c889890b1213f40b6425f84be007a4d1c44f0cbd26863a2866488b713ec22d816c882f01e4215841684bf05b427f809b0486097a472c8e51be926760088d209337003c67947ab8f56266c77d84bf1e11266e26084c51de9264e0098eac9323003c6fa47eb832611e2264c4c90fd5105e20b816c90270c7c188870c8ea7161c40947358ab215f40b645bd9c7600346a1446d801e38ea055c46d169202aa297c5bd0a5e05b234ac6030e690dbe1d6836f0a0a007a231c46305261d4a14ac57d09c216ac2a0428d852a0a34062426784ce09b406242878a6e449459882cf20aa1a54882870f0636183c143817c931f184c29983ce931b253c1c2498b805e0a8a3bec3e311e91da63fc881d0ae91d8e30189350cc61da205ec0bd209d04fe15a813e8bbb03140f881dd0351071e2ee81c6883f1694308841e86bb009c046835c894b0d3c25246bd828e40722f9c4190822109c35e823306e101ee03c85f300f5194e00081318b9e194a020c77d1f3e01041af81311325142e6cc8da5097a367220fc41f0ec50af628582bd0dd11e5604f825680e701cc3ca8f3a8e0b1c143bb49898b4a16cc26d4987882a0e641c0492b87da05b22dcc38f0b710d161c783448317062c89449298ea610ea202c0a5080a15a23abc0310a5616942d08756924b14ac2d285a1088216143ab491d892e11da471c4112071236e87491330d591eb612987538306434a154cb6b055114463019116862b1b0c36083150ea5060e173851108ba060a3aac5cb0ad11bbe1358c128d53051c067461f867e3f442e08807048a17f2195c02f065516f623c847709e31344277c49102d90f868cb8c8e831b027c2e9818b84de061e4a382528307) (ReplayFast.packedGroup 6 0x424402e8957208d115626a84d10996173c24b845506d205b240ad0ff01891d963b28382902312cc89548058876251c85e47f38046219c2fe47e18b921f923e1c525122910f60b6841308791f06205829a883740f41cf805512b6408a1d6c3ad08351eee0c18252826f04dc00f43bf88020ff424b848d0c260efc49c47b1818a075414b47818afa21ea0bcc17900f11db60078e348ecb132c199476180263862395c44f0cb11bae0098e7c8d7f002c6ba469b801e37b232dc3a302d9104635f86eb0d8d0e364d88f81073e3e2c1bf805508220e342c8446b913e1074017846b07a1045617681148c8f191c24c819106d5063e226818e86ff3e047c5841906fd168e24c8bac86ff10441bf842706d50a8e02e82a28a5f029c06c44fb8a0213ec09d44ad8b42168c25643cf8a460f5446e439b87361f041b54399892213c43f5852f0af20e02151c39911c60f3c110841905450e6617285c106e212342488385073221f40b6464789322c7a1b0c44b01ae11cc02a8361131915c67248e430d96391a29cc49708e513be27c84ee85cb14e426884cb05ca10441bf84f106d514e681c84d109960b94278822111b90f3e4718221079d14c611e8b5688b70a742b7407b805e01ec22d8382828713ec27c81428a570eac049801e8a533ed448144558b9e1fdc2b29090883f0e7c22983db06d60a9c0fa43f5892211da09ec4cb09a20e7c20f816d07ea025c24c813d02e1107e24883f686d30e6420f836888a70e641b5841f889640e2083c10701a9106e1d5816c87b70154812435b907219fa1a5c2e50922263c3dd836c85cb0fbc495416982ea05a407a42a387aa05b206ec4c104ba120406e904a839b20443c041c9873e07aa03ac2e50546073403a81c9083618444c5835107b612d41c1838906960d6c1e783d9001235d46a7864710ad0d6e22f857d12d200240078d6108ba171a1a5c41b039201d40e683db07060e2425a8de519ca389c42b88151f3e0fac1ad41cd80ea117c0e4841b0c220a8c20f88e3039a0f6c2b8834b073e256a20fce17131611520e6c41b07b60e0c30881cd079d0a8e01882a280eb01d44c587f287a707b468442218a5620da03ac22111b201d415142218392106c308822107a60f3c015852b0a460e0c1ed84fb09aa14a422c865a84430f6c20d838309a2114c110886f08ed07360e682330b0e107a294c16d080215f41e741c988a6072222ac0091ac9114e00082a28393106c229861107060f3c294853107b613ec0b6898f0392137207dc53901f5114e20d901105ca0e0c1ed84fb08a60e7c34d89170eda115426e469b87060d8434d46b1801635e234dc38308a6157c20041cd883640aa0e5c1cb039a031217ac08d05e91a4e49390d916b5169e13982548b371c9434d453fa04a1cac1b6432b814e0caa281c5c1059a434c85e831b0d262e2a1e2c60710350506286854c80af1d8402b410592ea06a2035c0550b820334140828f05261efc035907503721aac0a08d031a22342c2e78d0f078a1c5c302850304aa0afc20781050e621362281c259232e1a021e2c2931a22015467c8d1318260bcc0df828100aa170460982c90dde1c3413687311a1e342c67086cb23221ac443687c2828301ac0dc81d3019a0a3c35590750f7e0a4c02a83550baa099c12a8c13057e1d940dc81bf0502170467c8d13020a181426c883b01de166c682406b819a0154035814104ca0a3c1928d13019a0a0414981b500d6015412a82bf02822e5c082c0551a22339468687dd110e143425a84c102090506672800919a9041623c8d0880d701542e1806b000d03c6281813a80d7033412481b50f7e0a4c144828f00aa170411c813f00d603c4139826b020a0314010820d04160e242d381410a7e0f1423a453f819a0a4c3d888050a7e339c6748cf30fc233b229fc99d002214fc68c883f1a291ec606682930502172c3b287b1100b336c0068d1e8ecb1d9469547b1900a1ec4674800d19a12016690800d19b91ec636587b114d613042628d188f6321ac41980110bc2198c68e41418f620502035c1750a1216cc03588ee8f7f0334144805505be30540e787bf100a09bc13481050a1120166488b2304a91e863d080228ff7015406c47e188fa23ca3e7c0550e750b7e02a82de8f7f30540e782388f53015417547a181e200fa382c05508ee172412a87050561120e13383248473008c00e806b0472120a3ccc2570e221c3c30787b882fb029c196833905920aa4387860f02f917b605385ed05e6304a3c5c4bd13c91d9667787650022346a3b2c0cd052634a41408cef00aa1e2c69387dd096a13043b2478b99de1e943c540ef874203ba0c2c5c1018a091c10681b9122606123b2c0d91a4903be3b2904681a709ac4e240cf80aa170c13780d304aa03bc067478b8012336235dc47d06f1146623f851d1fad055e0ab855d12290ac6053847508761a7415886bb0a311e063fd890887eb0fd41b547798982012a3bac9a904a51dce1a7903a85670acc4134761855a0acc21d475f89f6136a355c1d7037117d602a82af056a094a2b7c35120b1154e67a802d0052334a279c5c12189117614980cc881f1b2c8a940cd88ba0154066885b04a50d6648f8552864b304c12982ab85120312154c2570e22095417982ab01890a7602a83f11361015e0f280c480ab015c02a83250ec1)) (q (ReplayFast.packedGroup 6 0x388a24bc4b10b4e17243f082cd0e061cd44a68296861b193400982af00ba0c34478804c861b14dc2e4830d092d19361578898809b3c341a685cb20023c8c80d804c8a97004c78e45378c2e12a224bc4970722004c6e044979b92182c009854b1b810e763ec87de873300a48114287a21e14dc14382cf0bda1e620a8c22d10e610442d3827302a10da67dc85cb0d9e0e743078369092e123446083990cd241f481546418c1e1d144d1890e8c6f37041d48dbe8c3f16143b943078e8a183c18385b58e1a156c39745a387b241222c3cf2307523c522c0c60f1f71153e303891888e726c4239903c893f2e2c12a447388f6153a1ebc91f093d0efe12e85b482d714cc309800100aa05ac1eb83bf07de11cc0c890248aaf004c78f44ef80223392253c0310146129a262c0551319129e1a8800689433ab403a8eb488c30144760410788f61184083445f8a660b8a22ec1c112050efe1f6855f0a66117400083be88bb14cc48e863f09de0ff62c38938855f004c46f85b103a9056e37782730b4e12c40ad82cd055e0a5a17dc1ed0cc6180c0744205801616c417d41d580160d1a06bc91100aa18fc268853301ae245c30983510fae1b5c2f641a588f61aca0c7c47f1225062616480c4827b029c01c822d0b4e0bb43bb4111898a2d6a071c46308b90176088805d031e038c22f8de508ba1f12071c05d031e118c740405d8a7239fc02e8111031e038c751801f09423a72071ce7f00ba04440c480e3027a129c088818908be027c5ae839f1f16069401f40e39cfe23cc088818f027a038c73485cb019a399c14089cf1bc106260c78111003e3a02071c45f031e39fc47981111cda25bc73481d51cce014408f883d1b4e100c071818883ab0e7413e8da712821ada0d2c5ab0b660e6c02183fc81bb155c387405d8a7204440c7805d08be39fc09e80dd1cd63a7c0d280b71b55069604f86ef20160e7c0eb87a081bb39846f28e87098206946d489cd01ba06fc40f8e82834b09f404f81a505021eec3ca413d88a6044202ec63700b904d627084fd0d31017673e8e7f031e0754088401f814e1eb4297805d069a0fd41cf826102ea0e0c00f8023048601b409e813483ab3a04053852f0f5a12d40ea828108aa08121bcd0c909e20652102c6070409069630381a4840b069474441d5873a3ee481581d51182049630f8124822339ec1028111031e39fc320837900221bfc6f74379a0f2181c1bc8e84840b063c73f8e7d1bca1dac3d28607040a3a12289c20b20ad0de6203851306f211847d5423b83b641d411d83a72022172432685fa892b146c4d941119d02063c2318e7b1cfe044442e887a8907149424a444f8826091a208c27309361c120d2ce8316b63a1a088c8670222069474643a5857e219485e41a58022379a088c867034a063c4728e7f11e63a2c73e85bf07ba20f4407885321ea04446a790791d09044620381111135069629c818f04763a040d28e7a83ab0e942e480a7201614bc3af87c309a20e0c0b6844f0bf6075424141a59bca06843e181a50eca1daa1eac4b506c30a043ee418f831e39ba0c9c407023d063e37586c3031e39fc7c5839f096a0e0c2018607138d063e375869b10b61b0c2d184d508aa064c1b0805500ba0e148238411031e124458d847286c3115426a80d708ea12342c0912a8327168c361885b08aa135402e8385135a411c208819306c20f540c745818b02104242dc98b0d851f160088e7c862b0c5412b40f981f211e2374cfb51f851b0e36189c28ccf199c1c846c39cfe1b0c42e8e930dfe2372361c5a30dd239fc42e887d0c0e3e3436185be8f5326b4840473584e6169c38188e08dd31a6c3758e7f0b461ea41a985c70c021f144e146c3908e1fe436146b39f5e0dc22d1c85b1cdd145e4408904894f128475080b71b5912863068fb71f8e0e7c4ab42798b9e129c3598273013e128413c86e888a7173c33941eb875e07aa1fac5a3093202847c584530a2e134439a83f502d9241624c892b05c5220605385a309320b8c153813b09a21502436c40712b1216e4c8898f10b6220473f834d0c0e3a0c436884503821dbc00786dd120639f467b800d120921b64ce86071d0e3a0c41e81c1108621b4493800f07121b741c189ab08060a0455e825307b209641b5847b07c126762e786eb0ce73e2c1cf86730705263e440898b87521baa29cc6371cf90da61b4819488ab115429c4989875a07d24a3c60d128d255e4ab838492d30f7c5ca4957896a45624a3c4bd22ad24ae14a813a92330f7487a491387be3ec2482cf8f1a9d23ce3068e8a91df0f7c7d291151f6123760078de888931c5422448d988f6143448547658eca0e12440c8670dd639cc0088de290fb004c38d8e9490f73a0c37f8e7c909f213c41d4869801e3792433ce7b10bb1f4473f485b801e3782427c9190b7d1d7e05381a48c6703342e3445d88ba0d62056c6df052618cc4d289890ebe02b442e48379f2e2d6a413c5cf06b1207e81581b90c9a24123c1d00b09051a16149877481c306e40dd82010502038459e87dc8c87099c12a4597837e06e40dd82010502165a26bc0850e2e0f647ff8684831b0634894449f873e044e1c2811309ae127a318c5b307f903960f190110c864374318806d01c91c1e137880485570a3c155465386a6194c13046c18d821c1c3c145398a72) (q (ReplayFast.packedGroup 6 0x22341e88cff1e0a1fd4781817d01090f4667d91651db10ac61ef8fb111b23e92153c0a7003e240415881291dba01d476c8cfb07d605f477088f51dc504a6053801f02520a8c017841d0a460a9c1e842b1814e007c48083b702520f520c2c60711dd05f60f68ea48253029c00f834f0a5e24a413282f705460a2414785ad0252031415881850a4a05f2158c26709260ac21eac6071db223bc67d407b87aa01ea227c0a116b910660ee81aa80f7007c017841d0542227c2e084d100f6148c24983d10aca1fda1f2c829003d0f5605284fb0547036426884cb0546007a036c06d05bd0d1e1ef878c85cb18bc3268b5b0fba3d4215ec0550aa101b61c1806d026d0a8e32d8764848f1ca43554023857a1b8c37281e1004508ce17282a3070a411c20c823281af05ac31f401f81ae091c00f80a705d60f9206bc247003e35842318d72803f091c1a3801f048e035c03a8d6f014e358429783d50ee9035e03a80d71ae9091e00482470d0d09e645b86770e9d091e13c801f08c622740538775050214bc25a80750012091a13cc279003d104e03a8e1a88230024713433d867a002c2f843a38a0e17e219cc7671c01007e00f878885a31c1c3df82d0820b1efc2a84101814e43fc383826f0a06094c082821f12ea40cc08042e98882204409d410584de041412942d18e0e029c137911104a60c3c14b83370bea0b44354821e83a7182c3068f4c830b175480f401f830a21e400f4185801e007a04cc3dd0109007e4a4852f0996156c05382eb030a10440b48455003e1dd414084b501320ba41238e351cb61f046a440998a5e134426580a70f061f0c0e9816d0746026401242e99292156c0c28455003e029c3ba82810a5e12d417580091aea35cc3ee87d11af9091e71387dd1c410656144828f064a03141798920830b25241db801f014e1dd4140852f096a0bac3a08711030a00246b88b5b1ae506167118b5b1c4903be137911119220ba4168401f929214bc26580a70eea156c00f80ef0f061f0c22740ef814e0bac3ba852f099644cc144828f01de061419c826d0f6642f417689af0d3a17042498632830b0bac11f80c5030a1a6412384930825007e4a480a70eea0a24147855b069e007c80081950baa1aae5f38814803f25241db80a70eea0bac3bd87110fa20a0429784b50d56007c3a246ab9292029c3ba82810a5e12d41758009003e36045ad8d7e841b031410686aa8e8b38d45ad8e328e6b0a241478be7050a031413482548823126c43984cb082212c413987e68e5f087c14b471d87be423a349c1bd03720a040df86928d4f08044b8419592ee432402a87fb09e206522cbcf8d14061b2c39982a50b2e12d45f991068c8b174c33940e58c8a039232bc3df0d4d03961a780e5000d18ce2098656869712341a5413d882204f2089c05502250ab615687b08b230d3c31942a9873e1642118c90d0551071e11881c682531684094427980ea035a0f5c1eb04f113c624684f0828716cc0a14325a0160c921f7c0a712850a1e051828682a3029c0a843cf87de0f3a130c35304c11a9e30686a68073104401c44b1813e12c22d3c09f0b4d0ace11b82b2809b065c02647118ab635b435ec0091c3d19367a38f410fba3d122adc23b129104a62ad8129121517c60048df889f702942938914877b102c1de44298c0e06921bcc00f1c0107560268ae482b73e3c681404d801e004c0ad87710be21af4214804d03aa38647108e1f171e0e1c0e0838909f60de470b864d07be1c0e0f68aba8853075435e870302b60134726842905ae0e42381c15b1c751af638183530d7a17c40ea80890382205a381ce1d02b7003c0ad46dd80aa06920adc01302b61c0c31b86dd00aa14740d28e190722228a386c51d034b06947e5470b80aa1c72382c52b02d91c0e00982af02b6003c71c810b1c56015433946eb8e6e388235ec04d1c3d056e007815a85f71af4325415b8026056c2f881d5055e38645ae839f005a2e3c02e88a31789056e70b82fb02b51b5e28e805c85f711442f8415b9c2e056c2f8804d03aa38641a780891c3e0f7c0e082fa8ccf14747ec42fb9c3e199c17d8e2082b717c40ad8d968d9f2f1402e415b82b6075470c864d869e02220adc04d03aa056c01690230c99056e1ef82af00ba14747ec80350362056c711464d9e42181c0d945f1855e386a026c01300990d8e2f88362809b013432688df001e068470b46c383423c42326c3a911bd18de0858e168b0f003c723456183423c3a092c83120220e9c09244d5805a2d72236c25916611056016814701810136009804d03aa00b481188de86d334244808f1e82a7003c672404d8026013205cc4151f7501360a9804d055e01740ea83691e3a0d347c78b0f08f6194c2e589770ad20da41aa85871a0a18dc792860b0266097405c84158f2e3eda026c013009a054c1d4846c82a7004c02681d502a619344189011074e403c7888125882a1d9426a81950a4a24542b086c3024a201a361c70b0ea61c42326d0f302a719340ea88df2022100c20a86c3032a11ec0a946c3a022100c0ea89011062013445691651a111ade25e8a2a8d6712f425f8e348d37004c879409181220072334c00f1c910c360078d9a81133e3c672404d855e01741868899011219a4009804c8cd309f44e440898112125e00988de811306c424b800f0112) (ReplayFast.packedGroup 6 0xf1402e820902420b12104c3c50d0a08221b2c3471a090d167938f23110e1f2c15f85a71e49080679388871e4507ae0e981eb0f4a1cec02e83c504020bf65e28f0e84031a1409241eb83a603dc39d805d040207ac142c6211e1907ae34b82810d0a07ac14282fd05aa3c9c70c8f2509822d6c05f8f2085fb0bf4306871885fb1e2c3cf42859e520a1419c8011115d0a1619c86b7050908061e2868505fa147c1a282011e4d0d163c581939e66064c7a542fd878a082447382c5858a3dc2104c3390a3a1adc10442d38e323c72161c4bf097a3922155c4bb1e51074e0e980f68117130404541d384ca1dd406982aa812302447ba86091ee505d679c88871e79022e1ef808a81ff004471040f781ee1e94342873b01fe20d41b98f2b024a0da438e8f1081ff03dc39d817500ba1e94057c0ff0d0a3cbc7998f350eea0a040578e1a82eb03dc39d86850f4a05d46e68dc31b9e365c0e9849482eb03dc34287a502ea074c161851b05a613544d9868510fe3c62169c87f09aa385a161c1d31ea6389c16184d51e3505d6342873b1036386c79982c309aa3c3a07fc1d3178903de34280f71e3e1cec07b8f291d5a370478e8f270a3605d402e80ff1c32137c260915911a220647c7877f1f2634120bac51b1e4e3ab470c84c122b220742678f23042a1a5c5cb8595051e06fc0f38f2504ca05d2162c9b31c7d03de34283f301ee1cec02e82c50f3e235c25d42c59e663cd43bd878a850b004472f420994523dea07bc6850e76137c1f9802d16ba03dc03081b106ca18bc10a8697172e165483a8265050a0a3c0eb864305a601cc19a834506ea12fc5668a8305fa08241ce82c486eb389445788fc86cb004470d8e251c4e21b471043458022390c6cd8e491c5612f41a243398022392a199c6351e1908064d98e18831f3e3c6844175850a190a0a7c3a30bf504063028f4c804b16cc1d8809302ea0092038c90319c101b61ea8eb100da0ccc17b834f00e20de43058daf05d2040467c8f8f114904060c78eaa80e301b4199862f029e0bdc757860b00e236bc7528eab08fe0fd411d82930d0a031c0de810b00ba08046ab863d1d7d01c6757860b1b5e3a94755807108fe0fd2038c60b04ca0a4c34288e9018e042c038805d1b620b241ba851d08c101b617b833300da0ea419c8ea51aaa3abc1de8eb280db0bdc080839707ae0e7c036410186660bdc1cf8100867b16942d984dd130d0ce6199862f05ee0ce41cf8f8b08660e0a19cc2f70666038c09243338c5e0bdc1b2814e815f13040578856829f3ac4199833d029e0bdc19c83c7076e01744b78daf1d76100443f8eaa880336bc0288eb70b9e11ca1e3c339029e0bdc6d78ebb1d5e398428f83d111623aaa199c14f05ee0ccc1db83c70d9e028c3428ebb1aaa3ae46fd840b09821a321e3c333076e053c17b86cf06730e3417b43338672053c17b83c71d760ba47308dfb01c6147c19943a781c60e9a1e3c339029e1a1475d8eb91cc237ec28f89b2874f116c0944339874e129c19c43a785ee0e9c75783d105d10e9e39d8eae815f1e3c057438d869e0e4a1b2c6130542224a10ec8e307a20e7c3098359070a0e0c2c283a7078e256c1c68365037a204c10e42458b3a091433843f59bf6046475c43e58a3a10a21eac5e9003e3ab21e8c7cf0ce50e9e1a7839f098a001a199c9b31d710bde2f48eac85d711f436c42e99d56042c75842e592161b4422042d18a6a11dc23c84f909c216143ab42a3850224a20a8c48d0fd504f60a8813c851b3a9c6ff80131d4d097e1cf81c9093a04dc22b809b067e090c87e890682530e7c00f8f8b02520e0a119c05506b106161f1808682d3007c80783a7202204a62c2803f0b6604a203dc51b00f5052638e8cf88287052406a412989fe16ac12f4125873e007c080c385070616140a184dc81b3102c8a340918c1a182c7bb407b87be3f5a00fc01f014e0baa038c28d03ae06ea00fc07b014e007c0388b250466107c1cf8491091a0fbc199852b09e20e0203dc3f500e3024403d80710201024600f80a7069e03647c7807b020a414c39d80911dce1db4334899b07be003c72f878d1be904063ce8ee681b301ec0948ee70f3a01ee09281b101b2007c053834f00f63e3c072809120a625f439d82d1020212d444c801f014e0d3c7c782d10ef6003c1588cef19be33c40c28487230e0f82092c07b01ca036400f80a7069e01ec7c781050122098439d8edd003e029c1a78f8f00c204940b489830562154a0b4c2b11a01040600f844102760ba4291846b09ea100206cc9c905c9024600f80a7069e3e3c08090ff12fa036415184cb0a4a17b40b48799059a1cbc1298263018a077404842e5803e029c1a7807b1f1e041476c42a78b92124c13686a0830b33bc5ad8cf0824b225c17b81d280f70a9c03d900f014e007c09284b5106224041f280a705ca0f440c28f351c36230c79743d19a2633944618d0c85cb3c5478d88c31c2d0a0e03a8f1480f70a9c1e883d508aa0dcc2688ebb1bf6181414186d9056211ec757813b00f6128425a82e489a313443bd86030c0a01d47a644d183da0fac05381b311de424c7a38f2d0e2e01ec7a14455809a19ea1eac9c9054d0f4615380a7003e24040a942a7854e0f941e84071814e007c480807087a3404420180a7003e403c092883112020d3c11d87410c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x35c43f08d6d0e6e011a061c43722dd02be47c80091c4a00fc057800902161dd4140806f1c4e3884399917901c21f7449a87f9037e12d47c68fb50336411c1c28a0308060e24311863a815f0024712803f1c32184c71080c31c461f84057804681871da4061823b0d79038e00684c6807f12e401f40bda0161bbc3ba82890419011e48880550ade01aa01fc0bd1ace02f46b280e302520e7c1ac8f8b05be00fc1cd84ff008e05c205ec8f90fde02f4450811f0012104a05ec0bd0821047e47c811f0d0a038c00486370455047e0a480bd12c21fbc1e28175078a00240948e1b08162f1408f805d10c22d7a0bac0091cba10c47224149874e258205ec0bd029223e4385900b0c1e17ac1a78591051205d42c0908320b6040419280c504b209245c586ef04621d2c2869109080619540dc81bf033a1f2440783c11eb63d740f38dd282eb25842f5860f0b22419414080091c3e38947118e1b0c0e20da0a4c149017e25820a4c0bd12c223e441380e30e82052479b8f391e763cf479586a70d2505260718741029201740518b5f025105260048bc51c35049603a88f8817b02f43098fb912c102f605e83e712c102f630980bd0baa1f944df40bd817a23e2090c6071d5d046e3028eba82331c5c3b1403186a200c485641018c0e3c3a06bc4910a66035c1fe834a81ef1b7c34c8877047d037e2e085688187030c2df40bd80ea0872057c6eb1c3d022e1a9888c80bf017c39d406f8c060402033c067015e01bc04586c30d09022e05e806700de23a404580af069e03dc02a810b0b8e385c063892d0c320a4c0ba8dbf037609440df826701be3c5a07bc68500df01bc05780670d8601bc05780f70116019c2d887a50e823ce478889010b623cac1ee83d31a1225a43e48851033e1a5412c8f370a260c9207bceb100df019c05780f7011616c43d2874100de042c70b8f191366028c36b406f817a019c05780f7011616c43d2874120161dd4144823b04ca240412283250f0603141fd82590dde0bcc19a807302320f74582806f20e1046678c81191c2d03de05e80af0116019c2d887a50e821584787823b12023cb40d98d06817b022c03385b10f4a02bc75787411d560ba44808148811f023c2bd40af80ce038c04580670b620492033c0af0116019c38580670146015400280bd05ee022c3e68e191e4603dc79388e90c320a4c2e38175037609440df826701be3c9207bc60302163c3470c87cd00aa130449a81190b3e20cc426847b1e4a0f6c1b8812107120f640d18f2080cf019c34b828101161cec30782150d0a02f47938f1d1c32130430380f709b21cc48ae40f780ce2e5c0df808b0c1e1a5c342900b017a0bdc2898581055a1e0c19282c90dde0964118819d0a1a1f2440e833308cd019e34280bd01163c8c79386031f523f1c43880f71e3a386426089b310c61434033805c81ef3c8c3428f27126a21343018613005e03dc4258e1913661434221888307b2108431387150fad02f6045811b000a0154800811b0146062402e8741021618842df881d101e004405e418980aa0014327808a82eb0a4c0de81bb05921b0415d894e8243144c02a81750422099c0c481bb05020a240904189836a07640c4825082eb01540de908705020a3c1258121818a1c942cd86a10d9211ec232411b82360bdc04581210c1e085426c86850f3e1cc45cb81bf0d2e0a0425e86b510d63ed434482150b2a402c609820c8243022c17b811b172e06fc30786970d0a402c2898581055a0c9416486ef04b208c4286819d0f92207423484bf0d6624dc285411b8d0a1e7c04582f70e761d0441d8fb50b7e207425e811b00ba218c38c406787261714033411ba016415459882cf005a0a2412c819d037e06e410580c505e2283409640f78d0a144c0ca8774817b386c02a84af0a3a168a056c6950386208a048c4070aa9022e048808b017a1b0c05640bd811601541ac80ad815e0246045810b01221e9405680bd01ee01741e282fc81ef022c05e8091113e12d41508601015a042c07b89e51cf503de0858f1a817b028c04540ad812208cc04540918116042c056808b0146024405e80f702420b5436e40f781223c7405ec0bd01ee183428d86dd011503de00880911c3502f604580910672028c02a805d0a3a1dec0d240ad9e1a046c04540918116042c0ba808b00be015415580f7012202b41f88fdd032611ec70c81191e4d02b604882ab01160bdc0fc88550146027c02f80f700aa00143ea851f1a0a38643e689b3026602f47938f2511d2186414985c7015a099c336884b04a20eec4b340918116017c15580f700aa02441f88fdd032611ec00882d911fa2252048c0f705ee024414981bb037e004441d852919c9024607b81990f1602420c9c29309ca06ec15d82f5130905d6786811b8216188207bc609020102463cf8f2680bf085434b805f08461844517811b0bce2552045c0f703a6022c0c989010f4a1cec048805d0d0a3cfc79c8f2b1a123cf429081eb1e76169c15f817483d71e347db883d07be21c44218f110b2e09f479b4193811602be1f98f1e8117074c04587a50e7602bc02e408b83d6074c39d86850326085434b828f06ba08247948e191e3a3c9c0458d04841312ec0088e25128e386a0c9c68503a61cec0f580f7078a082402e851f068a0f143c58685032508260e986850e76) (ReplayFast.packedGroup 6 0x96405385af08f6007c104420b9a360f84690420981da3ca2102ce8307c23a2206bc5d301ad07d601981e712fa029c00f80131a0a37047868f25090e16dc1f5873b06be06943f841eb862206f20f3c0a706a63e3c0da41d9921612cc0a441c9803e1662047c02703e2023c06241bd818a07c420c41b98596095a0ccc00b19aa1b646b240cf819e06620c7c1e322061e4c1ff801d088a0ad4284416b8392385a0a9c4450c95047602a85c320a1035e0f19103075e0ffc222802081a705ac098816b01ae245a067c02f0f6902ce37a8d44803b06ac1ff8445003900ce019801f092d02861a985c68133389c3ed8de48067021404c8f11006602840d0873b01321fb2050c5570133079c019800f02160762020c00d1ac900ce4c0803301321dec2e680550b86010404280a11e7e3cac78883dd1f1a1e342df880b1d021fe41cc818e814309bc02a8255057e00cc2e68085014202cc1a0897904de01541298255061e3a2c06986a90bea1772059cf170f223c6a050c26f04a6095418782bf00661dec0428f0f1e623cd4796847d0e2e3edc2a688490a3e19fc73f86cb01a6028204cc1e704de06bc0f480cf01663cac04c8f3a816700cc3bd88990a3602ca067c03303ce3cfc79a871b1ea102ce00787cb1c45011613d81f3035d0106019808500821dec2e680b3008a34247958f370dfe1c7478f40458ef601141ee80cf1a1e1ff468940cf810e0bac7a840b39e1e3c440598d028083079c13781af03d2027c01980cf104a342479583df0081033e0f380331132054c1ef81950c1a146c0b3800f1c4502ce0c28f1a814309bc0f58f32806706c401980a10166184c299894b0c7e08b424180a10e0e09bc48680cf09e610ec2fa811c834b004c0ae40b3802600cc04280a1003e0574059884f1e1902ce00780b283171d340de40b3803e38e2019c0b300660814059809f00661cec0d240b3810a065c019809f04de00dc0c58b310b9a02cc2e181b91e223cac1ee88d308060b5a0dcc8090b7e203c3fc8f55031f3cdc7958f1f0d22063c0dc40b381663ce4404800b1e2235ac480853b07f61bcc79b8f2b1a120f7433186d90ec619f454c40b38026257a020c041107500ce0fa81e722520b341378b310216094c01b86ef0066240439d821f018a02cc1048741041e0ee2104c045178a3a1c1758cf6808b3cc41758d068067042c137818b22520b3459886ef041200cc03a8198806709bc81180330bba09d42fa81e1008908261378b3110ea042c01b8209001635c42b782eb19a908261a0885e83eb079c137818b1662004c0858037010a257c3e785b683d725cc2ee41e7810a27220c5c09f0315076639d887883ab07c40d541d38c0624d43318833109a18a42f187150d92419a0e4c10b1c39070e3038d06837b16d438941b99e22153c6b541a385c614b42418499163e117c050801f069a3e3c1d681c8810b021402681a30ad2174c00f899283470214026819d055e224c1a681a3212a017409081b9178a07520dcc04d055e3aba0d1c19d002602140268eac833b191424b4199801610da0aec6071e39037e48786410d5d034667b80911d09030e1f18a14810b021406185d30ad1030e04280a1069a03447c78085003e06c414680850932028448580c3027615f406890530a82157406a82590ad2172c3bd850d003e06742a540d181a200d404280a1003e0d34009819881a3030c0428499027615a42e5890b0afa14340688527075a0dac1ec81a31125034624c813b121615f428b85410b5a06f2061c08501a2030c06f81c281a3021420280c30932242c05080d102ba06e411041c986d607d41c58546833b004c0ce41c387e2191c4cc41a38ef620ec7da8fa5034506f624c80a108ea0b8c26684d302da149c019844e83730eac1f6836a833b20ec374819c836b007c2dd41a5801e16f20cecfbd1a35046e00784c8810b02140cb811a810b021424b41999a0a3e3c2db4085823606640e4807500de116c1cf837f08360f6423d83670be60e0425a8c3f07a63cfc0428f3a8207094c0818254833309f408d81c90332067479f8f2b1e7634241e9858e83473cb422e8d06833b1dec41d8fb5033a07044818d071142344a0cecf2d11423d1a0ccc09f12021fb404f89010ef60d341e6805d178a217a021c39f21920e0c7c584250086109c1fb843c831b00346b640d99e3a3c8c06c8d668237063408d4195801e389a0c9c675070d046e4c9889307a2224c1a6909512de046c04f8b248237046c7578fa507c633e20c4c00d1e5105d60d681ab04b207a426b404b8146012a0b8c01f0679052600f82e48183009c06041438e4e0a9a094c09d0285044e00f8112824b238c154411f803e1922070c01f07ad030e24883ce815f1e9401f406780ce00fa025c2cf093d011e28d8050807f011c01f8d54808f222c01fc03f008e34ea01fc047007e004400f8d66808f003401f801f11f100fe01f80af1ad500fe01f80af1a7500fe01f810b0d0a02bc6b98047015e030c02583231366146c6ba404b818602bc01f80471ae613042a283dd009625145b98d7100ba2f6c69740c3815e011c6b440af801a002470c803f0fa219ac023c0471ad6002470e8047808e12e403a81251acd011e25c803f02161a140578d671ae600fc0238d3b1ade1304085877506c235d2023cd730c2635bc69d84c10186)) (q (ReplayFast.packedGroup 6 0xbac6c3404780261212011c211000300042e680d703c6039401985bb0e7e063a00cc5cd03be06ac120814e800300ac01981b100462d0c2e88271041e035c01b88ff035e0004023812b03e20b3424589af02b2012c0a286ad21fa006402985a88033016400c836c8097042c4e440478056008c01980b9008e09c409185d10692035c47f81af03f609340ff906709161b8435c80dd0955011e0d8802b004609c409185d1022a40045f78787047a086c01b8001168602e41a480e116ae44340fd848b0b3607fc35c84a30e1e14f42c1857f00fe16ea011c0330172011c2e983350056015487f804b00e602d47958f331b863cc47968f0f0d96034406f8b311cfe008c42f40df84b2098c0d3810f0dca187452b40d18b7e23f43fc881d0aea3c7205ac0470ba600cc05c8073009600ac0cb80d101be181c1a084511b52372c6e380b51b99037e404832681a301cc78886a302023c6478b80e7016b11b41f0402380aa170c7c78155038604cc011899e8097011c2e980b900661a9405a807301a21d040258f2b1b863cc47968c571e1e167c028856b22be3ec4273843f071e0fa408d404b81a21d0402385d3006602e4025834301ce037c29b8da881bf003c06f404b81a2012c02340e79e2e36fc2ec8e7a81bf11fc38d84a91be5012e2e0802b20aa012c08e87b90e8e1ea42dd40d18056011c02a90ff060e0b340688253051603140ee81a9046a037a068c26301cd011e01580b9006606c40898b31008e03443a083431132003c0d28de481a3035c0d781ad01a204ae8868531065a0a5c12840d183e207cc1668152808f22640158113022a40043a0820f02462cc405c803301ae06bc0c381e903e203440238bc50441048e166829104a104560028186822700ac12c826904c605ac08981bd059a04540a98741024600cc3348587061a16fc40e84810d0644642b84123805609a41318113037a0b340a98741025604540b58259017200cc0d2812282a7183c0c5412b8056098c1348113037a060482a411382d6096405c803302261d040a9812b108a1e6c09181a51b86341c3478f30834b16fc40e870d00e608a2091c1231b5103460d285bf101e2074068870d13761c8c6df40d181a239f20d2cd0f1e923d0c79280ad87c602b20a9c1130e8200cc05c8497069e011c1c98073033104ae1318269005600cc08a80c503ba054c20c411382d6098c134825900560e44073812b0a9600cc08987bd1b520dec6e04113834a004c091851d022505ae131826904b200ac05c80331012074c0b581bd022a3cf479d8f371e72198c36583e1107a11ec039884315ce409208ac291022905ae0e9816b04d202e401981551b8a3cac79b8d091d023ce41f181330cc6004c78f804707860fec4ca41d380560e440fa41818636012c2e2888e82d702e40058013001e38ec1c68d42825700ac82a826304d206c430780e700961d3414b41239d0e120410241158e921992073c30704922682069c27104aa43a42e889af022a1cb42d588da819316cc07a4047873e26c481e853f0abe18c2015c02b006e02e402383550137003c0b540478056174413881af03d223fc0df8793008e004c04d8f131e1a074c141409b806600ac0698496805700cc10f8047013600ac064821d00de02e403980b51f9630fc11981230256042c8118d671e46313c101856b0a1a3e34501915f1f6210fc27383d90a9220bc0f788010806039c1ca412b9e36147c110856e8247011c10f80c9006602e4039821d00de30fc11985bf103a1e9c43c40c9808e026c015821d017200cc2e98fdd07e224c4256822f0a0204ac09180c90b5a060406089b10869026e10f821d0172011c019806f013601cc61f8199046712d439d889f0216385c25f8f0c8443028c0858e7a81370874037821f0172011c019801301363ca46e0800b0226359c28f87d50e75087e023821f005602e479d8f3f00660b743fc822100e63c4407682590466129478f42339e7600cc6e285b90f263cda110c0b90066174c7ee83f11262002c0958d6b0ac6030210fc0b91a123cfc019821f0172004c78f804700160f446b5421f80e62324788421d808e084603a849684173ec41e58fca8413002c1828d3082470f2458d836d02560dc2065c0b90e761ac204dc5d311c60e7c1e8903d0a7e0dbc28280cb0135011e05c80471e56082c085820902463c74480885e8247082c02380331b8602e40918f2a8413082c02380b91e5600cc6e1847f1e6a232468340478416011c104820e808f0844105820f021600cc05c804700e60c2c0098f2912021afa108c047017200cc107807304160654306851b0e12206440589530f96343a107c0b90685082e02389c88413042c01b41f58172155a0f3c51f1cfd048e3bd88ec81af098c36940478066004c02388df01a723fc1388bef006e174c0694047808e004c3228f1c808f174c33980d7002600cc16a80468227014479240479b823ca40238f2481af004c2e980b90ce63c7a069c12305760ea41cf8113028902e6009801f0172414c2db40b9802625f400f861b0026007c46e8013003e00cc6e080d7003e004c0fa81e70ba60824069815d100a096405385af08f600cc10780b90415083e2e9880504c609a405385af092224bc062867901960eb4296882a81af079c06b81f48413004c4be801f1e4a004c0fa85d3100a) (ReplayFast.packedGroup 6 0x1eac45a815f069a000c1a8895d008e10bc4018097089604dc02c81471ce239fc48d8e72808f0d3c1a8802312ba088c1a9804509be056401080010f5622d46b080d10662382400285c3000617142d2857f0b16234403c80c1061e22f432c88bf00c6036c45388ab002e005407a89230fe640b2011c08d01a2008c02383110125011e04680d1004601841a7835302b2008400080450f56137c0018351006a3e6c03b88bd02f6020c317809500b616cc216404581a2000c06a808d008a01dc0bb8046808b035404680d1004600841a7800306a2085c18f804b008a1b1c0f1865103223e1a06bc72b085d03561a98159004200044a440d18b8600840f881bd04d206ba049c00504ad01e6389812f09d1011604685c30042000c7cd807901260c7402281bc8183170c010835302b224fc0f5408386a60d3c26f87ab114e22fc11380830606081c3c24095869e0d44111808d0006035a049c35302b2000c0468f9b00f20c7406a821a80b702341a98159069e000c2e283511f3601dc328858d085a136c2258415008e0c84189853d0f561c4c27488d080930124779840b1ded012620684091e01011e1a9834f000602341ae807700460c842c440218042004c010834f11bd0086010835302b20d3c867402180420122011c003008d0086037835302b238241a8802100ba176c011404986a605641a78eda808f0c5c18c807680470d3c1a8835302b20342010c35302b200840118d61069e0022011c021069e16ea010c04706a605641a6834f00060d440468f9b00ee1634011833f00920434060897f07b2112c0f4823d00421cfc1fc838910de04a412c84971db241ac084404980460cfc0238003011a01dc0bb8f9b000a0d341a88255009205340a3864b02e615cc02d4049800a0d340018351025a03042ac85728047011c001808d00ee05dc002804904aa25ec062814b05de008a024c0470006023403b82c7021a07dc011404780920cfc19b81f702560d4c0ac833f0432086c023808d12f6000c02d901d0ace043404980f301020acc0b7404982560d4c0ac809504320314163814b0092008a04ac237012a08d417d412b862e04aa0acc5c302ab1544033411b839e1ca408d81bb19221efc14781f082a701bc41f415183a200da0a0c5d302e904c60378a2d22450486037905e82233ed4078c06f107503be23f857701bb01bc2df40c980de3f22018c031015e06d406e40b39fa203c4373403180de032405980dd0002224c0188085003e029c0988d7110763ed48c88208819302cc06e80011126007c0a940b3807e00c42e9880504d21ca40aa828f039607540644031836a037401f8c1900de04840da80dd02a235c41408293006235ec69e81111b0100c6090851500de0544090883b1f3e35c42dc801100de06d406e803f051e047409080b31a5a350401880ee824301bc0da80dd02a235c4053811d003e362c6c2815505020a4c6c4883b16b620e425a8121028211e20aacc19007d054e00982c082a3007c6b38145002603720a2c97d007d032639481cf0236304413780c88257028c0dc412380de41ba090c06f057e42f4869825905021a04378840e81bb007c06e411d803e0474090803f01b9048608e801f01ba154403785d300aa1efc4a58123024216fa091c5d300aa1efc4a585cd002234f4037801101663502090c80f0ff2007c6bb89091b050476000804d1125046e0e781ac80bf017c01f411781ce3b6a087c2b5057206b2057c163007d01be0378001015e0abc0268120815f1dec037800f116601d43b0406f821e02bc08b806f00be01d416d86050311045e300810f023600fc08e8163022d04763f1811b815e0d44087802f06563fcc03381cf05be1ca439d83ff035606b4125873f206606da08ac2df0aa1032632581fd01921b12057c10f0c021d043bd80af00ce00fc1a980a712ee1a5c5cb82151f1e099405e8503064a0a240ed81d709b21e0c33c82e70baa1d2c118852b016214944cb81150f020daa057c6010e821dec057815d088e00342a240af847602bc08bc2130e16091a08ac15108e9044e00f80d0821f043c08980751279044e3038edc821f180c771410980ce3a92080c01f1e7d032e0008ebb0d7e2e3c1cf8f1b019601d435f88311e8e003c0808e4a8197002c6ba80cb1a25040600581c100ea0f7c0808b8f07121c0a080c323036503b6303875a81cf0004756804d1e51037e299801f08f2245c27c84e10b420ff206ec3011ac50026006800881af01dc2c6842d0b66113409b404b865e0c5c18e831f009601e433286c70dc2187a06ac33f046e1cfa056c1ed015903463908ef2819f173c052400980123832065c34f111e23ea036c08500d900e62d38273013e00e424d822d022e035205cc51b03cd02d61a98ff2812705b404984168057096401540b187de12442468704814b26c481e83d104bd01fe05282d08077183401d404b862e150a023c029011a10ac0bc403383c209da015c47b01d9008e0138592800300ac000861306a23fd400080330046012c0ce80470f8e36fc6e5810b05d615bc6704047805600043098047033a00cc05c80730096008c03f80cf021101fe7e5850d0162269c1058198809702e4000819d008e003c005807f0096350a03fc22b0195012e01784a4808f008c02381f5033a000400580130d36042c39d856f19ae))) (q (q (ReplayFast.packedGroup 6 0x118c06f406986a60034008808919a9012e025800d0061012e1a98158808f012c04a85350a1a011c1f5806912a2000403781891d5d01a602580950a6a011c1f580f500d201bc0c4888502c9025602383eb01ea01a474180d50312121c73088591b51012e025890a808f011c025c47b01a9011e1f5812107d60e3c09a871500963d0c08e804703d207b48818eb6809704d438a838f07120fac485811d008e07b439c804b076e0284380813d0c29012e1f58715023a012c330813b121603d40b2809501ea05942be801f035617da09ac11d01ea037440781351d0e242c286853501563cc209ac38f07120fac07a801f121604ec286857d015605942e48095026906ae27e84e082cb3cb429a8e82823b211c02940df8656037c01b803e81eb03d40b2832b02390596008806f1c3503d625d83470c7200440b280dd0ff2388c1f58691031203d470f85e910b2365a0b2ce1b0296051208fc11f02c9069e053803e8333069c77140c99e261ccc78b80c90d960a04152843b096a09640cc813a834f118c7a541a5803e0804794418f8c72063a0d0c01312650476006811c833b3b741958ee8833311ec068417f803e3c3209ec19102fe04f40cac353072600fa0bfc00102fe194c00f81951c32382470b81630dfe387a0cac0110ba2000400f85511db505fe00f82d2827b04f40ca817f0002111c4204195827a000400f8edb02fe111c09e417f827a17442a8801f001104f600f813d007e002600482fe823f007c14a811e82d70be40bf4055866e0b9c17688e100a904f609e805d0ca6007c130802702ae06445cb81f907f606fc0ca816b0e3221546ea8d1702660fac4b1416b87aa007c0b5876f0336240c2778854832b007c14241918c72007c46f818f803e3b6a024c7170091062e0888902831303c47da81ed07d603540cf867d00c9011605c8044830f16942d9817a83031164337410384de046a02ac0550205001e02a800681bf015406f40d380aa034a0bdc055039103e602a80f8817b015405e40f780aa03da0bcc0550c8505de02a84d482b701540ad417580aa1cd2044c0550111041e02a810682e7015418a417180aa1e0a0b7c0550d09049602a812482d701540e6415780aa055a0b4c0550649059e02a825282cb01542bc415f80aa43a201bc055006d057602a867882b301547c7414d80aa24020a5c0550e75051e02a84ea80070154001413f80aa43fa09bc055201504be02a8254825b0154247869f09fa11d2095c0b708a63b92094c0550add02c624c80b08013002c004410b80023b72057c055000602ba06dc0550b4e12c412d806706a600e47c7803e814f015459240a580aa408a002c0550009028e22d8edc805700ac76c409f876a03c204dc2e101e1024e0498edc8057194c015409991aa019a030c7e911e90166000805c80ab018402c893d0136042c02c8ed900b2382404f80550f46038404c409f8136042c02c8055013e382c25b829d07ca3b7204fc09f00aa028c1cf903d06c61e8a051c09b0216016476c409b80c2029c02c8e1100aa004477a81a10ce63bba04cc3d1136205c4878903c80c3029c15e806680b30164053834280b3028c434800f00b2026c02a8e1b01b6125a02cc09f00b204a404d805500c2147c0078d9719ca0efc7118013014a3862030c04d0329016600080a300b2017424b8059001e26e470d40598252013404d80a300aa3f7414e847b00b201847e380990022039c28f8e7c8253000433d409b814e026a086c5e51ac103ae25f805a81270f7414d8377024101ee76e83df021a018c0438fb308fe3ba428e8db517b639ba01dc07b1dba00ec6da83a91db211fc075407b80f60ea476c407b80ea00d403d8ee501261edc0b4409387d610741c18389024101ee1f584e2807700ec0728ea4807700ec13e8ed880773b741ef80350bae007c76f81291dd2146c03d803b012611ec4068ee50e3e22242d382730d420afc38a80448253007c76f868b02523b945ed83411cdd04a623e866720e2049e2368e6e821f3b7c086cee501f711f4031409d813a00a4002406f80de0ac207ac06f049d03ce03782ea81d701bc48940e980de1c7206dc06f08e5035e03788ec81ab01bc36c40d180de0f82064c06f081d03060378b5a815701bc4a9409780de459204ac06f0155024e0378166811b01bc238408380de45ba040c06f01d101e603787ca80ef01bc257406980de44da028c06f00a10196037909280c701bc7d8406180de3f2a02dc06f187d01660378fb680a701bc7c6404f80de18aa025c06f0c4d01260378628808f01bc316404580de1bea019c06f0c7500ae00f85ef1df1008e037873c804301bc422401780de1aea00ac0c92095001e402802b0b5d000e0018f8e800b001c001c5c3069a0d4c0ac8021032e0004001832f0532078408790e30daa00cc3698081066a25b415b80fb117622a445c88cf044a13dc0e287d3213a1e8c0754003804200041a98159069e17141a880d1008a137c3d580231ac2000c0b2831d000a088c2c680d6800b0d3c2e283511196197c0244003804200041a98159004635841a780450f56137c0688e09000a0d342e18003116a057c02388cb00d2019445e88a701820c5c45f80db1156005c00a88c5035a06ac09f804f00a6233409388c706ae39c2023c35302b200840008e09004635841a7804509be) (ReplayFast.packedGroup 6 0xac00f800d1dba042c7578dc31e1e013402980dd1e6a1ebc40e80b908d2119c03c8f3104e6169c15f8106801b00ac00f801d001a1d0c4dc8f22801b00e4015801f004a26e400f851d007e1d0c08b8347001a341201fca291e1900e6015801f0a3a009400e8ee31db228a476d807b19f605340864025804a00ae0038099000e019c01581031b8900ae00e8031007236a46e4851d145200aa01cc0070067040c0334031800e019c7958dc31e1e036c2378f311e66054c70d401d803a00c4003809880630074012c01f004a3b740428dc2804b00943a1803113723b6a018c085005726e46e04025800e37140428ede803f0164737401d800e0074012801f1dbe3b743a18e6e803f001c012801d003e042401581031b521d0c6e2402b800e3cac6e18f0f01b611bc79882c301050096003801d003e04240128edd0206370a012c007003a007c0848027004a39ec4dc8f0c804f001c6e281031dbd00960128dc11db639f406d88f6804b26e47378da9125a036c7448e8702a6379200fc007032e019c02e8edf1dba147442080dd011a3b6a00ec00100ba007c0098001003a3ab47558eaf01d233e200ec1b1009a007408b8f1d06ca3c3200ec0dd103a014c4058025003a064c0654025800e3c447958d090cae040200fc00700020174009800d029a003c70e801d801626e46b4400d8016000c6b340078322001c494800d02ea0654006c929051e001c231816b003a017c01f8b97042a007c08f807d0486003483a902d0cba0e8433b8750803f001c05e80070c1e0d4c800801d007e017c494828908c6057400f85cb034e1b343a581490a4a14ac0588988803f001c1a99001003a00fc5cb805f027a1d7200ec11b12520a3c003828904d20832006c5ad0b4a15040a44007800e434c21d8183001a004c0c74007801a004c0068841003a00fc012800700620a3c144801d007e144c06289c50056007c003803f001a009c3e7805d01ea1882018c28f0512001c231801d007e144c062800d0bd20964136826b016600ac0ec81870cde026c0df85ff076605ec2be8146805702fc0034027815e01aa00fc463051202cc003801d007e144c0ed801e804b001c0ed9075017e02bc14782890a2603142e4808b01b6099c0a1817102ba00940968615047224940b6401f829e06042fe401d82c6001a006c00d08c624a4140801f001a001c00e828f0512058c756803f0a2605c40b480c51e4a09ac6e084c3017e3c3200ec00d000e0a3c0b1801f1e4e3ca4791800d000e00fc7d485130fba222425a84410a1a069437b82bf0e2e05e4792400d803e3c8c08b8edb0dda0004756800d1e4e24d47da801d05021f7400584b51ace1104001850d10aa0e940d2401d801a007c76d80011d5a045c3768f271e46014c7fb89351f6a1ccc869843b057e09640d286f90a1a1c5c4858f2508f6194c0bf819f0c4a018a006c01f022e1bb4003800d0b921b7c07c80f702e6134c27c8493052205b41d8889100ae079402a8178801b001c00f8edb00023ab479280f11f6a002c6b380031a0a062436d8f0d0eaa3702003c01f000e0034329884b1e463c84792801d1db6000404289351d5a37047da80ba803b194c00f8f2508c63c9c3658935026220cc0df85e10712007401f81a71a0a21543be814b1e39007607e875902710036003801f001a00c4184800d000e007c7868f211e4600fc0138d0507d600740448f29028a04647924027803e118c7938f0d1e46012c01b81031e523c946e089350e2e1b2c243835a801b001c00f800d00063412006c007003e3c34790884b006a0fac0068edb00023ab442a81c10101003600f80071e1a00d47918f210e6e0034756401d803e001c786806f1e39003639481cf02361efc00e826f02b9001e01385e9000200e400386a50331001e00680270bd200cc2e980390ad203744078001008e23540158d61000e201413182691dd20674143892f0122023c67d403981ba203c1a9800d00723d2c6b98159029634440488f32807301a401385e90066003402380ff00a6280c078883301ba1ffc3298663007201242f080410d96101c798814b1ae101262e9838902720f6403040418a220df201cc66301e220e441980dd101e00040158d610d9604c42f081bf0712050409c819d07b2208a019c04700823c541a981591a060374407809102963c3a013c069008e0d4c0cb8039007e118c01380331e2a3c640648f1b02b60cac0568f0e8067011c0348039032e069c03f803f08c603c47da80331a1a1b6c0a58dc920a6068c28b403381e23ed40cb81a708c600fc019809f015a28a4688850d0091027e1958d070db6068c6e14049888212d415180c08067014c50180f1109a198c0a580491a26341c6888733080e00ca024c663015a07b40248f3480ff065c01f8463004e3d2478b81a71a1e02b40a58f30804f065c00f83530ca6009c78a8f191b7e056c00180ad03da07e4787832b00fe09e478d8e7b02ae1ccc099896a8073027c009802a804f00e401380b4813f027c06181a0813f3c5477181c1010a027c6e440c386a6030c76c81c101e23ed4481815a8187029c04a80a1015a052c08940a18382062a04accfb0382021404f8ce080d3011c7898f41031a029c0a58d0b01863cb2025c729006e118c09b85ed027e07c40e581d50352170449080cc808f012c02380688113)) (q (ReplayFast.packedGroup 5 0xa40158dc71e8e3cb428d805108a63d0a015c007032e019c05080188053001c001819700ce342c04a84531a1d007e003801e8047002400fc19700ce004c00c4003800e065c0338019003e002c0018d3a8037007c0038e1c801b001c0cb8067003200a4011800d001635a401680a50035008e23f80291c3603ac004802321b2016a014c00706aa065c0338019009a001423f801f0616389a00fc007032e019c0078019927a001c00f80751dba3b7c00c8cfb0d16061477481231372049a00fc0071dbe006467d803b1dc23b8c331819703f21a2c00f8ed9073e0f0c52081110efa066c76e85df019e04940b08a668033007c76c80071dbe037440780191dc600ac7378029014900ae0a68d610676028a00cc02b003236d2015c00702563b7a00fc00700663b740158cfb1dbe0ca41a0801f013a39ba019c02b025233ea015c19702fa00ac1f580530042048c09088470ede013c0cd829f038d00ae01a800707d61a2c08780071dbe03cc1f5873702460354032871f08910026003800900ce23aa004c0091e3a00ac78685d30066001c1a68f1f07ca223c73e4033800e34140048f1d1e3e00ac78685d3069a000476d83e51cfa0e4c1f1827f01b100ae00380011db6002478e8f1f07ba00ac792816f1e4e1de470c402b800e002478e80011db63c7c2288dc1039e248a004c0090056001c0338129006617440038f1f1e1a34140798f248067001c0aa402b800e0264004c14b001100960a5893a803700942a583550362004c08b887f00350096001854b000206c40098f0d1d5a045c6828177004a146c076805c803f11fc6da401b9e1a001478e401980860292002c0190002006c00e801f1b5e01346e780530a36202c0558ce10052001200fc01f003200745ed802b0026002c073838d1ae900ae00c801d013a006c28d8053101602ac009800b1a0a0e3466a401f8032000400d801d003e36fc6d78dcb009a00f200fc9c9013a00040158eb71a1e01341ef801e8057027407d800f07be339200cc007003236fc0198ed88033006c00e802b1b6a00e46e58617003200f63fe8dce8033001c01c8dcb00ce1ca409b80c7166204fc0628dcd04b200640688dc68073001c033815f04e22d0c14989c502a2034a015c007013a00ac033807b19f500ae1378b3107ba00dc00fc08701f63d4200dc0071b8a006c0198ede8037001c7888f2b003a0004758804d1e7e001c6e280011d62027468483df18ba006c04b8fb300c604842b6850f087213b441688210312122200ec007003a00ac00f8025001a3c447958edf1e7200047588053009a202c79f89f30cae00f42058d091e3e05346b5400d804a) (q (ReplayFast.packedGroup 4 0x2e00780070016000c7588f110ba619cc00480a701c5003e003800b00063ac400081051dbd002e005800f00063aac00085511db1003e00589650296002c0018eab00023b642e181591a06014c4058f0f07c601dc73d802d0229002e0038003001e174c2e781091126002c75b80851d6a36bc00a84b5070e125a007c00f0ce612e4004400f8ce600240a5871907ca0d341c986730a71003600981088017001c001806d0211000e003819700ce0064005800f003e00240018d3b005e0292001c003001a006a001c0070006065c03389c90031000e00183a9000e008a001c0070006006c0cb80670032002c6b6814b02ee3cb402e801313720022001c003000e00842e7819700ce006400980e100110086003819700ce0064042801b0026003c0048e23016e365a001c007032e019c00c81c1010a000c010876f00e2001c0cb806700320704026809b04b2014c7fb801b04ba00a47a98f4f0016173c0b3812f135e35cc15f871502ee052c0224029800e065c03380190006070404d825d00421dbc00f8009005200ac4818d0e8057000c0674029800e065c0338019003e00240e0809b04ba09640298ff7005204bc15f8453000e006c0cb8067003201347a48f511e62146c37e4029800e065c0338019092e001c0cb80670032021400d804d00ea) (ReplayFast.packedGroup 3 0x7000a0024001800d0002003c00280090016024c0078001000a0092007c1cf000a0024007800b002e0044711892301ae365a002c00500260414007800b01de04a41a7888f0039004e00280011292004c00a814b000a002c1aa80310215005600780ef0015004e007814d071a004c4dc8cf6802703a40054005800e003c005835500060424449814b071a0534757805919f20f7c28c8004801f001c0018eb1006e001c0018eb1001e002400980e51e6d004e00380031d62000476f816f1e7a3cec0058355004e02a403980d104b2046a007c00707e5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33188 : (runProg 6 (evenMask 217) (s33188,get4 s33188 0) p33188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h85 h89 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33188 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z5305,Z1148,Z1148⟩,⟨(R Z1976 u118 118),(R Z6292 u75 75),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2681,(R Z7312 u75 75),Z2681,Z2681⟩⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,⟨Z1360,Z5564,Z1360,Z1360⟩,⟨Z2146,Z6544,Z2146,Z2146⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7427 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4893,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),Z5792,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2279 112),Z6970,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3139,Z7608,Z3139,Z3139⟩⟩,⟨⟨Z774,Z5141,Z774,Z774⟩,⟨(R Z1812 u115 115),Z6062,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2430 112),Z7135,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3708,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1199,Z5394,Z1199,Z1199⟩,⟨Z2018,Z6376,Z2018,Z2018⟩,⟨(R u54 Z2749 54),(R (R (R Z7339 u21 21) u75 75) u85 85),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1425 32),Z5643,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2178,Z6606,Z2178,Z2178⟩,⟨(R Z2997 u121 121),Z7487,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z660,Z4930,Z660,Z660⟩,⟨(R u96 Z1608 96),Z5824,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2315,Z7007,Z2315,Z2315⟩,⟨(R u54 Z3176 54),(R (R Z7654 u21 21) u85 85),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z920,Z5177,Z920,Z920⟩,⟨Z1850,Z6120,Z1850,Z1850⟩,⟨(R u112 Z2472 112),(R Z7184 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3433⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3771,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z5469,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z6440,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2813 u51 51),(R Z7370 u75 75),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z491,Z4512,Z491,Z491⟩,⟨Z1476,Z5712,Z1476,Z1476⟩,⟨Z2205,Z6692,Z2205,Z2205⟩,⟨(R (R Z3047 u115 115) u121 121),Z7528,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z694,Z5059,Z694,Z694⟩,⟨(R u96 Z1653 96),Z5855,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2345,(R Z7060 u75 75),Z2345,Z2345⟩,⟨Z3235,(R (R Z7674 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z993,Z5221,Z993,Z993⟩,⟨(R (R Z1897 u5 5) u33 33),Z6168,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2507 113),(R (R Z7229 u21 21) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩⟩,⟨⟨⟨Z300,Z3832,Z300,Z300⟩,⟨Z1333,Z5500,Z1333,Z1333⟩,⟨Z2084,(R (R Z6469 u21 21) u85 85),Z2084,Z2084⟩,⟨Z2840,(R (R Z7399 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z522,Z4750,Z522,Z522⟩,⟨(R u32 Z1533 32),Z5746,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2240 u75 75),(R (R Z6905 u21 21) u85 85),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3081,(R (R Z7572 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨Z736,Z5091,Z736,Z736⟩,⟨Z1749,Z5883,Z1749,Z1749⟩,⟨(R u112 Z2386 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7774,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u68 Z1029 68),Z5265,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u54 Z1932 54),(R (R (R Z6245 u21 21) u75 75) u85 85),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7293 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3661,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R Z1174 u21 21),Z5309,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1990,(R (R Z6304 u21 21) u85 85),Z1990,Z1990⟩,⟨(R u49 Z2692 49),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z378 u4 4),Z3870,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u89 Z1388 89),Z5582,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2159,Z6564,Z2159,Z2159⟩,⟨Z2984,(R (R Z7432 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z645,Z4901,Z645,Z645⟩,⟨(R u32 Z1580 32),Z5803,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2286 112),(R (R Z6975 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3151,Z7616,Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5145,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z6074,Z1818,Z1818⟩,⟨(R u112 Z2434 112),Z7143,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3724,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1212 32),Z5414,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2022,Z6396,Z2022,Z2022⟩,⟨(R u54 (R Z2756 u50 50) 54),(R Z7353 u75 75),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,⟨(R u32 Z1432 32),Z5652,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,Z6624,Z2183,Z2183⟩,⟨Z3006,Z7493,Z3006,Z3006⟩⟩,⟨⟨Z667,Z4936,Z667,Z667⟩,⟨(R u32 Z1636 32),Z5832,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2329,Z7025,Z2329,Z2329⟩,⟨(R Z3206 u118 118),(R (R Z7659 u21 21) u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5184,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1856,Z6130,Z1856,Z1856⟩,⟨(R u112 Z2476 112),(R (R Z7190 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3439⟩⟩,⟨⟨⟨Z281,Z3794,Z281,Z281⟩,⟨(R u89 Z1281 89),Z5477,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2050 48),(R (R Z6456 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2821,(R Z7375 u75 75),Z2821,Z2821⟩⟩,⟨⟨Z498,Z4620,Z498,Z498⟩,⟨(R u89 Z1499 89),Z5724,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2214,Z6704,Z2214,Z2214⟩,⟨Z3052,Z7536,Z3052,Z3052⟩⟩,⟨⟨Z704,Z5063,Z704,Z704⟩,⟨(R u96 Z1657 96),Z5859,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2350 48),(R Z7066 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3250,(R (R Z7682 u21 21) u85 85),Z3250,Z3250⟩⟩,⟨⟨(R Z1015 u4 4),Z5236,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1905,Z6196,Z1905,Z1905⟩,⟨(R u113 Z2550 113),(R (R Z7234 u21 21) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩⟩,⟨⟨⟨Z320,Z3849,Z320,Z320⟩,⟨(R u89 Z1338 89),Z5504,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6478 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2885,Z7408,Z2885,Z2885⟩⟩,⟨⟨Z588,Z4767,Z588,Z588⟩,⟨(R u96 Z1547 96),Z5757,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),(R Z6923 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3103,(R (R Z7577 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z740,Z5100,Z740,Z740⟩,⟨Z1759,Z5922,Z1759,Z1759⟩,⟨(R u112 Z2390 112),(R (R Z7110 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3318,Z7781,Z3318,Z3318⟩⟩,⟨⟨Z1095,Z5280,Z1095,Z1095⟩,⟨(R u54 Z1941 54),(R Z6258 u75 75),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2668,(R Z7298 u75 75),Z2668,Z2668⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3670,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1191,Z5362,Z1191,Z1191⟩,⟨Z2004,Z6328,Z2004,Z2004⟩,⟨(R u113 Z2719 113),(R Z7325 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u68 Z385 68),Z3876,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u89 Z1399 89),Z5586,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2167,Z6580,Z2167,Z2167⟩,⟨Z2989,Z7454,Z2989,Z2989⟩⟩,⟨⟨Z651,Z4910,Z651,Z651⟩,⟨(R u96 Z1600 96),Z5811,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2305,(R (R Z6980 u21 21) u85 85),Z2305,Z2305⟩,⟨(R Z3156 u121 121),(R (R Z7645 u21 21) u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5156,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1824,Z6092,Z1824,Z1824⟩,⟨(R u48 Z2457 48),Z7169,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3760,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1219 32),Z5429,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2026,(R (R Z6402 u21 21) u85 85),Z2026,Z2026⟩,⟨Z2789,(R Z7358 u75 75),Z2789,Z2789⟩⟩,⟨⟨Z478,Z4172,Z478,Z478⟩,⟨(R u96 Z1446 96),Z5692,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2187,Z6644,Z2187,Z2187⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7505 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z671,Z5001,Z671,Z671⟩,⟨(R u96 Z1645 96),Z5836,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2335,Z7044,Z2335,Z2335⟩,⟨Z3211,(R (R Z7664 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z936,Z5189,Z936,Z936⟩,⟨(R u68 Z1863 68),Z6148,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2480 112),Z7205,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3451⟩⟩,⟨⟨⟨Z288,Z3816,Z288,Z288⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5484,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2828,(R Z7384 u75 75),Z2828,Z2828⟩⟩,⟨⟨(R Z507 u66 66),Z4676,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1516 u85 85),Z5734,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2226,(R Z6885 u75 75),Z2226,Z2226⟩,⟨Z3066,Z7543,Z3066,Z3066⟩⟩,⟨⟨Z716,Z5067,Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5864,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2361 48),Z7074,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3260,(R (R Z7686 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z1019,Z5257,Z1019,Z1019⟩,⟨Z1919,Z6212,Z1919,Z1919⟩,⟨(R u113 Z2557 113),Z7248,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3512⟩⟩,⟨⟨⟨Z336,Z3855,Z336,Z336⟩,⟨(R u89 Z1342 89),Z5508,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2122,(R (R Z6485 u21 21) u85 85),Z2122,Z2122⟩,⟨Z2891,Z7413,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z606 68),Z4779,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1557 96),Z5764,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2255 48),(R Z6929 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3109,Z7594,Z3109,Z3109⟩⟩,⟨⟨Z747,Z5110,Z747,Z747⟩,⟨(R Z1763 u66 66),Z5951,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2405 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3331,Z7796,Z3331,Z3331⟩⟩,⟨⟨Z1133,Z5287,Z1133,Z1133⟩,⟨Z1957,(R Z6270 u75 75),Z1957,Z1957⟩,⟨Z2672,(R Z7303 u75 75),Z2672,Z2672⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3701,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R Z1195 u85 85),Z5386,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2014,Z6348,Z2014,Z2014⟩,⟨(R u54 Z2742 54),(R (R (R Z7334 u21 21) u75 75) u85 85),(R u54 Z2742 54),(R u54 Z2742 54)⟩⟩,⟨⟨(R u68 Z398 68),Z3880,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1413,Z5621,Z1413,Z1413⟩,⟨Z2171,Z6598,Z2171,Z2171⟩,⟨(R Z2993 u121 121),Z7460,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z656,Z4920,Z656,Z656⟩,⟨(R u96 Z1604 96),Z5815,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2311,Z7002,Z2311,Z2311⟩,⟨Z3165,(R (R Z7650 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z894,Z5164,Z894,Z894⟩,⟨Z1845,(R Z6106 u75 75),Z1845,Z1845⟩,⟨(R u48 Z2465 48),(R Z7179 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3418⟩⟩,⟨⟨⟨Z262,Z3764,Z262,Z262⟩,⟨(R u96 Z1235 96),Z5455,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z6424,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2807,(R Z7362 u75 75),Z2807,Z2807⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4288,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z5703,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2193,Z6664,Z2193,Z2193⟩,⟨Z3032,(R (R Z7510 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z679,Z5053,Z679,Z679⟩,⟨(R u96 Z1649 96),Z5848,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2341,(R Z7055 u75 75),Z2341,Z2341⟩,⟨Z3229,(R (R Z7669 u21 21) u85 85),Z3229,Z3229⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5211,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1873,Z6160,Z1873,Z1873⟩,⟨(R u112 Z2484 112),Z7219,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3456⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3824,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1307,Z5492,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2835 u115 115),(R Z7392 u75 75),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u3 Z517 3),Z4733,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1522 32),Z5742,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2236,Z6895,Z2236,Z2236⟩,⟨Z3075,(R (R Z7568 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z720,Z5071,Z720,Z720⟩,⟨(R (R Z1733 u33 33) u50 50),Z5869,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z7087,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7738,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1024,Z5261,Z1024,Z1024⟩,⟨Z1924,(R Z6236 u75 75),Z1924,Z1924⟩,⟨Z2645,Z7259,Z2645,Z2645⟩,Z3540⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3860,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1349,Z5555,Z1349,Z1349⟩,⟨(R Z2135 u121 121),(R (R Z6492 u21 21) u85 85),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z2959,Z7422,Z2959,Z2959⟩⟩,⟨⟨Z621,Z4854,Z621,Z621⟩,⟨(R u96 Z1561 96),Z5783,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2269 112),(R (R Z6947 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3127 u57 57),Z7602,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z765,Z5133,Z765,Z765⟩,⟨(R u3 Z1774 3),Z6052,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2410 48),Z7130,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3339,Z7837,Z3339,Z3339⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5293,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1971 u118 118),(R Z6282 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2676 u115 115),(R Z7307 u75 75),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,Z5306,Z1167,Z1167⟩,⟨Z1977,Z6300,Z1977,Z1977⟩,⟨(R u54 (R u49 Z2682 49) 54),(R Z7313 u75 75),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩⟩,⟨⟨(R Z374 u4 4),Z3866,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1380,Z5566,Z1380,Z1380⟩,⟨Z2154,Z6548,Z2154,Z2154⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7428 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4898,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),Z5794,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2280 112),(R (R Z6972 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3140,Z7609,Z3140,Z3140⟩⟩,⟨⟨(R Z775 u75 75),Z5142,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6064,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2431 112),Z7137,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3710,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R Z1200 u85 85),Z5395,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2019,Z6380,Z2019,Z2019⟩,⟨(R u54 Z2750 54),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3885,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1426 32),Z5647,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2179,Z6608,Z2179,Z2179⟩,⟨Z2998,Z7488,Z2998,Z2998⟩⟩,⟨⟨Z663,Z4932,Z663,Z663⟩,⟨(R u32 Z1628 32),Z5826,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2326,Z7008,Z2326,Z2326⟩,⟨Z3181,(R (R Z7656 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z922,Z5178,Z922,Z922⟩,⟨(R u68 Z1851 68),(R (R Z6121 u21 21) u85 85),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2473 112),(R Z7185 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3434⟩⟩,⟨⟨⟨Z275,Z3773,Z275,Z275⟩,⟨(R u96 Z1244 96),Z5472,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z6444,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2815,(R Z7371 u75 75),Z2815,Z2815⟩⟩,⟨⟨Z492,Z4536,Z492,Z492⟩,⟨Z1482,Z5720,Z1482,Z1482⟩,⟨Z2208,Z6696,Z2208,Z2208⟩,⟨(R (R Z3049 u115 115) u121 121),Z7531,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z695,Z5060,Z695,Z695⟩,⟨(R u96 Z1654 96),Z5856,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2346,(R Z7061 u75 75),Z2346,Z2346⟩,⟨Z3236,(R (R Z7675 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨Z1002,Z5224,Z1002,Z1002⟩,⟨Z1899,(R Z6172 u75 75),Z1899,Z1899⟩,⟨(R u113 Z2509 113),(R (R Z7230 u21 21) u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩⟩,⟨⟨⟨Z308,Z3842,Z308,Z308⟩,⟨(R u89 Z1335 89),Z5501,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6470 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u54 Z2841 54),Z7403,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z531,Z4751,Z531,Z531⟩,⟨(R u32 Z1534 32),Z5748,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2241 u75 75),(R Z6918 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3099,(R (R Z7574 u21 21) u85 85),Z3099,Z3099⟩⟩,⟨⟨Z737,Z5093,Z737,Z737⟩,⟨Z1750,Z5887,Z1750,Z1750⟩,⟨(R u112 Z2387 112),Z7098,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7775,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u68 Z1031 68),Z5266,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u54 Z1934 54),(R (R (R Z6246 u21 21) u75 75) u85 85),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7294 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3665,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1180,Z5310,Z1180,Z1180⟩,⟨Z1993,Z6312,Z1993,Z1993⟩,⟨(R u49 Z2693 49),(R Z7322 u75 75),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z379 u4 4),Z3873,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u89 Z1390 89),Z5583,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2162,Z6568,Z2162,Z2162⟩,⟨Z2985,(R (R Z7433 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z646,Z4903,Z646,Z646⟩,⟨(R u32 Z1581 32),Z5805,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2287 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3152 u121 121),Z7617,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5146,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1819,Z6076,Z1819,Z1819⟩,⟨(R u112 Z2435 112),Z7144,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1215 32),Z5417,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2023,Z6398,Z2023,Z2023⟩,⟨(R u54 (R Z2757 u50 50) 54),(R Z7354 u75 75),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩⟩,⟨⟨Z471,Z4100,Z471,Z471⟩,⟨(R u96 Z1440 96),Z5658,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2184,Z6628,Z2184,Z2184⟩,⟨Z3009,(R (R Z7502 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z668,Z4957,Z668,Z668⟩,⟨(R u32 Z1642 32),Z5833,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2332,Z7026,Z2332,Z2332⟩,⟨Z3207,(R (R Z7660 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5185,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u68 Z1857 68),Z6132,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2477 112),Z7200,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3441⟩⟩,⟨⟨⟨Z282,Z3799,Z282,Z282⟩,⟨(R u89 Z1283 89),Z5478,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2058 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2822,(R Z7376 u75 75),Z2822,Z2822⟩⟩,⟨⟨Z501,Z4628,Z501,Z501⟩,⟨(R u89 Z1504 89),Z5727,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2217,Z6708,Z2217,Z2217⟩,⟨Z3054,Z7539,Z3054,Z3054⟩⟩,⟨⟨Z705,Z5064,Z705,Z705⟩,⟨(R u96 Z1658 96),Z5860,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2351 48),(R Z7067 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3251,(R (R Z7683 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z1016,Z5242,Z1016,Z1016⟩,⟨Z1906,Z6200,Z1906,Z1906⟩,⟨(R u113 Z2551 113),(R (R Z7235 u21 21) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3496⟩⟩,⟨⟨⟨Z329,Z3850,Z329,Z329⟩,⟨(R u89 Z1339 89),Z5505,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2110,(R (R Z6480 u21 21) u85 85),Z2110,Z2110⟩,⟨(R Z2887 u118 118),Z7409,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z590 u4 4),Z4769,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1548 96),Z5758,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),(R Z6924 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3104,Z7588,Z3104,Z3104⟩⟩,⟨⟨Z741,Z5101,Z741,Z741⟩,⟨(R Z1760 u66 66),Z5930,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2402 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3322,Z7784,Z3322,Z3322⟩⟩,⟨⟨(R u54 Z1113 54),Z5281,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u54 Z1943 54),(R Z6260 u75 75),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2669,(R Z7299 u75 75),Z2669,Z2669⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3688,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1192,Z5368,Z1192,Z1192⟩,⟨Z2009,Z6336,Z2009,Z2009⟩,⟨(R u113 Z2724 113),(R Z7329 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u68 Z386 68),Z3877,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u89 Z1401 89),Z5597,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2168,Z6588,Z2168,Z2168⟩,⟨Z2990,Z7455,Z2990,Z2990⟩⟩,⟨⟨Z652,Z4912,Z652,Z652⟩,⟨(R u96 Z1601 96),Z5812,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2306,(R (R Z6981 u21 21) u85 85),Z2306,Z2306⟩,⟨(R Z3157 u121 121),(R (R Z7646 u21 21) u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5160,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1839,Z6096,Z1839,Z1839⟩,⟨(R u48 Z2458 48),(R Z7174 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3413⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3761,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1221 32),Z5430,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2027,(R (R Z6404 u21 21) u85 85),Z2027,Z2027⟩,⟨Z2795,(R Z7359 u75 75),Z2795,Z2795⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4212,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5697,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2188,Z6648,Z2188,Z2188⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7506 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z676,Z5007,Z676,Z676⟩,⟨(R u96 Z1646 96),Z5837,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2338,Z7050,Z2338,Z2338⟩,⟨Z3222,(R (R Z7665 u21 21) u85 85),Z3222,Z3222⟩⟩,⟨⟨Z941,Z5192,Z941,Z941⟩,⟨(R u68 Z1864 68),Z6154,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u112 Z2481 112),Z7206,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3452⟩⟩,⟨⟨⟨Z289,Z3820,Z289,Z289⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5486,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2829,(R Z7385 u75 75),Z2829,Z2829⟩⟩,⟨⟨(R Z509 u66 66),Z4716,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1519,Z5738,Z1519,Z1519⟩,⟨Z2227,Z6888,Z2227,Z2227⟩,⟨Z3067,Z7545,Z3067,Z3067⟩⟩,⟨⟨Z717,Z5068,Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5865,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2363 48),Z7082,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3261,(R (R Z7687 u21 21) u85 85),Z3261,Z3261⟩⟩,⟨⟨(R u68 Z1021 68),Z5258,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1920,Z6218,Z1920,Z1920⟩,⟨(R u113 Z2558 113),Z7249,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3514⟩⟩,⟨⟨⟨Z342,Z3856,Z342,Z342⟩,⟨(R u89 Z1343 89),Z5537,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R Z2130 u121 121),(R (R Z6488 u21 21) u85 85),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2892 u118 118),Z7414,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u68 Z611 68),Z4783,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1558 96),Z5765,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2259 48),(R Z6930 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3115,Z7597,Z3115,Z3115⟩⟩,⟨⟨Z748,Z5116,Z748,Z748⟩,⟨Z1765,Z6032,Z1765,Z1765⟩,⟨(R u48 Z2407 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3333,Z7799,Z3333,Z3333⟩⟩,⟨⟨Z1138,Z5288,Z1138,Z1138⟩,⟨Z1959,(R Z6272 u75 75),Z1959,Z1959⟩,⟨Z2673,(R Z7304 u75 75),Z2673,Z2673⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3703,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1196 u85 85),Z5388,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2015,(R (R Z6353 u21 21) u85 85),Z2015,Z2015⟩,⟨(R u54 Z2743 54),(R (R (R Z7335 u21 21) u75 75) u85 85),(R u54 Z2743 54),(R u54 Z2743 54)⟩⟩,⟨⟨Z403,Z3881,Z403,Z403⟩,⟨(R u32 Z1419 32),Z5624,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2172,Z6600,Z2172,Z2172⟩,⟨(R Z2994 u121 121),Z7464,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z657,Z4924,Z657,Z657⟩,⟨(R u96 Z1605 96),Z5816,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2312,Z7003,Z2312,Z2312⟩,⟨(R u54 Z3166 54),(R (R Z7651 u21 21) u85 85),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5167,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1846,(R Z6108 u75 75),Z1846,Z1846⟩,⟨(R u48 Z2466 48),(R Z7180 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3420⟩⟩,⟨⟨⟨Z263,Z3765,Z263,Z263⟩,⟨(R u96 Z1236 96),Z5459,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z6428,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2808 u51 51),(R Z7363 u75 75),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z486,Z4396,Z486,Z486⟩,⟨(R u96 Z1457 96),Z5704,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2202,Z6668,Z2202,Z2202⟩,⟨Z3035,(R (R Z7511 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z680,Z5056,Z680,Z680⟩,⟨(R u96 Z1650 96),Z5849,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2342,(R (R (R Z7056 u21 21) u75 75) u85 85),Z2342,Z2342⟩,⟨Z3232,(R (R Z7670 u21 21) u85 85),Z3232,Z3232⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5213,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1892 u33 33),Z6162,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u112 Z2485 112),Z7220,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3460⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3829,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1325,Z5493,Z1325,Z1325⟩,⟨(R u112 Z2074 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2836 u115 115),(R Z7393 u75 75),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z518,Z4734,Z518,Z518⟩,⟨(R u32 Z1523 32),Z5743,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2237 u75 75),Z6898,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3077,(R (R Z7569 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z721,Z5072,Z721,Z721⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5870,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z7089,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7741,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u68 Z1025 68),Z5262,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u54 Z1927 54),(R Z6240 u75 75),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2646,Z7261,Z2646,Z2646⟩,Z3564⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3861,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1350,Z5557,Z1350,Z1350⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨Z2962,(R (R Z7424 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z622,Z4875,Z622,Z622⟩,⟨(R u32 Z1573 32),Z5784,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),(R (R Z6959 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3130 u57 57),Z7603,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z770,Z5137,Z770,Z770⟩,⟨(R u3 Z1783 3),(R (R Z6053 u21 21) u85 85),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2411 48),Z7131,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3341,Z7851,Z3341,Z3341⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5298,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1973 u118 118),(R Z6284 u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2677 u115 115),(R (R (R Z7308 u21 21) u75 75) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3658,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1172 u21 21),Z5307,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1980,(R (R Z6301 u21 21) u85 85),Z1980,Z1980⟩,⟨(R u54 (R u49 Z2686 49) 54),(R Z7316 u75 75),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩⟩,⟨⟨(R Z375 u4 4),Z3868,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R Z1381 u25 25),Z5570,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2155,Z6556,Z2155,Z2155⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7430 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4899,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u32 Z1578 32),Z5798,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2281 112),(R (R Z6973 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3141,Z7611,Z3141,Z3141⟩⟩,⟨⟨Z777,Z5143,Z777,Z777⟩,⟨(R (R Z1815 u67 67) u115 115),Z6068,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2432 112),Z7139,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3392⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3716,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1206 32),Z5408,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2020,Z6388,Z2020,Z2020⟩,⟨(R u54 Z2754 54),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1430 32),Z5648,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2180,Z6616,Z2180,Z2180⟩,⟨Z2999,(R (R Z7489 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z664,Z4934,Z664,Z664⟩,⟨(R u32 Z1629 32),Z5827,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2327,Z7016,Z2327,Z2327⟩,⟨Z3191,(R (R Z7657 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z924,Z5179,Z924,Z924⟩,⟨Z1852,(R (R Z6122 u21 21) u85 85),Z1852,Z1852⟩,⟨(R u112 Z2474 112),(R Z7186 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3436⟩⟩,⟨⟨⟨Z276,Z3774,Z276,Z276⟩,⟨(R u96 Z1245 96),Z5473,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z6446,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2816,(R Z7373 u75 75),Z2816,Z2816⟩⟩,⟨⟨Z495,Z4568,Z495,Z495⟩,⟨(R (R Z1487 u21 21) u25 25),Z5721,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2209,Z6698,Z2209,Z2209⟩,⟨(R Z3050 u115 115),Z7532,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z697,Z5061,Z697,Z697⟩,⟨(R u96 Z1655 96),Z5857,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2347,(R Z7062 u75 75),Z2347,Z2347⟩,⟨Z3248,(R (R Z7676 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨(R Z1010 u4 4),Z5227,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1900,Z6176,Z1900,Z1900⟩,⟨(R u113 Z2516 113),(R (R Z7231 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3491⟩⟩,⟨⟨⟨Z309,Z3847,Z309,Z309⟩,⟨(R u89 Z1336 89),Z5502,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6472 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2865,Z7404,Z2865,Z2865⟩⟩,⟨⟨(R Z535 u9 9),Z4757,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1535 32),Z5749,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2243 48),(R (R (R Z6920 u21 21) u75 75) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3100,(R (R Z7575 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z738,Z5097,Z738,Z738⟩,⟨Z1752,(R (R Z5906 u21 21) u85 85),Z1752,Z1752⟩,⟨(R u112 Z2388 112),(R (R Z7108 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7776,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u68 Z1034 68),Z5267,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u54 Z1936 54),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7295 u21 21) u75 75) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3666,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1181,Z5312,Z1181,Z1181⟩,⟨Z1996,Z6320,Z1996,Z1996⟩,⟨(R u49 Z2698 49),(R Z7323 u75 75),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u68 Z380 68),Z3874,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1395,Z5584,Z1395,Z1395⟩,⟨Z2164,Z6572,Z2164,Z2164⟩,⟨Z2987,Z7444,Z2987,Z2987⟩⟩,⟨⟨Z647,Z4904,Z647,Z647⟩,⟨(R u32 Z1582 32),Z5807,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2295,(R (R Z6978 u21 21) u85 85),Z2295,Z2295⟩,⟨(R Z3153 u121 121),(R (R Z7643 u21 21) u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5147,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1820,Z6080,Z1820,Z1820⟩,⟨(R u112 Z2436 112),Z7151,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3758,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1216 32),Z5423,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2024,Z6400,Z2024,Z2024⟩,⟨(R u54 (R Z2759 u50 50) 54),(R Z7355 u75 75),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,⟨(R u96 Z1444 96),Z5671,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2185,Z6632,Z2185,Z2185⟩,⟨Z3018,(R (R Z7503 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z669,Z4962,Z669,Z669⟩,⟨(R u96 Z1643 96),Z5834,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2333,(R Z7037 u75 75),Z2333,Z2333⟩,⟨(R Z3208 u118 118),(R (R Z7661 u21 21) u85 85),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5186,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u68 Z1859 68),Z6140,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2478 112),Z7201,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3443⟩⟩,⟨⟨⟨Z283,Z3810,Z283,Z283⟩,⟨(R u89 Z1286 89),Z5479,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2061 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2823,(R Z7379 u75 75),Z2823,Z2823⟩⟩,⟨⟨Z504,Z4652,Z504,Z504⟩,⟨(R u89 Z1505 89),Z5732,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2218,Z6710,Z2218,Z2218⟩,⟨Z3055,Z7540,Z3055,Z3055⟩⟩,⟨⟨Z706,Z5065,Z706,Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5862,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2352 48),Z7069,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3252,(R (R Z7684 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z1017,Z5247,Z1017,Z1017⟩,⟨Z1907,Z6202,Z1907,Z1907⟩,⟨(R u113 Z2552 113),(R (R Z7236 u21 21) u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3509⟩⟩,⟨⟨⟨Z330,Z3852,Z330,Z330⟩,⟨(R u89 Z1340 89),Z5506,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2113,(R (R Z6481 u21 21) u85 85),Z2113,Z2113⟩,⟨(R Z2888 u118 118),Z7410,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z591 u4 4),Z4773,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1549 96),Z5759,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),(R Z6925 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3105,Z7589,Z3105,Z3105⟩⟩,⟨⟨Z742,Z5103,Z742,Z742⟩,⟨(R Z1761 u66 66),Z5942,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2403 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3324,Z7791,Z3324,Z3324⟩⟩,⟨⟨(R u54 Z1114 54),Z5283,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1951,(R Z6264 u75 75),Z1951,Z1951⟩,⟨Z2670,(R Z7300 u75 75),Z2670,Z2670⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3697,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1193,Z5373,Z1193,Z1193⟩,⟨Z2010,Z6340,Z2010,Z2010⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7330 u75 75),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨(R u68 Z391 68),Z3878,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1404,Z5603,Z1404,Z1404⟩,⟨Z2169,Z6592,Z2169,Z2169⟩,⟨Z2991,Z7458,Z2991,Z2991⟩⟩,⟨⟨Z653,Z4916,Z653,Z653⟩,⟨(R u96 Z1602 96),Z5813,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2308,Z6992,Z2308,Z2308⟩,⟨Z3158,(R (R Z7648 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5161,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1843 u4 4),Z6100,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2461 48),(R Z7175 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3415⟩⟩,⟨⟨⟨Z247,Z3762,Z247,Z247⟩,⟨(R u96 Z1229 96),Z5442,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2028,Z6414,Z2028,Z2028⟩,⟨Z2796,(R Z7360 u75 75),Z2796,Z2796⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4232,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5698,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z6652,Z2189,Z2189⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7508 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z677,Z5028,Z677,Z677⟩,⟨(R u96 Z1647 96),Z5841,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2339,(R Z7053 u75 75),Z2339,Z2339⟩,⟨Z3223,(R (R Z7666 u21 21) u85 85),Z3223,Z3223⟩⟩,⟨⟨Z967,Z5197,Z967,Z967⟩,⟨Z1865,Z6156,Z1865,Z1865⟩,⟨(R u112 Z2482 112),(R (R Z7215 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3454⟩⟩,⟨⟨⟨Z293,Z3821,Z293,Z293⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5487,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2833,(R Z7386 u75 75),Z2833,Z2833⟩⟩,⟨⟨(R Z510 u66 66),Z4720,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1520 32),Z5739,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2229,(R (R Z6889 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3068,Z7551,Z3068,Z3068⟩⟩,⟨⟨Z718,Z5069,Z718,Z718⟩,⟨Z1712,Z5866,Z1712,Z1712⟩,⟨(R u48 Z2364 48),(R (R Z7083 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3262,Z7734,Z3262,Z3262⟩⟩,⟨⟨Z1022,Z5259,Z1022,Z1022⟩,⟨Z1922,Z6224,Z1922,Z1922⟩,⟨(R Z2574 u118 118),Z7257,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3515⟩⟩,⟨⟨⟨Z346,Z3858,Z346,Z346⟩,⟨Z1347,Z5540,Z1347,Z1347⟩,⟨(R Z2133 u121 121),(R (R Z6489 u21 21) u85 85),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨Z2946,Z7415,Z2946,Z2946⟩⟩,⟨⟨(R Z614 u75 75),Z4812,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1559 96),Z5777,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2260 48),Z6933,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3121,Z7598,Z3121,Z3121⟩⟩,⟨⟨Z749,Z5122,Z749,Z749⟩,⟨Z1770,Z6044,Z1770,Z1770⟩,⟨(R u48 Z2408 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3335,Z7802,Z3335,Z3335⟩⟩,⟨⟨(R Z1142 u85 85),Z5290,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1963,(R Z6278 u75 75),Z1963,Z1963⟩,⟨Z2674,(R Z7305 u75 75),Z2674,Z2674⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3704,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R Z1197 u85 85),Z5389,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2016,(R (R Z6356 u21 21) u85 85),Z2016,Z2016⟩,⟨(R u54 Z2744 54),(R (R (R Z7336 u21 21) u75 75) u85 85),(R u54 Z2744 54),(R u54 Z2744 54)⟩⟩,⟨⟨(R u65 Z437 65),Z3882,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1420 32),Z5628,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2176,Z6602,Z2176,Z2176⟩,⟨(R Z2995 u121 121),Z7472,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z658,Z4925,Z658,Z658⟩,⟨(R u96 Z1606 96),Z5819,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2313,Z7005,Z2313,Z2313⟩,⟨(R u54 Z3167 54),(R (R Z7652 u21 21) u85 85),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5173,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1847,Z6116,Z1847,Z1847⟩,⟨(R u48 Z2467 48),(R Z7181 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3424⟩⟩,⟨⟨⟨Z267,Z3767,Z267,Z267⟩,⟨(R u96 Z1238 96),Z5462,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6434,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2809 u51 51),(R Z7367 u75 75),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z488,Z4400,Z488,Z488⟩,⟨(R u96 Z1458 96),Z5706,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,Z6670,Z2203,Z2203⟩,⟨Z3044,Z7522,Z3044,Z3044⟩⟩,⟨⟨Z689,Z5057,Z689,Z689⟩,⟨(R u96 Z1651 96),Z5852,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2343,(R Z7058 u75 75),Z2343,Z2343⟩,⟨Z3233,(R (R Z7671 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5214,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6164,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2487 112),Z7224,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3464⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3830,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1327,Z5498,Z1327,Z1327⟩,⟨(R u112 Z2076 112),(R (R Z6467 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2838 u115 115),(R Z7394 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z519,Z4736,Z519,Z519⟩,⟨(R u32 Z1531 32),Z5744,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2238 u75 75),Z6899,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3078,(R (R Z7570 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z723,Z5077,Z723,Z723⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5871,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z7091,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7745,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u68 Z1027 68),Z5263,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u54 Z1930 54),(R Z6242 u75 75),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2647,Z7262,Z2647,Z2647⟩,Z3572⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3862,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1353,Z5562,Z1353,Z1353⟩,⟨Z2144,Z6536,Z2144,Z2144⟩,⟨Z2965,(R (R Z7425 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z628,Z4879,Z628,Z628⟩,⟨(R u32 Z1574 32),Z5785,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2274 112),Z6962,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3131 u57 57),Z7604,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z771 u75 75),Z5139,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6054 u21 21) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z7133,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3372⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5303,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),(R Z6288 u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2678 u115 115),(R Z7310 u75 75),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3660,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1173,Z5308,Z1173,Z1173⟩,⟨Z1989,(R (R Z6302 u21 21) u85 85),Z1989,Z1989⟩,⟨(R u54 (R u49 Z2687 49) 54),(R Z7317 u75 75),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩⟩,⟨⟨Z377,Z3869,Z377,Z377⟩,⟨(R Z1383 u25 25),Z5581,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2156,Z6560,Z2156,Z2156⟩,⟨Z2983,(R (R Z7431 u21 21) u85 85),Z2983,Z2983⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4900,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),Z5800,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2285 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3146,Z7615,Z3146,Z3146⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5144,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6072,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2433 112),Z7142,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3719,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1209 32),Z5413,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z6392,Z2021,Z2021⟩,⟨(R u54 (R Z2755 u50 50) 54),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4028,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1431 32),Z5649,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2182,Z6620,Z2182,Z2182⟩,⟨Z3005,Z7492,Z3005,Z3005⟩⟩,⟨⟨Z665,Z4935,Z665,Z665⟩,⟨(R u32 Z1631 32),Z5828,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2328,Z7023,Z2328,Z2328⟩,⟨Z3203,(R (R Z7658 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z927,Z5183,Z927,Z927⟩,⟨(R u68 Z1854 68),(R (R Z6124 u21 21) u85 85),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2475 112),Z7188,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3437⟩⟩,⟨⟨⟨Z277,Z3793,Z277,Z277⟩,⟨(R u96 Z1247 96),Z5476,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),(R (R Z6453 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2817,(R Z7374 u75 75),Z2817,Z2817⟩⟩,⟨⟨Z497,Z4600,Z497,Z497⟩,⟨(R u89 Z1498 89),Z5723,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2212,Z6700,Z2212,Z2212⟩,⟨(R (R Z3051 u115 115) u121 121),Z7535,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z702,Z5062,Z702,Z702⟩,⟨(R u96 Z1656 96),Z5858,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2349 48),(R Z7065 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3249,(R (R Z7677 u21 21) u85 85),Z3249,Z3249⟩⟩,⟨⟨(R Z1014 u4 4),Z5230,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1901,(R (R Z6185 u21 21) u85 85),Z1901,Z1901⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R Z7232 u21 21) u85 85),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,Z3493⟩⟩,⟨⟨⟨Z310,Z3848,Z310,Z310⟩,⟨(R u89 Z1337 89),Z5503,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6477 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2876,Z7405,Z2876,Z2876⟩⟩,⟨⟨Z565,Z4763,Z565,Z565⟩,⟨(R u96 Z1546 96),Z5752,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),(R Z6922 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3101,(R (R Z7576 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z739,Z5098,Z739,Z739⟩,⟨Z1755,Z5914,Z1755,Z1755⟩,⟨(R u112 Z2389 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7779,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1037,Z5272,Z1037,Z1037⟩,⟨Z1937,(R Z6256 u75 75),Z1937,Z1937⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7297 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3668,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1184,Z5323,Z1184,Z1184⟩,⟨Z2002,Z6324,Z2002,Z2002⟩,⟨(R u113 Z2718 113),(R Z7324 u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z382,Z3875,Z382,Z382⟩,⟨(R u89 Z1397 89),Z5585,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2165,Z6576,Z2165,Z2165⟩,⟨Z2988,Z7453,Z2988,Z2988⟩⟩,⟨⟨Z650,Z4906,Z650,Z650⟩,⟨(R u96 Z1599 96),Z5809,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2303,(R (R Z6979 u21 21) u85 85),Z2303,Z2303⟩,⟨(R Z3154 u121 121),(R (R Z7644 u21 21) u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5152,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1821,Z6088,Z1821,Z1821⟩,⟨(R u112 Z2437 112),Z7160,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),Z5427,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,(R (R Z6401 u21 21) u85 85),Z2025,Z2025⟩,⟨Z2787,(R Z7356 u75 75),Z2787,Z2787⟩⟩,⟨⟨Z475,Z4148,Z475,Z475⟩,⟨(R u96 Z1445 96),Z5679,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2186,Z6640,Z2186,Z2186⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7504 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z670,Z4965,Z670,Z670⟩,⟨(R u96 Z1644 96),Z5835,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2334,(R (R Z7041 u21 21) u85 85),Z2334,Z2334⟩,⟨(R Z3210 u118 118),(R (R Z7663 u21 21) u85 85),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5188,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u68 Z1860 68),Z6144,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2479 112),(R (R Z7203 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3445⟩⟩,⟨⟨⟨Z287,Z3813,Z287,Z287⟩,⟨(R u89 Z1292 89),Z5480,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u112 Z2064 112),(R (R Z6459 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2827,(R Z7380 u75 75),Z2827,Z2827⟩⟩,⟨⟨(R Z506 u66 66),Z4664,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u89 Z1511 89),Z5733,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2223,Z6712,Z2223,Z2223⟩,⟨Z3056,Z7542,Z3056,Z3056⟩⟩,⟨⟨Z714,Z5066,Z714,Z714⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5863,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2360 48),(R (R Z7070 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3258,(R (R Z7685 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨(R u68 Z1018 68),Z5253,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1918,Z6208,Z1918,Z1918⟩,⟨(R u113 Z2556 113),(R (R Z7237 u21 21) u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3510⟩⟩,⟨⟨⟨Z335,Z3854,Z335,Z335⟩,⟨(R u89 Z1341 89),Z5507,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2116,(R (R Z6484 u21 21) u85 85),Z2116,Z2116⟩,⟨(R Z2890 u118 118),(R (R Z7411 u21 21) u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u68 Z605 68),Z4775,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1556 96),Z5760,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),(R Z6926 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3108,Z7590,Z3108,Z3108⟩⟩,⟨⟨Z743,Z5104,Z743,Z743⟩,⟨(R Z1762 u66 66),Z5946,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2404 48),(R (R Z7114 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3328,Z7792,Z3328,Z3328⟩⟩,⟨⟨(R u54 Z1115 54),Z5284,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1955,(R Z6268 u75 75),Z1955,Z1955⟩,⟨Z2671,(R Z7301 u75 75),Z2671,Z2671⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3699,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1194,Z5374,Z1194,Z1194⟩,⟨Z2013,Z6344,Z2013,Z2013⟩,⟨(R u54 Z2736 54),(R (R (R Z7333 u21 21) u75 75) u85 85),(R u54 Z2736 54),(R u54 Z2736 54)⟩⟩,⟨⟨(R u68 Z392 68),Z3879,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R Z1411 u75 75),Z5608,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2170,Z6596,Z2170,Z2170⟩,⟨Z2992,Z7459,Z2992,Z2992⟩⟩,⟨⟨Z654,Z4919,Z654,Z654⟩,⟨(R u96 Z1603 96),Z5814,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2310,Z7001,Z2310,Z2310⟩,⟨(R u54 Z3163 54),(R (R Z7649 u21 21) u85 85),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z883,Z5163,Z883,Z883⟩,⟨(R Z1844 u4 4),Z6104,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2462 48),(R (R (R Z7176 u21 21) u75 75) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3417⟩⟩,⟨⟨⟨Z261,Z3763,Z261,Z261⟩,⟨(R u96 Z1232 96),Z5453,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2029,Z6420,Z2029,Z2029⟩,⟨Z2797,(R Z7361 u75 75),Z2797,Z2797⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4236,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5702,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2191,Z6660,Z2191,Z2191⟩,⟨Z3031,(R (R Z7509 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z678,Z5050,Z678,Z678⟩,⟨(R u96 Z1648 96),Z5846,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2340,(R Z7054 u75 75),Z2340,Z2340⟩,⟨Z3228,(R (R Z7667 u21 21) u85 85),Z3228,Z3228⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5203,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1871,Z6158,Z1871,Z1871⟩,⟨(R u112 Z2483 112),Z7217,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3455⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3823,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5491,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2834 u115 115),(R Z7387 u75 75),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z511 u66 66),Z4732,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1521 32),Z5741,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2232,Z6892,Z2232,Z2232⟩,⟨Z3074,Z7563,Z3074,Z3074⟩⟩,⟨⟨Z719,Z5070,Z719,Z719⟩,⟨Z1723,Z5868,Z1723,Z1723⟩,⟨(R u112 Z2375 112),Z7085,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3264,Z7737,Z3264,Z3264⟩⟩,⟨⟨(R u68 Z1023 68),Z5260,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1923,Z6228,Z1923,Z1923⟩,⟨Z2628,Z7258,Z2628,Z2628⟩,Z3536⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3859,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1348,Z5541,Z1348,Z1348⟩,⟨(R Z2134 u121 121),(R (R Z6490 u21 21) u85 85),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨Z2958,Z7416,Z2958,Z2958⟩⟩,⟨⟨Z618,Z4848,Z618,Z618⟩,⟨(R u96 Z1560 96),Z5779,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2261 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3126 u57 57),Z7601,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z764,Z5127,Z764,Z764⟩,⟨(R u3 Z1772 3),Z6048,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2409 48),Z7128,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3337,Z7829,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5291,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1968,(R Z6280 u75 75),Z1968,Z1968⟩,⟨(R Z2675 u115 115),(R Z7306 u75 75),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3706,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R Z1198 u85 85),Z5393,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2017,Z6372,Z2017,Z2017⟩,⟨(R u54 Z2748 54),(R (R (R Z7337 u21 21) u75 75) u85 85),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z3883,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u32 Z1424 32),Z5640,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2177,Z6604,Z2177,Z2177⟩,⟨(R Z2996 u121 121),Z7486,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z659,Z4926,Z659,Z659⟩,⟨(R u96 Z1607 96),Z5823,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2314,Z7006,Z2314,Z2314⟩,⟨(R u54 Z3175 54),(R (R Z7653 u21 21) u85 85),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5175,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u68 Z1848 68),Z6118,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2471 48),(R Z7182 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3425⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3769,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1241 96),Z5464,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z6436,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2810 u51 51),(R Z7369 u75 75),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z489,Z4492,Z489,Z489⟩,⟨Z1466,Z5707,Z1466,Z1466⟩,⟨Z2204,Z6672,Z2204,Z2204⟩,⟨(R (R Z3046 u115 115) u121 121),Z7525,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z690,Z5058,Z690,Z690⟩,⟨(R u96 Z1652 96),Z5853,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2344,(R Z7059 u75 75),Z2344,Z2344⟩,⟨Z3234,(R (R Z7672 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z989,Z5217,Z989,Z989⟩,⟨(R (R Z1896 u5 5) u33 33),Z6166,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7228 u21 21) u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3465⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3831,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1329 u25 25),Z5499,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2083,(R (R Z6468 u21 21) u85 85),Z2083,Z2083⟩,⟨(R Z2839 u115 115),(R Z7397 u75 75),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u3 Z521 3),Z4742,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u32 Z1532 32),Z5745,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2239 u75 75),(R Z6901 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3080,(R (R Z7571 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z735,Z5083,Z735,Z735⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5872,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z7092,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7769,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1028,Z5264,Z1028,Z1028⟩,⟨Z1931,(R Z6244 u75 75),Z1931,Z1931⟩,⟨Z2648,Z7287,Z2648,Z2648⟩,Z3594⟩⟩,⟨⟨⟨(R Z352 u67 67),Z3863,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1359,Z5563,Z1359,Z1359⟩,⟨Z2145,Z6540,Z2145,Z2145⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7426 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z634,Z4888,Z634,Z634⟩,⟨(R u32 Z1575 32),Z5788,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2275 112),Z6963,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3133,Z7605,Z3133,Z3133⟩⟩,⟨⟨(R Z773 u75 75),Z5140,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1796,(R (R Z6056 u21 21) u85 85),Z1796,Z1796⟩,⟨(R u112 Z2429 112),Z7134,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3375⟩,⟨⟨(R Z1147 u118 118),Z5304,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1975 u118 118),(R Z6290 u75 75),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2679 u115 115),(R Z7311 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33188 ok33188)
