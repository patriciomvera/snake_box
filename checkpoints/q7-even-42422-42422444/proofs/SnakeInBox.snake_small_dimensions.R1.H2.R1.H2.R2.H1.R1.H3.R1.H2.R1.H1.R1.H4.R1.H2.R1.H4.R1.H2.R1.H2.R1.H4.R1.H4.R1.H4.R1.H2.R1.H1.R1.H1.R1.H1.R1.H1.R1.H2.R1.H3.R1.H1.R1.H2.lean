import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s32625 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 3457357) (lf 7748515314347014651954) (lf 2113570)) (node (lf 10920724719606218145800) (lf 9372026936926361485336) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 981897982156300426) (lf 9298239977124063477814) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2039977) (lf 6051207670890045292552) (lf 2039977) (lf 2039977))) (node (node (lf 43433863667727) (lf 3277179) (lf 43433863667727) (lf 43433863667727)) (node (lf 1378133375302656034) (lf 7896107269240841109532) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14027448465) (lf 141296371138568) (lf 14027448465) (lf 14027448465)) (node (lf 1684412239320891446) (lf 90169483231246) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 100615985504407) (lf 5756068777307456864272) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622809) (lf 7896107270340352737310) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 270356) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 738672804811276310) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 9298059812248247402512) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516129) (lf 9371864818334892130348) (lf 516129) (lf 516129)) (node (lf 8389369885) (lf 13154394180) (lf 8389369885) (lf 8389369885)) (node (lf 3326245) (lf 115459727441956) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188989886728896521) (lf 3391835) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 130304007577765) (lf 9297870667660967264284) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 9372080998813587701818) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 9127706632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7600842263877932630150) (lf 756683904920084496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593222676) (lf 8855419025868775440412) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410953375891) (lf 141296371941384) (lf 120410953375891) (lf 120410953375891)) (node (lf 13946297033705294348346) (lf 909805197973864462) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1253401) (lf 6420169578360718196752) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 9150566932148176764958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368537) (lf 1157559254720086038) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 10067230742) (lf 3383707) (lf 3383707))) (node (node (lf 34636696838159) (lf 6346382606463792283672) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515697) (lf 8043618181331607306286) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 2105454) (lf 6376054863) (lf 6376054863)) (node (lf 3506477) (lf 14093533222) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13624254603) (lf 3178861) (lf 13624254603) (lf 13624254603)) (node (lf 61027123585063) (lf 9297933718055750565916) (lf 61027123585063) (lf 61027123585063)) (node (lf 8117504253868195217548) (lf 9372062994310682837068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856700463) (lf 9002749775282748817420) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674566190327676371080) (lf 711654505380560924) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633258007) (lf 9297915704756752678942) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400518164) (lf 882794047046451212) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792889672658419804) (lf 801730896981164052) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50031738740763) (lf 7895918111459421437968) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 8855256902879259574312) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 141297579900954) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522833) (lf 10335076378) (lf 3522833) (lf 3522833))) (node (node (lf 270365) (lf 7600770210677578252312) (lf 270365) (lf 270365)) (node (lf 14228717765) (lf 8855401021365870575662) (lf 14228717765) (lf 14228717765)) (node (lf 778333) (lf 1126007669787672644) (lf 778333) (lf 778333)) (node (lf 3522875) (lf 134152364916786) (lf 3522875) (lf 3522875)))) (node (node (node (lf 95118293049483) (lf 3309941) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703085) (lf 7896026204447548293148) (lf 7583703085) (lf 7583703085)) (node (lf 999913480378728590) (lf 9372081014206750490710) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 66528305913909) (lf 693632409685622798) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1243039678521868309) (lf 1116992771199516707) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639543) (lf 9371756724247253647390) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587159) (lf 10805690382) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138711704186634616894) (lf 966676) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120409073901723) (lf 7379481334988652527632) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 9298113868637915480104) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 1056806) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244315) (lf 801725403986542618) (lf 3244315) (lf 3244315))) (node (node (lf 99517413531813) (lf 9371765728147973521432) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490495625) (lf 9372080995515052818484) (lf 13490495625) (lf 13490495625)) (node (lf 1810649) (lf 141303619698804) (lf 1810649) (lf 1810649)) (node (lf 3162439) (lf 129756465823826) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 9799024774) (lf 3195219) (lf 909824989183164466) (lf 9799024774)) (node (lf 101716168319113) (lf 6420178592157042720796) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 8043681238323460374586) (lf 1679437) (lf 1679437)) (node (lf 16174882985) (lf 90169080578056) (lf 16174882985) (lf 16174882985))) (node (node (lf 1216014783430770703) (lf 3441021) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 102816485367955) (lf 7600977378459460927516) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027399313) (lf 9127075848) (lf 14027399313) (lf 14027399313)) (node (lf 13872528070710259286072) (lf 9529769998) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 100615985488019) (lf 6420151563962208682000) (lf 100615985488019) (lf 100615985488019)) (node (lf 67623924949019) (lf 7600977379558972555294) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385289) (lf 111061479538708) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 9002749780780306956310) (lf 3252619) (lf 3252619))) (node (node (lf 846764701413228684) (lf 7822347307946563190800) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 401441) (lf 9371927868729675431980) (lf 401441) (lf 401441)) (node (lf 14832853149) (lf 13557047370) (lf 14832853149) (lf 14832853149)) (node (lf 3260711) (lf 11006820388) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110510650499207) (lf 3408225) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739076749) (lf 7379454319987958022172) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 8855392028460266979400) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 7748434226463977652232) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1187857) (lf 963849490866135056) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 9298239962830412316700) (lf 134702322573477) (lf 134702322573477)) (node (lf 119860996235410) (lf 1157503178955145228) (lf 119860996235410) (lf 119860996235410)) (node (lf 140204578660539) (lf 82465922400276) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107210772) (lf 7822122127965194256400) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124085) (lf 9372026940224896368670) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 141297579245594) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 7231925400095752077334) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614550765582) (lf 7822122132363240767512) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 8855337970971087274030) (lf 2105521) (lf 2105521)) (node (lf 6375989279) (lf 966689) (lf 6375989279) (lf 6375989279)) (node (lf 3195187) (lf 966694) (lf 3195187) (lf 3195187)))) (node (node (node (lf 909811796654784651) (lf 3285391) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11142328850567662002190) (lf 7600842270470639566876) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7449731147) (lf 9298140911126400680014) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143666798638) (lf 97865930522636) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10403111059) (lf 927828389891694622) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407757334) (lf 8043555122140730982430) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206611) (lf 1157554856002420748) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792886373586534460) (lf 311316) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1270064576834289691) (lf 6420223621556246741008) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091061) (lf 7600959370658021179432) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 11006148641) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277077) (lf 97866870046746) (lf 3277077) (lf 3277077))) (node (node (lf 1319069) (lf 6715371531134182948888) (lf 1319069) (lf 1319069)) (node (lf 179226167328840) (lf 9371927869829187059758) (lf 179226167328840) (lf 179226167328840)) (node (lf 761945) (lf 141300801060938) (lf 761945) (lf 761945)) (node (lf 3408193) (lf 115461874925636) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112710479126669) (lf 3309943) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702701) (lf 9371765730346996776988) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 9372081028500401651824) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028021) (lf 5682272792713718054926) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30238650343447) (lf 1080977167783411747) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 8043600158137004769310) (lf 3825541145) (lf 3825541145)) (node (lf 5839151127) (lf 909815644944941070) (lf 5839151127) (lf 5839151127)) (node (lf 1153061709118423230) (lf 1062960569982205972) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 8043618172539944263826) (lf 8855220860888101011472) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325111) (lf 9371909852132142661672) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 111059332055078) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440925) (lf 11006165028) (lf 3440925) (lf 3440925))) (node (node (lf 12081004709) (lf 8855337958876459368472) (lf 12081004709) (lf 12081004709)) (node (lf 50033081294923) (lf 9371846809433940754486) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777873) (lf 5534653800828964536328) (lf 1777873) (lf 1777873)) (node (lf 3293511) (lf 137453047332946) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 82472902656135) (lf 3342675) (lf 909834884250943556) (lf 82472902656135)) (node (lf 12416524425) (lf 7379409283991684235292) (lf 12416524425) (lf 12416524425)) (node (lf 59928551710733) (lf 9298086856935755857978) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255283307) (lf 9127116808) (lf 8255283307) (lf 8255283307))) (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (node (lf 102266796662930) (lf 8855364982673246896156) (lf 102266796662930) (lf 102266796662930)) (node (lf 1522266157846528083) (lf 945844441561317384) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2056315) (lf 115458251046926) (lf 2056315) (lf 2056315))) (node (node (lf 118209782210711) (lf 7600743184681767469072) (lf 118209782210711) (lf 118209782210711)) (node (lf 138001394393267) (lf 7822347315643144585246) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973286937) (lf 141303619682324) (lf 5973286937) (lf 5973286937)) (node (lf 3318163) (lf 945838390623125526) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853224588) (lf 9298113855443775946768) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564857) (lf 9371756733043346669614) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 14093918290) (lf 16980353229) (lf 16980353229)) (node (lf 3408169) (lf 801730901544681508) (lf 3408169) (lf 3408169)))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062946280693858444) (lf 8043537106642709839900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323589) (lf 9372026963314640552008) (lf 130306155323589) (lf 130306155323589)) (node (lf 138554573168844) (lf 639588120819515404) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 44531361882121) (lf 819738698689306648) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675520925874) (lf 6715371534432717832222) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51132995625029) (lf 1157509776025010188) (lf 51132995625029) (lf 51132995625029)) (node (lf 138555311210682) (lf 945838390622994452) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 828750302635278472) (lf 9297861653864642740240) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094074925) (lf 7379481348182792060968) (lf 4094074925) (lf 4094074925)) (node (lf 52232909905995) (lf 909815645750247450) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326221) (lf 7453367393773962166294) (lf 3326221) (lf 3326221))) (node (node (lf 122606218043535) (lf 9297861658262689251352) (lf 122606218043535) (lf 122606218043535)) (node (lf 46734412161093) (lf 7822347324439237607470) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 16778535034) (lf 17114587355) (lf 17114587355)) (node (lf 3391797) (lf 1098986069003108390) (lf 3391797) (lf 3391797)))) (node (node (node (lf 42334217707533) (lf 3408241) (lf 42334217707533) (lf 42334217707533)) (node (lf 104465417232526) (lf 9297942725255005323292) (lf 104465417232526) (lf 104465417232526)) (node (lf 7449731087) (lf 9372062995410194464846) (lf 7449731087) (lf 7449731087)) (node (lf 111225898279995991998988336) (lf 129751768203276) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161240211) (lf 1080956277062172707) (lf 14161240211) (lf 14161240211)) (node (lf 104465954169010) (lf 7379481342685233922078) (lf 104465954169010) (lf 104465954169010)) (node (lf 990910679573217476) (lf 88520215658510) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 139105067180221) (lf 7919157268) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 102814874558611) (lf 8043537100045640073232) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 9371864816135868874792) (lf 1564735) (lf 1564735)) (node (lf 138003676356819) (lf 1157554857613033508) (lf 138003676356819) (lf 138003676356819)) (node (lf 3277079) (lf 129752707727386) (lf 3277079) (lf 3277079))) (node (node (lf 319523) (lf 7527046284777389129752) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 9372080992216517935150) (lf 1646665) (lf 1646665)) (node (lf 1056849) (lf 115459526410322) (lf 1056849) (lf 1056849)) (node (lf 3522881) (lf 13154304068) (lf 3522881) (lf 3522881)))) (node (node (node (lf 918820095555379338) (lf 3424633) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16174686381) (lf 7896044218846057807900) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 111061479989322) (lf 7583965261) (lf 7583965261)) (node (lf 138555110105268) (lf 7231799294908138962958) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1252030385236410391) (lf 1117009263874179107) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639145) (lf 7527109338470707314718) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 88520216395790) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056893) (lf 115456640434196) (lf 1056893) (lf 1056893))) (node (node (lf 1286173) (lf 7822239221555506102288) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 7527055302971760164908) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 17247944742) (lf 6241869901) (lf 6241869901)) (node (lf 3408159) (lf 1062939679260983332) (lf 3408159) (lf 3408159))) (node (node (lf 1324087980348203042) (lf 7896134288639582126104) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1486237360290627659) (lf 9298086854736732602422) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1712289) (lf 639585916427550728) (lf 1712289) (lf 1712289)) (node (lf 3424585) (lf 137454792163436) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 40134926016521) (lf 3473749) (lf 111058594152522) (lf 40134926016521)) (node (lf 59927477723149) (lf 7895918118056491204636) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344237589254090412032012) (lf 9150566947541339553850) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255266891) (lf 107761266884616) (lf 8255266891) (lf 8255266891))) (node (node (lf 113811198697611) (lf 3506559) (lf 113811198697611) (lf 113811198697611)) (node (lf 64324987412517) (lf 9371900838335818137628) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505596499) (lf 141296371875848) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727731871803) (lf 9530425358) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7896026205551489900690) (lf 8855121781696298680336) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 138001528610971) (lf 8855392005370522796062) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 10066599958) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 107762206408726) (lf 3449251) (lf 3449251))) (node (node (lf 52228882915351) (lf 9372026932528314974224) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548473) (lf 8855256906177794457646) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 15838748780) (lf 6376087639) (lf 6376087639)) (node (lf 3522857) (lf 1098968476951674916) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900812294652502150) (lf 3228003) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1433647) (lf 7527046286976412385308) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 9371900864724097204300) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063399170220) (lf 82472767504396) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849055752) (lf 1080947480969109528) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 7822176178857304195102) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 9395511308) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727732084797) (lf 945840589646282772) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1269787) (lf 6862900443329807499280) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 9371729708147047514152) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 1157554856941944858) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408145) (lf 945838393039405078) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140627843104910) (lf 6420178589958019465240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521466949) (lf 9298086850338686091310) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038111) (lf 97867340365874) (lf 14967038111) (lf 14967038111)) (node (lf 3359035) (lf 111062620389426) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1207006484530069517) (lf 3506545) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288719405) (lf 9371756723147742019612) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 9372081013107238862932) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153054011597390000) (lf 137448349712396) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 46731190542357) (lf 1144009971319816227) (lf 46731190542357) (lf 46731190542357)) (node (lf 104465887019158) (lf 9297942726354516951070) (lf 104465887019158) (lf 104465887019158)) (node (lf 1098999269854716100) (lf 1157509776159227918) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445872510601273245884) (lf 14093533204) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 120409073885339) (lf 6420241635954756255760) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341883) (lf 9298086847040151207976) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 1125990077601628196) (lf 138003676356763) (lf 138003676356763)) (node (lf 3424537) (lf 137449289236506) (lf 3424537) (lf 3424537))) (node (node (lf 10773132750418941878306) (lf 7379517368183718068248) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14027399365) (lf 8043618184630142189620) (lf 14027399365) (lf 14027399365)) (node (lf 1827033) (lf 141303082827884) (lf 1827033) (lf 1827033)) (node (lf 3227973) (lf 13556891722) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 9297996768450533867548) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 725156514947497992) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511255) (lf 7453178238191565750286) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1252047979033116695) (lf 1135024762163740707) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622745) (lf 9150422816960100646942) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962176150) (lf 1157562552718147598) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105597) (lf 84672461881366) (lf 2105597) (lf 2105597))) (node (node (lf 33537051025421) (lf 7822320286348798918672) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 7896026213243641315372) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 11946696754) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 1125990074983694372) (lf 3178789) (lf 3178789))) (node (node (lf 22542605918217) (lf 8855401009271242670104) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 9298113876334496874550) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040049) (lf 74774172827656) (lf 2040049) (lf 2040049)) (node (lf 3244363) (lf 16375529588) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 1138823) (lf 3490125) (lf 882803390882021426) (lf 1138823)) (node (lf 10920724719606218129416) (lf 9372080980121890029592) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 113263389532298) (lf 9372026953419035902006) (lf 113263389532298) (lf 113263389532298)) (node (lf 1646761) (lf 82472499068936) (lf 1646761) (lf 1646761))) (node (node (lf 1215997190170869775) (lf 3375485) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1378133375436873762) (lf 8043681221830785957916) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027432137) (lf 1157507576733286408) (lf 14027432137) (lf 14027432137)) (node (lf 1684415537855774774) (lf 8707601871202370748430) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 118208171548823) (lf 5829855753602429288464) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 8043681222930297585694) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 1318932) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 90170020102166) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 7600977371862391160848) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499761) (lf 8855364991469339918380) (lf 499761) (lf 499761)) (node (lf 14832853205) (lf 17248583748) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 129753378816036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188989886728962057) (lf 3473755) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 130304007577741) (lf 9371657643955939688476) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 9371864833728054919240) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 134149546344456) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7600842271574581174410) (lf 783705503086960656) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 101716973740197) (lf 9150566931048665137180) (lf 101716973740197) (lf 101716973740197)) (node (lf 119861130461395) (lf 1125988426656464904) (lf 119861130461395) (lf 119861130461395)) (node (lf 13946306040904549089338) (lf 78073245319182) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 13745439023113) (lf 6862891436130552741904) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004373065261210) (lf 9298140884738121613342) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 141297311465494) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 134150485868566) (lf 3178761) (lf 3178761))) (node (node (lf 86441664234464075638292494) (lf 6715317487938654404632) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515681) (lf 9297996778346138517550) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 16375513121) (lf 8523604055) (lf 8523604055)) (node (lf 3359023) (lf 15838576678) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10403045515) (lf 3244397) (lf 10403045515) (lf 10403045515)) (node (lf 61026049777679) (lf 9371720694350722990108) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 9372081008709192351820) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324271) (lf 738667312621846540) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7674638256168252850316) (lf 819740897712562204) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307581975) (lf 9371702681051725103134) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530437) (lf 1157532865769537548) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672658419772) (lf 945846087204503572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1270046982769180699) (lf 8043492064049366286352) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091067) (lf 9297978760649094119464) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 1157562553523453978) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178773) (lf 909811792090546202) (lf 3178773) (lf 3178773))) (node (node (lf 270361) (lf 8043492068447412797464) (lf 270361) (lf 270361)) (node (lf 14228750533) (lf 9150548926545760272430) (lf 14228750533) (lf 14228750533)) (node (lf 778329) (lf 945866983227408458) (lf 778329) (lf 778329)) (node (lf 3277119) (lf 11946344498) (lf 3277119) (lf 3277119)))) (node (node (node (lf 112710479093899) (lf 3211639) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288670225) (lf 8043600157037493141532) (lf 3288670225) (lf 3288670225)) (node (lf 122059751022734) (lf 9372026973210245202010) (lf 122059751022734) (lf 122059751022734)) (node (lf 1675405039931916340) (lf 9529622542) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1243039680132481045) (lf 1144014369366392867) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825639465) (lf 6863008537417445982238) (lf 3825639465) (lf 3825639465)) (node (lf 5973401623) (lf 9530515470) (lf 5973401623) (lf 5973401623)) (node (lf 115457138711704186097745982) (lf 16778215444) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 120409073868939) (lf 7527055287578597376016) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341871) (lf 9371900844932887904296) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675210) (lf 2105382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277083) (lf 909811794506760218) (lf 3277083) (lf 3277083))) (node (node (lf 98967590600869) (lf 8043618169236979400728) (lf 98967590600869) (lf 98967590600869)) (node (lf 14564270217) (lf 8043618185729653817398) (lf 14564270217) (lf 14564270217)) (node (lf 1810641) (lf 1157562559563251828) (lf 1810641) (lf 1810641)) (node (lf 3211591) (lf 14093762642) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 9597689991) (lf 3227987) (lf 9224281861844227407922) (lf 9597689991)) (node (lf 12416524453) (lf 6641539521041959993372) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688581) (lf 8043699252721969889338) (lf 51132458688581) (lf 51132458688581)) (node (lf 16711753897) (lf 6567779555349635563528) (lf 16711753897) (lf 16711753897))) (node (node (lf 96216999387275) (lf 3473789) (lf 96216999387275) (lf 96216999387275)) (node (lf 102266796671155) (lf 8043699236229295472668) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948497) (lf 10805641224) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710125068344) (lf 97866064740366) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 118208171532435) (lf 6715299469142098378768) (lf 118208171532435) (lf 118208171532435)) (node (lf 11585104751533025091634) (lf 7896125284738862252062) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901717) (lf 141301337702420) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 738672810179985430) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489084556) (lf 9298086833846011674640) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1056817) (lf 9372026947921477763116) (lf 1056817) (lf 1056817)) (node (lf 14832804045) (lf 17248632906) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 137449960325156) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92919001391241) (lf 3440993) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304812884109) (lf 7600815248872875294748) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629963) (lf 9298113886230101524552) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091565) (lf 909801899438981128) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9346855575561) (lf 1080943082922598416) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 9372026939125384740892) (lf 134702591025317) (lf 134702591025317)) (node (lf 119861130453138) (lf 88520081440780) (lf 119861130453138) (lf 119861130453138)) (node (lf 139654890217690) (lf 10066509844) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 84628054252200188107210760) (lf 7895909104260166680592) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124077) (lf 9372062969021915398174) (lf 4094124077) (lf 4094124077)) (node (lf 51133398278171) (lf 10335035418) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178765) (lf 7453286328980669349910) (lf 3178765) (lf 3178765))) (node (node (lf 87421577519247) (lf 7895909108658213191704) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105505) (lf 9298059828740921819182) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 1319030) (lf 8523603999) (lf 8523603999)) (node (lf 3277107) (lf 16778215462) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 104465417232526) (lf 7822203199355556839452) (lf 104465417232526) (lf 104465417232526)) (node (lf 5302214671) (lf 9371927887421373104206) (lf 5302214671) (lf 5302214671)) (node (lf 13503584177088541343790) (lf 107761535320076) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 12013723795) (lf 963857187447529502) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 9371720695450234617886) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319301) (lf 88520082243596) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067245805) (lf 107756703236116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87421711769747) (lf 7379454313390888255504) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 7896107275837910876200) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139083) (lf 11007172644) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326229) (lf 107762474844186) (lf 3326229) (lf 3326229))) (node (node (lf 1319065) (lf 7895963151853741735960) (lf 1319065) (lf 1319065)) (node (lf 21878128712) (lf 9298239972726016966702) (lf 21878128712) (lf 21878128712)) (node (lf 761937) (lf 1098989370558283850) (lf 761937) (lf 761937)) (node (lf 3440961) (lf 129755526299716) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112711552868493) (lf 3342711) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702673) (lf 7379535384781250838556) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 9372081032898448162936) (lf 7583965263) (lf 7583965263)) (node (lf 136905641074869) (lf 6051207674188580175886) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47830836387863) (lf 1144027563506122787) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 8855256897381701435422) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 945844441963970574) (lf 65426781003799) (lf 65426781003799)) (node (lf 140754602934462) (lf 111058056986644) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 8043618172539944263818) (lf 9297942718657935556624) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 9298239969427482083368) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 141303082745894) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473693) (lf 801730896981180452) (lf 3473693) (lf 3473693))) (node (node (lf 30239724216359) (lf 9298059816646293913624) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829174317131) (lf 9371864823832450269238) (lf 58829174317131) (lf 58829174317131)) (node (lf 2105561) (lf 76974940848136) (lf 2105561) (lf 2105561)) (node (lf 3342663) (lf 15838593132) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1122313) (lf 3375445) (lf 1062957271581818948) (lf 1122313)) (node (lf 828759099802157192) (lf 7526983236581629083676) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 44535388872717) (lf 9371873833230728282170) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 74774172975112) (lf 7315742795) (lf 7315742795))) (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 7896161312436369653788) (lf 1482805) (lf 1482805)) (node (lf 1522266157846528083) (lf 1157540562082611208) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827377979499) (lf 129751902421006) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 118209782145159) (lf 7822104113566684741648) (lf 118209782145159) (lf 118209782145159)) (node (lf 138001394393243) (lf 8043708244528061857822) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901657) (lf 10805493780) (lf 8120901657) (lf 8120901657)) (node (lf 3326211) (lf 82470754369558) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 9371900831738748370960) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 7379517380278345973806) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 17248698450) (lf 14832738461) (lf 14832738461)) (node (lf 3424553) (lf 882795694837497892) (lf 3424553) (lf 3424553)))) (node (node (node (lf 756688309946753158) (lf 3539297) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1062952877965025420) (lf 9297915703657241051164) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912724033677) (lf 9372081006510169096264) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554573168812) (lf 738667307118788620) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 82208726765350394861289480) (lf 837753097467224088) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1098979476296319140) (lf 6862945487022662680606) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327135158341) (lf 738678858970333196) (lf 64327135158341) (lf 64327135158341)) (node (lf 139654822838458) (lf 82471291109396) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 972878685320454294) (lf 9371648630159615164432) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074909) (lf 7600842277067709333544) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905947) (lf 1157536165243994138) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 7748515298953851863062) (lf 3211535) (lf 3211535))) (node (node (lf 122608365592719) (lf 9371648634557661675544) (lf 122608365592719) (lf 122608365592719)) (node (lf 1459212463857270853) (lf 7896134300734210031662) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 17249026170) (lf 14967070879) (lf 14967070879)) (node (lf 3424565) (lf 1098993765584617510) (lf 3424565) (lf 3424565)))) (node (node (node (lf 42334217805837) (lf 3441009) (lf 42334217805837) (lf 42334217805837)) (node (lf 104465417232526) (lf 9371729701549977747484) (lf 104465417232526) (lf 104465417232526)) (node (lf 61029271330831) (lf 9372081009808703979598) (lf 61029271330831) (lf 61029271330831)) (node (lf 13577380161132323012656) (lf 9396142092) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14161436819) (lf 927837185984806947) (lf 14161436819) (lf 14161436819)) (node (lf 855785096552530070) (lf 7600842271570151194654) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1098999269854716114) (lf 725162012908371982) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445872513900345131196) (lf 11945787412) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 120407060603027) (lf 8855193839290336739344) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341815) (lf 7822347321140702724136) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 141298250924068) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 10335666202) (lf 3293463) (lf 3293463))) (node (node (lf 417827) (lf 7600842268271616311320) (lf 417827) (lf 417827)) (node (lf 5436416069) (lf 6863008549512073887796) (lf 5436416069) (lf 5436416069)) (node (lf 663585) (lf 141301337997394) (lf 663585) (lf 663585)) (node (lf 3547567) (lf 137452107808836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 918828891648401546) (lf 3449251) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879653521) (lf 8043618171436002656284) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 141303082745889) (lf 5436448785) (lf 5436448785)) (node (lf 136355885252788) (lf 7748308128972945932302) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1252047977422454807) (lf 1144030862041055267) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639129) (lf 7822257243650597011486) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 141296774529038) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056889) (lf 129749754937364) (lf 1056889) (lf 1056889))) (node (node (lf 15944730714125) (lf 9371765723749927010320) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 8855220876281263800364) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 137449758998566) (lf 8389369947) (lf 8389369947)) (node (lf 3440927) (lf 90167335764004) (lf 3440927) (lf 3440927))) (node (node (lf 1384489) (lf 8855364980474223640600) (lf 1384489) (lf 1384489)) (node (lf 1486246156383649867) (lf 9371873831031705026614) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 9445732885817342951584) (lf 78074452492296) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457353) (lf 16375513198) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 40134926082057) (lf 3490133) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865974057410572) (lf 8043492070646436053020) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939109294114947084) (lf 9298140900131284402234) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 111059801817096) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955783) (lf 3539327) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412501) (lf 8855401011470265925660) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953392339) (lf 1098966828892192776) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827243630651) (lf 137448483930126) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 7896026202252887867526) (lf 9297843639466133225488) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260109979) (lf 9371900839435329765406) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384921) (lf 10805755926) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 111060741341206) (lf 3482023) (lf 3482023))) (node (node (lf 34636696870927) (lf 9372062961325334003728) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 9150404811357684154414) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 17248911468) (lf 6376087631) (lf 6376087631)) (node (lf 3375405) (lf 11945787430) (lf 3375405) (lf 3375405)))) (node (node (node (lf 900812294652559497) (lf 3260771) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 26941189316623) (lf 7600833263271384809500) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 9371909871923351961676) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574827) (lf 84671790792716) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 79724190736521) (lf 1116976278524944408) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638307680295) (lf 7895963155152276619294) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995510293) (lf 10805673996) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366109) (lf 1125984577425457172) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 32437673631771) (lf 7379409277394614468624) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 7379517376979811090472) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 88521021702170) (lf 67626072694811) (lf 67626072694811)) (node (lf 3440913) (lf 82471291830294) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140627843072142) (lf 6641539518842936737816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 9371873826633658515502) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 141299190513714) (lf 17114587343) (lf 17114587343)) (node (lf 3440955) (lf 115460666966066) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1207006484530167821) (lf 3539313) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3288719401) (lf 6863008536317934354460) (lf 3288719401) (lf 3288719401)) (node (lf 122059751022794) (lf 9298239994716249522262) (lf 122059751022794) (lf 122059751022794)) (node (lf 2007157) (lf 9002812825677532119052) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 963869282075574307) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655861) (lf 9371729702649489375262) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 88520215805966) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 15838576660) (lf 2089087) (lf 2089087))) (node (node (lf 120407194820755) (lf 7600833256674315042832) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228309039) (lf 9371873823335123632168) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 1157562554194542628) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490073) (lf 7231925402294775332890) (lf 3490073) (lf 3490073))) (node (node (lf 1315075283132653602) (lf 7600878297068635340824) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 114912455598217) (lf 9371864822732938641460) (lf 114912455598217) (lf 114912455598217)) (node (lf 1827025) (lf 1126029660020228204) (lf 1827025) (lf 1827025)) (node (lf 3260741) (lf 134153975529546) (lf 3260741) (lf 3260741)))) (node (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 32439284441139) (lf 9371783744745506291740) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 1157502079175065608) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511223) (lf 7748326143371455447054) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 87421443301523) (lf 1144031961552699427) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622837) (lf 9297996769550045495326) (lf 16711622837) (lf 16711622837)) (node (lf 118761685926038) (lf 141297310679060) (lf 118761685926038) (lf 118761685926038)) (node (lf 2105593) (lf 6567734527049943171094) (lf 2105593) (lf 2105593))) (node (node (lf 51129237069837) (lf 7896107262643771342864) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 9371765739143089799212) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 17248436274) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 97867541135396) (lf 3195173) (lf 3195173))) (node (node (lf 26940786663433) (lf 9298122867041077215256) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813212455051) (lf 9371900852629469298742) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974473) (lf 1098953083653881864) (lf 1974473) (lf 1974473)) (node (lf 3293515) (lf 137455329034356) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 1204359) (lf 3359055) (lf 7748542335944778924082) (lf 1204359)) (node (lf 97318121808009) (lf 6198817663272125448220) (lf 97318121808009) (lf 97318121808009)) (node (lf 119860459298954) (lf 9372062982216054931510) (lf 119860459298954) (lf 119860459298954)) (node (lf 16712081609) (lf 84671522357256) (lf 16712081609) (lf 16712081609))) (node (node (lf 1216014782356914191) (lf 3391869) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 102816619602099) (lf 8855337961075482624028) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 88519813152776) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 738668411596603406) (lf 2039929) (lf 2039929))) (node (node (lf 118207768879239) (lf 6198790635077291409424) (lf 118207768879239) (lf 118207768879239)) (node (lf 33539064487963) (lf 8855337962174994251806) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901719) (lf 2105364) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 6567779563046216957974) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186381) (lf 7896125277042280857616) (lf 103914386186381) (lf 103914386186381)) (node (lf 466993) (lf 9371873825534146887724) (lf 466993) (lf 466993)) (node (lf 14832853197) (lf 13556596769) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 11006754852) (lf 3211559) (lf 3211559)))) (node (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915460010125) (lf 6715371533333206204444) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 8855365006862502707272) (lf 121509793849541) (lf 121509793849541)) (node (lf 68726792233005) (lf 9127772168) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7600842271574581174406) (lf 900799095143424016) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 134702591025331) (lf 9298140883638609985564) (lf 134702591025331) (lf 134702591025331)) (node (lf 981902380739747986) (lf 1157562552315494408) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204713140443) (lf 693636807732150292) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 31337759301653) (lf 7379400270195359711248) (lf 31337759301653) (lf 31337759301653)) (node (lf 1126003273486450842) (lf 9371927861033094037534) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711884953) (lf 1125988427595989014) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 10067296278) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550798358) (lf 6862891440528599253016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105529) (lf 9371783754641110941742) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 16375881844) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 901158) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624270987) (lf 3211631) (lf 13624270987) (lf 13624270987)) (node (lf 61027123585039) (lf 6862972507520915324956) (lf 61027123585039) (lf 61027123585039)) (node (lf 8707854109071898083468) (lf 7896161339924160348238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076637231) (lf 9395552268) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7674638256168252850312) (lf 783713199668355102) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 6862963501421172195358) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771155) (lf 1157540562351046668) (lf 134704738771155) (lf 134704738771155)) (node (lf 114852675792889672658288700) (lf 90167335747604) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1270064574955225115) (lf 9371657637358869921808) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685058221) (lf 9371765736944066543656) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 90170758316068) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195157) (lf 84669777625114) (lf 3195157) (lf 3195157))) (node (node (lf 270353) (lf 9297870665461944008728) (lf 270353) (lf 270353)) (node (lf 5839118409) (lf 9298122879135705120814) (lf 5839118409) (lf 5839118409)) (node (lf 778321) (lf 1062960573539254346) (lf 778321) (lf 778321)) (node (lf 3350935) (lf 137450899849266) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112711552835723) (lf 3252619) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703081) (lf 8855256896282189807644) (lf 7583703081) (lf 7583703081)) (node (lf 122059683872910) (lf 9372081016405773746266) (lf 122059683872910) (lf 122059683872910)) (node (lf 1675407238955171892) (lf 78072707710990) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1243039680132513813) (lf 963872580610506787) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3825639449) (lf 7379517371482252951582) (lf 3825639449) (lf 3825639449)) (node (lf 6376054867) (lf 17248141326) (lf 6376054867) (lf 6376054867)) (node (lf 115457138711701987074490430) (lf 97864454127636) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 6862900449933387776138) (lf 7600842263873569800208) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341855) (lf 8855401018067335692328) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 141300398063654) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375389) (lf 909811795043631130) (lf 3375389) (lf 3375389))) (node (node (lf 11544101029) (lf 7822320290746845429784) (lf 11544101029) (lf 11544101029)) (node (lf 972891882211803272) (lf 7896107283534492270646) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2105565) (lf 137449758998646) (lf 2105565) (lf 2105565)) (node (lf 3227975) (lf 134154512400466) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 10134560903) (lf 3277139) (lf 945853785665323058) (lf 10134560903)) (node (lf 11342749833) (lf 6715326497336932417564) (lf 11342749833) (lf 11342749833)) (node (lf 59928551710789) (lf 9371864826031473524794) (lf 59928551710789) (lf 59928551710789)) (node (lf 136355549610152) (lf 7748371176069194350600) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 96216999387271) (lf 3506557) (lf 96216999387271) (lf 96216999387271)) (node (lf 100067639189650) (lf 9371864809538799108124) (lf 100067639189650) (lf 100067639189650)) (node (lf 1728595) (lf 1157522969896304648) (lf 1728595) (lf 1728595)) (node (lf 16712114393) (lf 107761669537806) (lf 16712114393) (lf 16712114393))) (node (node (lf 100615985488007) (lf 7379382255796850196496) (lf 100615985488007) (lf 100615985488007)) (node (lf 11585104751533025091610) (lf 8043699237328807100446) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385241) (lf 129753177489428) (lf 5973385241) (lf 5973385241)) (node (lf 3285391) (lf 10066640918) (lf 3285391) (lf 3285391))) (node (node (lf 990895282853224602) (lf 7896161305839299887120) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788214909369626001440) (lf 9372080991117006307372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 14093533217) (lf 16980353237) (lf 16980353237)) (node (lf 3326247) (lf 7231925407792333471780) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110511187435657) (lf 3473761) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580074636) (lf 7822176177757792567324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 8855401035659521736776) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057627309) (lf 1062924286769856520) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175854093) (lf 756688302966595608) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702859460773) (lf 9372080982320913285148) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 141296639574028) (lf 1744981) (lf 1744981)) (node (lf 139654890217658) (lf 801723200399654932) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 84628054252200188107194376) (lf 8043483056850111528976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124061) (lf 9372080983420424912926) (lf 4094124061) (lf 4094124061)) (node (lf 51133398212635) (lf 10805788698) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244301) (lf 7748434234160559046678) (lf 3244301) (lf 3244301))) (node (node (lf 105014032031895) (lf 8043483061248158040088) (lf 105014032031895) (lf 105014032031895)) (node (lf 9445588753034933305504) (lf 7600977388355065577518) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 2105462) (lf 14967070935) (lf 14967070935)) (node (lf 3309875) (lf 909824986230177830) (lf 3309875) (lf 3309875)))) (node (node (node (lf 24740957921293) (lf 3342703) (lf 24740957921293) (lf 24740957921293)) (node (lf 12752126127) (lf 8043564128240474112028) (lf 12752126127) (lf 12752126127)) (node (lf 61028197556239) (lf 9298239990318203011150) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584176538449985582) (lf 111060070252556) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14161207443) (lf 1116979577059827742) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 6715398556030482104350) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704738771141) (lf 1125988426924900364) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067245757) (lf 115454224154644) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 102815008792731) (lf 7600815242275805528080) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091053) (lf 8855337967672552390696) (lf 16980091053) (lf 16980091053)) (node (lf 121510733373595) (lf 11006910500) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162391) (lf 111061009776666) (lf 3162391) (lf 3162391))) (node (node (lf 1319057) (lf 8855193843688383250456) (lf 1319057) (lf 1319057)) (node (lf 21878194248) (lf 9372026949020989390894) (lf 21878194248) (lf 21878194248)) (node (lf 729169) (lf 111061479899210) (lf 729169) (lf 729169)) (node (lf 3473729) (lf 13154238532) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112711552966797) (lf 3375481) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686313) (lf 7527109337371195686940) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 88520082333708) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 675618011981463566) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447000599) (lf 963886874261880867) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639513) (lf 9371765731446508404766) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 1062938032275816462) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105473) (lf 1098989367538040852) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 9371756716550672252944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325087) (lf 9372026945722454507560) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956382669815962) (lf 17247879206) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 882795691481808932) (lf 3490077) (lf 3490077))) (node (node (lf 1324083581899038754) (lf 7896125281440327368728) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829979623499) (lf 7896134305132256542774) (lf 58829979623499) (lf 58829979623499)) (node (lf 1777825) (lf 630578722541502472) (lf 1777825) (lf 1777825)) (node (lf 3375433) (lf 134156257230956) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 22541666230281) (lf 3391829) (lf 107760059269188) (lf 22541666230281)) (node (lf 1417261) (lf 7600770212876601507868) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 8043735281518988918842) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255299691) (lf 74774709846024) (lf 8255299691) (lf 8255299691))) (node (node (lf 96217938911371) (lf 3408255) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538661834789) (lf 8043735265026314502172) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823237144659) (lf 1157554855733985288) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827377979483) (lf 9530359822) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6715326495144419672198) (lf 7895891089861657165840) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276699) (lf 7896161313535881281566) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384981) (lf 137449758998548) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 82471291240470) (lf 3350935) (lf 3350935))) (node (node (lf 17044242358287) (lf 9298122862643030704144) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564833) (lf 7600878309163263246382) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 15838576673) (lf 16980353181) (lf 16980353181)) (node (lf 3457321) (lf 945846089620799524) (lf 3457321) (lf 3457321)))) (node (node (node (lf 900803498022609030) (lf 3162467) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062952877763625100) (lf 9371702679952213475356) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 8855365009061525962828) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957301805228) (lf 9395404812) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 82209907429036952849072140) (lf 900803493189935128) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1098981675319574692) (lf 7379454321087469649950) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 46734814781461) (lf 1157515273583230988) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 10334978068) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576584) (lf 6198817656675055681552) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 7822203205952626606120) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 1157540563290570778) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 7748542320551616135190) (lf 3244303) (lf 3244303))) (node (node (lf 7010483411371519295630) (lf 6198817661073102192664) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 178125984563269) (lf 8043708253324154880046) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967038159) (lf 1157554858552557618) (lf 14967038159) (lf 14967038159)) (node (lf 3359031) (lf 134148204118054) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1206988891270283277) (lf 3457393) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12752117902) (lf 6862999529118679597084) (lf 12752117902) (lf 12752117902)) (node (lf 100949364644900102929465358) (lf 9298239993616737894484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132188794928) (lf 134149814779916) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 945853788618670227) (lf 963865983540641827) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101167352135830) (lf 7822203200455068467230) (lf 101167352135830) (lf 101167352135830)) (node (lf 1098997070630109380) (lf 1157507577135939598) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445872513900345000124) (lf 13153894420) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 102814874558603) (lf 9297915697060171284496) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341807) (lf 7896134297435675148328) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 90170758971428) (lf 138003676356811) (lf 138003676356811)) (node (lf 3326231) (lf 134150754304026) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 8855220865286147522584) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 8043600170231632674868) (lf 4899512329) (lf 4899512329)) (node (lf 106390194915959185433296928) (lf 1157559260491448428) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178821) (lf 115462277578826) (lf 3178821) (lf 3178821)))) (node (node (node (lf 918828892453707914) (lf 3473785) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16174686377) (lf 8855274910680699322396) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 134151224172660) (lf 7583965257) (lf 7583965257)) (node (lf 138554908508340) (lf 84671925010446) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 10256777044239291973655) (lf 981902372551442467) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16711622839) (lf 8043618172535514284062) (lf 16711622839) (lf 16711622839)) (node (lf 122060287959250) (lf 88520216461326) (lf 122060287959250) (lf 122060287959250)) (node (lf 1056881) (lf 134148204118036) (lf 1056881) (lf 1056881))) (node (node (lf 33537051025429) (lf 8043618164838932889616) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325175) (lf 9297942734051098345516) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 141304022384678) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 1098968476816818212) (lf 3490079) (lf 3490079))) (node (node (lf 26940786663461) (lf 9298086838244058185752) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486246157188956235) (lf 7896161326730020814902) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 876579) (lf 675614712372822024) (lf 876579) (lf 876579)) (node (lf 3539273) (lf 966766) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1188972293469110281) (lf 3539285) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 90673421238059478307602444) (lf 8855148809891132719132) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114897932) (lf 9371927876426256826426) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930667) (lf 115457848393736) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6420178585566483398790) (lf 684626310546522128) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 9298122869240100470812) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211795902611) (lf 1157559253780561928) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827243499579) (lf 7231925395697705566222) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7896026205551489900678) (lf 5829873768000938803216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 855787295844221082) (lf 9371909846634584522782) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564368585) (lf 17248206870) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 115458787917846) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915343) (lf 9372080975723843518480) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 9371765740242601426990) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 901153) (lf 8523604059) (lf 8523604059)) (node (lf 3391789) (lf 13153894438) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 7822194192156302082076) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629901) (lf 9371927886321861476428) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574799) (lf 7748326142271943819276) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697059469) (lf 1134990677302861848) (lf 114908697059469) (lf 114908697059469)) (node (lf 30239992635415) (lf 8043537107742221467678) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 9396297740) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366077) (lf 90162503909396) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 50029859676187) (lf 7526983229984559317008) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 7822239234749645635624) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 141297579835418) (lf 67626072629275) (lf 67626072629275)) (node (lf 3457297) (lf 738675003834531866) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 6862900447727854010392) (lf 1318945) (lf 1318945)) (node (lf 116561924391109) (lf 8855392014166615818286) (lf 116561924391109) (lf 116561924391109)) (node (lf 14966972575) (lf 909834887673495620) (lf 14966972575) (lf 14966972575)) (node (lf 3473723) (lf 129754318340146) (lf 3473723) (lf 3473723)))) (node (node (node (lf 95117487743115) (lf 3178869) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703087) (lf 7600878299267658596380) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378728590) (lf 9372026971011221946454) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727597867093) (lf 76973733691404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801187861) (lf 954863182198259747) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655849) (lf 6862999530218191224862) (lf 3825655849) (lf 3825655849)) (node (lf 5973401683) (lf 141296773939214) (lf 5973401683) (lf 5973401683)) (node (lf 69827243729007) (lf 901140) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 102815008776331) (lf 7895981161854204739600) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228309023) (lf 7896161319033439420456) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 311329) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 7748434236359582302234) (lf 3522841) (lf 3522841))) (node (node (lf 1315079681179164706) (lf 8855256894083166552088) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14564270277) (lf 9371900851529957670964) (lf 14564270277) (lf 14564270277)) (node (lf 2105567) (lf 1157562559026380908) (lf 2105567) (lf 2105567)) (node (lf 3293509) (lf 13556957258) (lf 3293509) (lf 3293509)))) (node (node (node (lf 43432789811215) (lf 3195259) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289668611578937106466) (lf 7600959364060951412764) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14027448521) (lf 725157614459142152) (lf 14027448521) (lf 14027448521)) (node (lf 66528440148023) (lf 8707556835206096961550) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100615582834835) (lf 1144046255204073507) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416524441) (lf 9371783745845017919518) (lf 12416524441) (lf 12416524441)) (node (lf 122060287959190) (lf 141297579147284) (lf 122060287959190) (lf 122060287959190)) (node (lf 2105585) (lf 7748326147769501958166) (lf 2105585) (lf 2105585))) (node (node (lf 33537050976269) (lf 8043681215233716191248) (lf 33537050976269) (lf 33537050976269)) (node (lf 9371806279240076607646) (lf 8043618180232095678508) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369933) (lf 13153894433) (lf 8389369933) (lf 8389369933)) (node (lf 3260709) (lf 107763145932836) (lf 3260709) (lf 3260709))) (node (node (lf 31338833174537) (lf 9298140881439586730008) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410282221707) (lf 9371909859828724056118) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974441) (lf 74774709698568) (lf 1974441) (lf 1974441)) (node (lf 3342667) (lf 16778215542) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 1204363) (lf 3162451) (lf 909824988646293554) (lf 1204363)) (node (lf 11879653541) (lf 6346391615862070296604) (lf 11879653541) (lf 11879653541)) (node (lf 119860593516682) (lf 9372080996614564446262) (lf 119860593516682) (lf 119860593516682)) (node (lf 16712081577) (lf 6567734519353361776648) (lf 16712081577) (lf 16712081577))) (node (node (lf 1216014783430656015) (lf 3416479) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 100617462112403) (lf 9298059818845317169180) (lf 100617462112403) (lf 100617462112403)) (node (lf 16174948553) (lf 141296371286024) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950812216) (lf 738668412133474318) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118209782161559) (lf 6346364587667236257808) (lf 118209782161559) (lf 118209782161559)) (node (lf 67624193450035) (lf 9298059819944828796958) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401625) (lf 141300398063636) (lf 5973401625) (lf 5973401625)) (node (lf 3227907) (lf 7748371183765775745046) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 9371864802941729341456) (lf 121506572230797) (lf 121506572230797)) (node (lf 1056825) (lf 9298140892434703007788) (lf 1056825) (lf 1056825)) (node (lf 16980353243) (lf 13557309514) (lf 16980353243) (lf 16980353243)) (node (lf 3227943) (lf 134151425392676) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92918464454791) (lf 3375457) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304812884133) (lf 6862945485923151052828) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 9298086864632337252424) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845393964) (lf 137448081276936) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7600842271574514024582) (lf 927820693310300176) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915996995749) (lf 9371927859933582409756) (lf 103915996995749) (lf 103915996995749)) (node (lf 117661972979858) (lf 725157614727577612) (lf 117661972979858) (lf 117661972979858)) (node (lf 139105067032763) (lf 738672804676943892) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 31337759285257) (lf 7600761199080276983824) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 9298239963929923944478) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9150562459341049888920) (lf 88521021112346) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3293449) (lf 137449020801046) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614550798350) (lf 7526974227183351070744) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 7600959373956556062766) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 17248977012) (lf 8523604047) (lf 8523604047)) (node (lf 3162419) (lf 16375513126) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13624369291) (lf 3244399) (lf 13624369291) (lf 13624369291)) (node (lf 11142112670088899641358) (lf 7527055294175667142684) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 8855392031758801862734) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 76973733101580) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252833928) (lf 819741997224189982) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93694038668630720082395158) (lf 7527046288075924013086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330785989) (lf 1062938032141598732) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672121417788) (lf 90167872618516) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1270064576834273307) (lf 6346436645261274316816) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058205) (lf 8043618178033072422952) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 141298250334244) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227925) (lf 84670314496026) (lf 3227925) (lf 3227925))) (node (node (lf 1319071) (lf 6420223625954293252120) (lf 1319071) (lf 1319071)) (node (lf 179226167328840) (lf 9371909855430677545006) (lf 179226167328840) (lf 179226167328840)) (node (lf 778273) (lf 111061479833674) (lf 778273) (lf 778273)) (node (lf 3375425) (lf 111063828348996) (lf 3375425) (lf 3375425)))) (node (node (node (lf 95118293082253) (lf 3277175) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703057) (lf 9297978754052024352796) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 9372063014101892137072) (lf 1712209) (lf 1712209)) (node (lf 139104933028053) (lf 78073244581902) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237015) (lf 1144026463994478627) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 7822239229252087496734) (lf 8120639541) (lf 8120639541)) (node (lf 7986667603) (lf 882794047180668942) (lf 7986667603) (lf 7986667603)) (node (lf 140204578693311) (lf 1125997771565187092) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 8043492070650799079562) (lf 7822203192758487072784) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251522628260181950494) (lf 9298122875837170237480) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9224371956933029675162) (lf 111061479538726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391773) (lf 8707809043382299934746) (lf 3391773) (lf 3391773))) (node (node (lf 12080971941) (lf 7896107267041817853976) (lf 12080971941) (lf 12080971941)) (node (lf 1663051) (lf 9298059833138968330294) (lf 1663051) (lf 1663051)) (node (lf 1810593) (lf 141304022384758) (lf 1810593) (lf 1810593)) (node (lf 3260743) (lf 14093828178) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 10134610055) (lf 3293523) (lf 1062947375977168946) (lf 10134610055)) (node (lf 11879653513) (lf 6862900449926877265948) (lf 11879653513) (lf 11879653513)) (node (lf 42336231399437) (lf 8043708259921224646714) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 738665113598590984) (lf 7449976939) (lf 7449976939))) (node (node (lf 113809185431687) (lf 3539325) (lf 113809185431687) (lf 113809185431687)) (node (lf 102266662445202) (lf 7822347314543632957468) (lf 102266662445202) (lf 102266662445202)) (node (lf 50033618231379) (lf 909815644542287880) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410180837560) (lf 111060204470286) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 118208171532423) (lf 7526956208386795044880) (lf 118208171532423) (lf 118208171532423)) (node (lf 103916399648923) (lf 9371864810638310735902) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901705) (lf 141303082745876) (lf 8120901705) (lf 8120901705)) (node (lf 3293443) (lf 909809593067290646) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939724) (lf 8855391997673941401616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564861) (lf 7600869301964008489006) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 14094180434) (lf 14832803997) (lf 14832803997)) (node (lf 3375401) (lf 7748434241857140441124) (lf 3375401) (lf 3375401)))) (node (node (node (lf 110512261177481) (lf 3490145) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877965025444) (lf 7895963154052764991516) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886871693) (lf 9298239987019668127816) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 78074720927756) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854089) (lf 783709901133471768) (lf 26939175854089) (lf 26939175854089)) (node (lf 846777897163571364) (lf 6420223629252828135454) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48933972369477) (lf 1157507577001721868) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144052860663316666) (lf 909809593067159572) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 119307280507017) (lf 8855139796094808195088) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107771) (lf 6715398561528040243240) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978075) (lf 17248239642) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293453) (lf 801723204963287062) (lf 3293453) (lf 3293453))) (node (node (lf 122606218076311) (lf 8855139800492854706200) (lf 122606218076311) (lf 122606218076311)) (node (lf 1613893) (lf 9371864819434403758126) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 16778215457) (lf 14967070927) (lf 14967070927)) (node (lf 3326259) (lf 945863679390810150) (lf 3326259) (lf 3326259)))) (node (node (node (lf 42333143965709) (lf 3375473) (lf 42333143965709) (lf 42333143965709)) (node (lf 11812593806) (lf 8855220867485170778140) (lf 11812593806) (lf 11812593806)) (node (lf 7449862223) (lf 9372026966613175435342) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 115458116829196) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 1144001175226703902) (lf 12013756563) (lf 12013756563)) (node (lf 855785096552530070) (lf 6862972508620426952734) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 134705007206597) (lf 1157562552583929868) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067180253) (lf 134148203528212) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120407194837147) (lf 7895963147455695224848) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091037) (lf 9298059825442386935848) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066955) (lf 17248321572) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 115459056353306) (lf 3211543) (lf 3211543))) (node (node (lf 303139) (lf 9297915701458217795608) (lf 303139) (lf 303139)) (node (lf 21878194254) (lf 9372062977818008420398) (lf 21878194254) (lf 21878194254)) (node (lf 1056857) (lf 141301337931858) (lf 1056857) (lf 1056857)) (node (lf 3506497) (lf 134153572876356) (lf 3506497) (lf 3506497)))) (node (node (node (lf 774704907479523466) (lf 3408249) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879686289) (lf 7822257242551085383708) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 1319041) (lf 5436448841) (lf 5436448841)) (node (lf 138555110105300) (lf 82472901722126) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 47832447049751) (lf 981901273039798307) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 7379535385880762466334) (lf 12416639157) (lf 12416639157)) (node (lf 7986667543) (lf 1157554856136638478) (lf 7986667543) (lf 7986667543)) (node (lf 1056895) (lf 111058593857556) (lf 1056895) (lf 1056895))) (node (node (lf 8043618172539877081226) (lf 7379517363785671557136) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325179) (lf 9372080988917983051816) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 141303619682342) (lf 6241869909) (lf 6241869909)) (node (lf 3359007) (lf 945846087204519972) (lf 3359007) (lf 3359007))) (node (node (lf 1324087979945549858) (lf 9371864807339775852568) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 58829979639883) (lf 8855364996966898057270) (lf 58829979639883) (lf 58829979639883)) (node (lf 2105553) (lf 639585915219591176) (lf 2105553) (lf 2105553)) (node (lf 3408201) (lf 15838658668) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 40133852274697) (lf 3424597) (lf 945866979804856394) (lf 40133852274697)) (node (lf 59926403915789) (lf 7822131141761518780444) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 8855419042361449857082) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960523) (lf 97865662087176) (lf 7449960523) (lf 7449960523))) (node (node (lf 113810124955787) (lf 3473791) (lf 113810124955787) (lf 113810124955787)) (node (lf 29140480991253) (lf 8855392004271011168284) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823505580115) (lf 88519813742600) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827377979451) (lf 134149948997646) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7895918115861830975622) (lf 8043465042451602014224) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138001528610995) (lf 8043735266125826129950) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384969) (lf 1157515274254319638) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 97866601611286) (lf 3416479) (lf 3416479))) (node (node (lf 34636696870935) (lf 9298239956233342550032) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105535) (lf 7896026214343152943150) (lf 2105535) (lf 2105535)) (node (lf 1826911) (lf 15839010924) (lf 1826911) (lf 1826911)) (node (lf 3506473) (lf 90167873224740) (lf 3506473) (lf 3506473)))) (node (node (node (lf 900812294115631238) (lf 3195235) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8707709976289488437388) (lf 6862963500321660567580) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 9298086866831360507980) (lf 130306960629957) (lf 130306960629957)) (node (lf 138554371571884) (lf 1098955282677137420) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 82209907429036952849072136) (lf 963853888912646168) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1098981675520925860) (lf 7600815249972386922526) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135158293) (lf 141296639721484) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732084845) (lf 801725399422943252) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 972878685320454280) (lf 6346391609265000529936) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094009373) (lf 9297942731852075089960) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 1062938033081122842) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375377) (lf 909809596020375574) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627843104918) (lf 6346391613663047041048) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178126521434181) (lf 9150512897748741242926) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587351) (lf 1157559256599134258) (lf 17114587351) (lf 17114587351)) (node (lf 3522871) (lf 107764085456946) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1207006483456327693) (lf 3482023) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1450033) (lf 8043591149838238384156) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 9372026969911710318676) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177937) (lf 9396207628) (lf 16175177937) (lf 16175177937))) (node (node (lf 29139004497941) (lf 1080959575597105187) (lf 29139004497941) (lf 29139004497941)) (node (lf 104465954168982) (lf 7895990176750040891422) (lf 104465954168982) (lf 104465954168982)) (node (lf 1098999269653364932) (lf 725164211931660302) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445872513899808129212) (lf 13556596756) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 120407060603019) (lf 9371702673355143708688) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341791) (lf 8855364989270316662824) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 141298250989604) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408153) (lf 10335731738) (lf 3408153) (lf 3408153))) (node (node (lf 29140078370853) (lf 9297942723055982067736) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101460473106039078920) (lf 9371765743541136310324) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1827037) (lf 129753177571436) (lf 1827037) (lf 1827037)) (node (lf 3195205) (lf 129755928952906) (lf 3195205) (lf 3195205)))) (node (node (node (lf 918828892453732493) (lf 3506553) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686353) (lf 9150422815860589019164) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 137449759055994) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982617780) (lf 6567734522651896659982) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1252047979033067543) (lf 1117010363385823267) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622761) (lf 8855274911780210950174) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176150) (lf 1125988427059118094) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105599) (lf 7919747092) (lf 2105599) (lf 2105599))) (node (node (lf 51129237069845) (lf 7600959357463881646096) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 9371729710346070769708) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 11945787425) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 90167872634916) (lf 3522847) (lf 3522847))) (node (node (lf 31338833174565) (lf 9371873814539030609944) (lf 31338833174565) (lf 31338833174565)) (node (lf 1486246157188972619) (lf 8855392018564662329398) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 23757406242) (lf 9126969352) (lf 23757406242) (lf 23757406242)) (node (lf 3195211) (lf 16778215534) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1188989885655154697) (lf 3359067) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 97318390243469) (lf 9150296715071022415900) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 9372026955618059157562) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 129751499767816) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7600770206283894702214) (lf 711647908310794256) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568025198314593337380) (lf 9371909845535072895004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120410819158163) (lf 88519813808136) (lf 120410819158163) (lf 120410819158163)) (node (lf 67627146502203) (lf 7748434229762512535566) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 7896026205551422750854) (lf 6198808649475800924176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1126004373065261234) (lf 8855419026968287068190) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711885013) (lf 1157554856673509398) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 129752439291926) (lf 3547567) (lf 3547567))) (node (node (lf 52231030431771) (lf 5829873772398985314328) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105533) (lf 7600896323561772761134) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 1319022) (lf 6376087583) (lf 6376087583)) (node (lf 3457325) (lf 13556596774) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10403029131) (lf 3342691) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 8043555121041219354652) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 9372026965513663807564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 90169349013516) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697059465) (lf 1143997876691820568) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258023) (lf 8855193846986918133790) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400632852) (lf 17248124940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329235005) (lf 11006148628) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 50031738724379) (lf 7822131135164449013776) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 7896026211044618059816) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961290) (lf 88521021767706) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490065) (lf 90170288537626) (lf 3490065) (lf 3490065))) (node (node (lf 270367) (lf 7379409281792660979736) (lf 270367) (lf 270367)) (node (lf 13691846853) (lf 9298113871936450363438) (lf 13691846853) (lf 13691846853)) (node (lf 17114587295) (lf 1157554859760517188) (lf 17114587295) (lf 17114587295)) (node (lf 3506491) (lf 11946278962) (lf 3506491) (lf 3506491)))) (node (node (node (lf 112709673787531) (lf 3277173) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288702993) (lf 7822239228152575868956) (lf 3288702993) (lf 3288702993)) (node (lf 114363102478478) (lf 9372062999808240975958) (lf 114363102478478) (lf 114363102478478)) (node (lf 68727597867061) (lf 675618010907705358) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1243022086335823893) (lf 963870381587218467) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825655833) (lf 8043591150937750011934) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254355) (lf 9529729038) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975227999) (lf 16375513108) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120407194820747) (lf 9371720687753653223440) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341879) (lf 8855392010868080934952) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 1318950) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162395) (lf 801725403449671706) (lf 3162395) (lf 3162395))) (node (node (lf 1315079681447600162) (lf 9297978751853001097240) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 119310502109321) (lf 9372026952319524274228) (lf 119310502109321) (lf 119310502109321)) (node (lf 1826977) (lf 141303619682414) (lf 1826977) (lf 1826977)) (node (lf 3342661) (lf 137452510462026) (lf 3342661) (lf 3342661)))) (node (node (node (lf 43433863553039) (lf 3219847) (lf 43433863553039) (lf 43433863553039)) (node (lf 1378131176279400482) (lf 7822320292945868685340) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16174948559) (lf 1157503178686709768) (lf 16174948559) (lf 16174948559)) (node (lf 69826975031351) (lf 693632415322816526) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118207768879251) (lf 1144050653250650147) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622825) (lf 7600959365160463040542) (lf 16711622825) (lf 16711622825)) (node (lf 122060220809366) (lf 10804838420) (lf 122060220809366) (lf 122060220809366)) (node (lf 3162371) (lf 693636813906198550) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 8855337954478412857360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516145) (lf 7600977387255553949740) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 13154656324) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 111061680865316) (lf 3309861) (lf 3309861))) (node (node (lf 10920724719606218145828) (lf 9298239960631389061144) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 119860593524939) (lf 9371927874227233570870) (lf 119860593524939) (lf 119860593524939)) (node (lf 2040009) (lf 5682272789415183171592) (lf 2040009) (lf 2040009)) (node (lf 3391821) (lf 7453367409167124955186) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p32625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x301460385eb0bca196c32e8bfb09b20eec3064711847a25cc00a8701826e278211ec5ef07560ea411e46a38dee1bf460182650df6301417586f90c6218cc30d86ed0bde0eac1d4887110ea1c6438d88530f2a19541018479002625cc11ec06b018d076637e86f90c62102431982150dee238c37d83a5073e07cc11e866f0ce212b4265829303c20abc0698291060607641d483a5073e0e5c6a38d571aa61c243518d5883b307643bc877f0e021c443c187dd077207bc6b2487d8efe1e1641287dc847b1bdc30186fd0df218cc1d2839f047a1c368908bd68d4707bc30a87850f121c14386887d10ce1a8c3418b9d8a52136c255423d8dee1bec6028be90a1e1bf460184750df2186c60386ed07520e5c32f82e70d1621c46b78ddf0e32214c32a823d049a2e72891c873111144860f082b6a23f1c7c3ae511d827e1a646a147d58bee1f5443d8834a2371be437e83a9073e44661168632a22f1bf437c8632a22b17ac1d583a50266003409b51138bca0eac1cf8190a2230644534510f873e0e5c41d8320a21b0c6c0678290a217010c0b751098dfa1be4318480d89321c2e000880d10921c2a853c31b02c91c8e43d87228e131be437b87090d551e363c690a70799441e1d48397001e092a882c0d12207010c0045101853a077a87fc6f70b7617ca87ec36d02ba06e287dc26d03c2084a520d0fb065e0cac52050fb946e0ce453c50f98de614142cc85d4a1c3141437982e106b619f41c6868921c21f2a877c48321dd05561cb85dd037105460aa8151001143de01f8072a1eb07240c650f3868e07240a9818ca1e3129c2b249b980fe01f44dc50ef87760f920b5c51d09a505a60b5800702d12bfe23e85af21d62bfc2f983f9198714741e14cc19982330c1d650ed8776162c22050eb8b0616141e150e9938201ec4e950e78f920e325d3c0ef13b52bfe23e845c95a32bfc03f807d15a12bfe57f807b174d435e86b838ca1cb00fc03750e38e3e20ca870c71910e12cbe5a28363165d437e443879ca1bb07242c9806d031d436e4438814905f1c7441785d4a1b30ce4401c57d0c4a087420e87a11062200a16dc2db0cfe0e3486190d78f8e224644988908e9f21fc3a750d58292434e405876190ca1d8265ac48d01a932ce65a8cb30759356e136834503c208b26accd591ab60eb23d9c1cb219617ac1d6476983060a843b488730f6504c60e58130a1a335ec6bc83aca19f357c6b183aca19b184c76d4d059a0634141d650cb839604d20dac1c706da06d284bd0970f09432684a880aa18f1e1c862c8650e691b9637785a30dc91ee644987b89d87034c76150c38dde1b92860c8870ecd42fe1c6885510ae1f3285ec88710a142ee2ea881f1126209a402c8931009210643d8840a17341e40f650b7906e17da85ac7890ea321243a850b38dfa1be437b8c530c7e3132858c24319c9056e2f285dd07560e5c0ad8567019a06da857c6fd0df21bdc5e88bcd0c3e2eba856c5e50bba034c06785668fd320943f450ab8e0e1d8238ac7150f1942a63c683cf214f1c543f550a58e0a1f8c1e7473390fe1cca851c00d006d42860e890328f571eac386909f8e16000284ec4e721370f3c24c90998fc6425e43f8808a12b21943fc483b8df21bdc41d86aaa1270ee4848c7d50e021bfe37f8000a0d30744834507589a62fea3c0c7150f0120ee384883b1b25407e21483c290771be483a85e50bba1c242b285290dfa1bec2f583ab07520e7c41d866f0ce241542568293031a134480f822d0c6607446a78497197e366c40382170e021de40ef501f8dfa1be41d4839f008210a4318822f00e920ee6d08da70a520744848901f0bee20ec386880d092e12dc68250918dfa1be43188409084e360c259908f892e42361dc904d100d4106000904103bd422e0b9814701ca42263af874390f61d0a843c173028d4216323863f17dd41c60e89070a107003400450818cbe19741409073092d41fe412880ea0fb17dc24b883b20f7212440650798bee1e1443f8836a0ef109c31850758df21bdc1cf8397063a1ab2839c80f104a1eb2838c24303e11c262ad8708a0bb074415f85f720ba0a0a837c6fd0df617bc2f583e50c1941b60b980e484ff09fc3d487050f0a07ba835c4cb0cdd41a615f8282a0cf20ec2fb50658f4e418e43d87788e5721ec3955061a04a1fe282fc29b0bee0a0482ec83b20b721243d5470790ca1c1a384c7091b41412e05d800b007a0282384c5290dfa1be482586310e12185c6c54709881214a438450598cfe2f3a384d0590e1240de41c9036a0b31fe41fa8d8aa0af11241fb50558df61be41548670a05740ac1fb504ba03e07446c585f7089220f43fd83f696e71bf437c904b16e51fee41287faa0a70fd43fc870920a31c1c000502ba0561fe2827d02d0fed413643d87d4a0971bf437c86230c4a2f2a818c1f116eb40c43c24b7396ea187c5b950498bee20f4387c7110e1e0002821c5f7107a1c443879042a08f032c822c00f0011410e0e88000a0831de443d86fea07f05cc02d503d807a40ee0058008a07300f4004503783a217da81ac3cf20671f8c818c7050e071c0c000502f906e40b643f87e2a0571c24814c8390bed409e37d86f9171e2edc32f8bb8a04b219441c502390fe1e12810c1d11ac5407e3078d9aa03b07440f8427d83a609f280dc1d304fd) (ReplayFast.packedGroup 6 0xf5c3f9871b10ea1ae4633825d04ce2f3c048899a8d7317ac2ee86fd0dee1bb434586b909fa317235cc6f90dee0974130826504ce1ae432f899d0d7f02445e846b98dee0e941cf86b9012225b44af912112ad1ae637b83a5073e2e445bb9121167108f61d785dd07560e5c35c823d03751ae637e86f70dda2ca41eb86550fe221cc429423d80f212341d782df03861bf437d86f90dee1bb42ee83ab072e06dc09c83d70fda1fc43f987210e321c6c40f873b10a621d405b8655133231a46338c5d047a024c345849b0d721afc6278c630b36150211ec07905be070c37e86f70dda1cec3e580b7071a26641ad80911799076637e86fb0df21bdc37685eb0bca301c6018c050e022fa423a850f0e1a29a411e8b7b04c2188432a88530e321fc40ec8aed07ad07660ec804b0dee2ffc4f0870117d217bc1d583a90026005c063897283b31bdc37e8c030e022fa423a86fb180a1be4603823d16f6188437682610caa214438b879d14d207646ea865f17ae0ce41d2839f043a075415b423d8dee29a437d8c050e021be460383a5073e08f432f8bd7056e2fae37e86fb03c21832576c3af09b11e6638f8798847b1bdc37d8c0517fe27841768a690dfa300c3808be90a1e11d40ec86f9180e1bb42f785e51baa1a2c30f887517d61c6c3f9823d07ae2bb41d78444847b1bdc5ff89e10e022fa40098017047a25ca5ffca691b4e2ffc534870d0e02076437b86fb180a1be460385eb0bca0ea41d2839f0cbe2f5c26c82b1168a0efc032823297ff29a437b86fd18061bec60281d90df2301c2f583ab074a0e7c5bd86211baa197c5eb82b7026e2fee10681e494d31bdc37e8c030df630143808be90a1e11d437c8c070dda17ac2f283ab074a0e7c32d867117f62dec13086210672195442888530e2e1c6444288710d921a2c2c0857305da29a45ff89e1031a43cc09b813302ae420a5fdc6fb0df21bf438086710c1a07641d4839f17e707841174aed80961bdc37e8c030df630143808be90a1e11d437682ed0d1621c438c8aed03861cec534806712e6099c05c4aed80961bdc37e8c030df630143808be90a1e1be460386ed0ef22bb430f897300d62faa5a2c5eb07560e94099911501960022388c0cb21051c3637b86fb180a1be46038bfb0cba355c6d34701a0de0ebc37b86fd18061c445f584710df2301c30f857d0df6301437683a5073e1c04025841d0ffe200438b871b10a2222c32a838304c209943648b7b168a196c32f870c8e031bdc3888beb0e02004c2f783ab0752031c5f98972a0df1c040098d658bd617bc1f247118e02004c3018711077641ba388c6f70dfa300c3018b450e02004c37c8c070bd60eac1d28d650c421c445bd4d658df21bdc60386fb180a2fec32e81d91aae37526acc0c90011355e37d86f90cdd2ff61dd84d895db1be437b8c070676160437e8c0308f2099c0e286fb180a1bb41d5868b10de21c438b87190ece1cec4158181016a175409c819d00f205545764bf38dee1bf460186f9180e187c0ec8cc9009e444c5344783808e0022380c1d90dee1bec60286fd18061be460385ef0bd617941d583a517e6188430f8b7b17d61c0483a8d59087e1114020804b00d601b44b98a69038a099c2c0833b0f061ce438b87670302060c6ab84d10a0a144c5fe89e1093a359484181328e031bdc37d8c050bd60eac1d282ed224a1c0283ac6f70df630145fd86f9180e197483a866f193941d637b86fb180a2fec28586f9180e1974376868b10e21c6439d86fd18062fcc30f8beb0c422dec0ec85ef0bca41d43c183e108891e0e025806b12e607143c14bf383b21bdc37d8c050dfa300c37c8c070dda32541f0907517e6214c38c8871224a446c5fd865d0a161a2a88dc6f70df630140ec8c95224a0f846df83d1095a446c2829129879a0edc893d04d0fc1449617582ed168a00c44f0511b83b232541f086f70dfa300c83a8bf310a61c6443886fb180a1bb42f585e522231a2c32d84d897e7076437b86fd18061bb42f785e50bba1954238846b08f22fac5f98973088a02ec231507584ca099c5a2802f12e535962f583ab074a04da6acc1d90dee1bf460186f9180e0eec5f5861f07c232526abc13903b21bdc37d8c050dfa300c37c8c070dda17bc2f585e507560e7c26c818d0cb629a4345877902e621c4310861f0e322dec5f5873b088a01ac4b98d5384ce1e0e23c80b883b31bdc37d8c050dfa1be42f585e50c6207643c1850b0a1e2fec5f483bb09a1351e13384790ca91f7619a86c88f07076437e86f90c6218cc37b85e507560e7c3c187dd14d201b40c847dd8c361bdc37d8c050dfa300c37c8c070dda17ac1d583a50b020cec3648779110a0e1417582ed0e2e2d144f08851026e1954018847517d11e0e37b86fb180a1be460385eb0bca196c32e90748ef30cec2c0868b0d9221bc351c8871109076637e86f90c6218cc30d86f70df630146018c070dda17941d5839f03b22d1417582650ef21a8c345886f10e21c5c38c888510a619542e584790d9225cc19d806b22211a8e35181d50dfa1be431886330dee1bec60285050a16144c5fe8bfb13c2127488a800900ca446a351c7790dee1bf460181d9168a099437d8c0505d6186c37685eb07560e94351868b0b9a144c32a89e110a604dc38c80130f26080a3bcc1d90dfa1be431886f70df6)) (q (ReplayFast.packedGroup 6 0x36d40a68d510dee0f1c5ed82971a1d0f1e1d2839f055d068e884814d1aa21bdc47386fb0df2068c4cd8dd50ce219bc14984ad078e07cc30e8dbf0e0b0f841df461d877221f40ee43c7a212068c0a68307133637546b586fb0df219bc1e386fd0bd6179430683e109a2034c38480091bba01043f941a3878e0c1c0a691090bca0eac1cf861d01960024386803f031a068a30ed109192a1bdc1d483a5073e0e5c68f87b313de048c68743c78c3a442464a814d1aa21bdc1d483a5078d18760028003029a442437b86fb0df217ac2ee83ab072e0034005899b1a3e33bc0dd8dd5161e0654338866f1a722d144f780e901d6076461d828509ee126c0b743c7842635ac0fc8b5086730af40ec43358e3e1d02183c3a9029a1bdc88486f918861bf461f839f046e2e043108d9a853f1ee44364245878e053e81785f6829b1bdc37c8c430dfa30fc88488e71b3618742fb88370e0a1f8c37b8397075209345d786fd0df6053430683d1187e0f2c3208da0829b091402581d50dee1bec62086f918861bf461f86ed029a308c2878475029e2e040f08bdb0cbe0cd4173868b10de1c5c3d8829f01262b820a7c2610c420ce410e8655217a1e720a6c2450096075437b86f918861bf461f814f002600bc4c381c504ce11e405c87390e2e1e740a68bdb03c22e0431083390439053637b814f006227bc01789870df6310437c8c430cbe05320a7c24522121bdc37d8c410df2310c37e8c3f0bde17ac2f283ab07520e941cf814f0cb6197c32e8bdb187207845c08621192a068c09b818d09a60ac468789ef007e034c09180730012347c00780c4834717bc1d583a900ee01d401e80c4829f091402581d50df61bdc62086f9188617bc2f583ab07520e940a78987018a00f40d18a8d00ea160419d81e117b60b9c18380d712d90c1e0e08768834717bc1d483ab018a01e4122804b03aa442437b86f918861bf461f86ed0bd617941d2839f00ce2e041308621067231cc64a821d0f361e7c390871b0ede222c09b8d0f031a1b244f781230272170468f81a303562c3a0a7c2450bca0eac1cf80a9029e078403b8073034300fc0c6414f8dee17ac1d583a517b625b40a6c6fb0dee310417386f918860cd437e8c3f04ce07140ea86ed0bca0eac1cf85130342035c546818d10ea1c5c3d88885053e05341c687cb0e3221c4345414d84f21bdc37c8c430dda2784587814d029e303461e83070ae61b124f0c6f7074a0e5c1ab836106ba30345d781d902a2441c16748758df61bdc62082e70f231bb4150c86f0d15068637d86f71882144c17386f918860cd437e8c3f08f2099c0e282450096075437685dd07560e5c15087b10e2e1ce43ab87c9016a04a41c6807901ce06840dd8b0e8e0317bc1d583a9005e031a122c6f70bca0eac1cf82450e02064454642458f221bdc88486fb18821be462186fd0bde17ac2f283ab07520e945a8860d048a197461c84d309b20f840638137130e27bc00a8c87192a1c2435b8ca4848b1bf437d86f718822d44175860d03aa09123c8c6f703aa1bec62086fd0bca0eac1cf865b03222a343808b510c1a0bac122c6f70df2310c1cf85e507560644546833b0b0207042f583a510ea261c122801313c1091637e86f7187e11e413286f918861bb41d4839704061e443c987170e32221439d87cb10a61b2405b838d0ca601e41228253215d21d637e86f7187e099437d8c410dda17bc1d583a9018e004c016820313de1e54289871b10ea1a2a380c6f714d22f6c88486f918861bf461f85ef07560ea40f0820d1702031c380898694d3442437d86f718821be462182930cbe29a43388dd495db2b0c6b54a698dee1be462191090dfa30fc1d4839f14d12b8613c83a5072e35bc6f08ac385a20afc0ec4a698c4208cc5c04835906a17da52cc5f720c20fca4f0c01512d9266e37d86f718821be462183a5073e196c32f82b717b525ce3b388870ead1fce01f87f290ab1c6c42a496d826e27ba4abc3a5073e251632d82b68fe71a4437b86f9188617942ee839f072e0c8c2b48c0d0d3230f23f6c3a5073e0ada386c3a9073e08ba380c171042a188402680771991022e07381d901d2024416f86fd0df61be437b86ed0bca0eac1cf808b0cb61c045968b2916561de43458a2310e2064438c88530caa09841338acb00ce2512380c08b0cb6039c0ec80e9012203b416f85eb0bba0eac1cb81bb036e355c38680cf0522058438084fd09551c3607381d900861c0406880090016323464382bf19411c0637d86f70dda17ac2f285dd09a213e41d78c5f0d731a2c1eb887510ae1fca049c6fb0df219c2045c0e703b203a404880ed0bba0eac1cb808b0d72024c0dd46b987a21bf437d86f90dee0e941cf8b2d16562c6c32e80db193a2b84306820d056d024e0ec80e701d203b4048808b0dee17741d583a5073e0e5c0db8093019e052c158823d1532035c5ee423d81b6036452c4093872e177407383ab036e010c0ec80090016321c1628ca081231bf437b85dd07560e5c23a847708d22ca44cc8c4f012606ea045c5eb0bca136426982df0dfa1bdc2f785dd07560ea41cb823d011606ec58e8b29093a0984132826715962b0c4a280c5018601740138008811717ac2f284d30dfa1bdc0488b1d1652127412e826715b62514046808b001102462f585e509b20ebc37e86fb0dee) (ReplayFast.packedGroup 6 0x2ca407d815502be0022057c6f70dfa1f2437c8c690676070437d8c670dda040c0838b2903b20b841ae838d0dee1bf40568bdf0df617ac1d583a5026e02bc1bf8999005618321bfc0290dfa1bdc131825f16da356c5c540af8dfa1bdc01680311332098c5b640ad8f921dc43ab86f90dee1bf4634833b038200a437d8c670dda17bc1d583a905ce2dec50087910b8614142878c5d18622b840818107165207641ae838d035201e40618999015e1bf437b85eb074a0dfc13180ad16da06a40188b290206432a057c6f70dfa1bec63387910a1e30c42828c5d0b861d5c5bd8a0105ce1f243b886f918d20cec0e080290dda32bc0818107165207641ae838d0352098c0578b6d006231ea3c8c6f70dfa1bec63382e70df231a432f879097031bb434540ff8dee1bec37e8c6701fe03f462e867d03b12dee17381c10a26035c0944b518386160406b899a8f2b215c3ca48638386218a58dc6fb0df241aa576c0c90ed300fc004475990e61d6211ec5dd07560e5c06580cf036d06863e5838c829732740918d1082170eac01e8768812717941d5839f02960632014c0290dfa1bdc37d8c6701262bb400480cb0192068459481090216076462e867d1a8235c46dd883b221e379c1848c1e83431bdc37e809300522bb400481a1140208f432d86fb18ce0bb428986ed16360a8638b82a096371be437b86fd18d20e7c049802915da002406485e507560634555833b0b020684500823d0cb603340e1804b0dda17743b3888503021b1409e86910ace318a576c6fd0df21bdc1d583a9072e00f401f8b1b049605545e68b2900f6266402f805d0673053431c81a31b3508f637c86f70dfa31a437d8c670bd617941d583a5073e032c06680c90562134c0c68bdf18ae08f432f8d10812700a437b86fd034228042ee83ab074a0e7c1cb8d1d15da2c6c004809306722dec5a882b096f71bf437d86f90dee17ac2ee83a5072e4154167866f03b203b462e849d09ed0ce637e86fb0df21bdc5ef86710df21bdc37e8c690df6319c32f85e507560e7c19c40938dee1bf40d08a011a3a2bb458d802900121be463486fb18ce17941d5839f16f62f7c32f80930673344419c80d7019e063455540938342347437b86fd14022bb458d80290012024c5bdc6fd0dee17741d583a5073e0e5c1578b51850e033c0ec81b701d22ca258dc6f90dee1bf463485e50bba0e7c1cb803d007e010466e883b064615a467c8c1f0d32318a576cd1d00521bdc37e81a1140217741d583a5072e01e40dd8b2901d206540ec82cf15da002401f8d2e95db1bf437b85e507560e7c14380cf17be063467e80d7155502ce06982b0805302cc013800f1a3a1bdc37e80b303422804013800f1635009e37d86fd0bde0eac1d480c50052009c30640b38dee1bf44cc80b30bba002c1cb83ab001a06ec59481a114020ea41258bcd00f62c6c66a40b38dee1bf44cc81a1140202cc618801715da31fc37e86f70bde17742318c9908a2313a576c00f1636320a059c6030dee1bf44cc81a11402070c0258b6d002a098c5a88b7b0e321cec05c80b300f22bb25bdc0150dee1bec37e8c6705da144c0e187590256039c58d4b518dee1bf44cc8b6d04c6068450080150df6319c17685130386012c005800d16a202e439d87190eb22c6c0954b518dee1bf42f785dd08da118c6274b2b838604b405c8b1d8eb221cc39d4b1b8dfa1bdc2f585dd074a0e5c27e82d718ba03b40ec4b0f8a7a318a40dc71d10352bb637b86fd0bde0ea41d580c5133217ac2ee846d08ee11cc6278c31029a117421483e48343445457081a101ce1bf437b88fd0df231a437d8c670dda03ec57680ff01fa032c06680c916522aac62e81d90a0a19f4170835d1a82374c6dd813d0276420460f8687221e21e416487b78e3e1eda0d0cae101ce012c37e86f70bca17741d583a9074a0e7c1cb8009007a00fc02081a102aa2aac5948b0f163607640838c5d0b4a2c7409e8c630ad220ec8674b1d8df21bdc37e8c69067616040e086ed073e0e5c0c087650eda1c8438e876f111a069436283570d220c8c60f4b1b8df21bdc37e8c69067616040e086ed0bca17741ae8b1b03021d943b687210e3a1dbc44681a50d8a167c348856918c52c6e1ae86f70df61bf463382e10df231a419d85810dda17942ee839f072e04f409d8c63183e15a418e8691107609e436282c711061ed644987b4961f1bdc37e83ab02aa2ca437c8c690df6319c2f585e50bba0e941cf865b0cba197c62b8bdf09a60ac4587811f09560a142b48c1f107604ec6944b0f8dee1bf41d58155165217bc2ee849b18c6117409e8c4f19b2112c6994aed8bca0eac1cf8ae1019206320d0c5e507560e7c0d04ae187560e942f58132951b13a462e4a6990ee27be418875a93c3097432a499b8676060a3eec65f0fb90ce66db8d6f074a0e5c69082cf0671261e43a882692db175439ec75910e620aa38dc71b0e79239e427887591261dba436d123102d218e0968973030520de3d487f390fe218a3b4c03f02a909fe0e8827e83471bf437c86f703461da463447b19b6a37641d2839715d91e7606389988f371bec37c86f718d619f463047698c462e32386cbd10c82314a0d1c6fd0dee068a1e3c6fd0df618320d1c61f0c4a2e2a0a6c14d22121bdc37e8c3f0df2310c0d186210e1a2e020d1d1090346))) (q (q (ReplayFast.packedGroup 6 0x15a42b28691091a1b144448719102e12fc06c870085431bdc37d86fd18ce1be4634809901ce0cec2c085eb07560e94380850b03820bb406c815b825a25cc0bf40af815e0ce437e86f706a6318c2ae80470132056c07386fd0dee17ac2ee83ab074a0e5c004800b037613dc5948c5d01d61c020adc56101ce1bf437b85eb07560e94856815b02662ca450080e9059e0762057c6fd0dee02bc2cd8c56815f1bdc37d86fd18ce0ea41cb839f074a026407387b314020bb428986f918d21bb432e82a1015d166e37b86fd07520e5c1cf83a50132039c3d98a010bde0eac01480c713320ce41a98c630aba166c39080150c062db2390c6f70dfa17bc1d483ab0052031c4cc85eb18f6013c87783068b371bdc37e83a9072e0e7c1d280e70f6628042f783ab0052031c4cc85eb0bba30c400b8c9309ee2a321a9c339008e026407386f70dfa17ac2ee83ab072e0d4c2cd859f0b32313c5948c5d0376026c27b80d100110d4e2948339008e05c437c86f70dfa31a41a98c1f02da1a64067872086a714a419c83530f3a033c2ee809901ce0e5c1d58339008e05c40b381bb080e026c004479d873e0e5c18f479185c20d6c1c642cf874a0e5c1674721867204e41f386f90dee1bf4634833b0b021bec63386ed074a0e7c2a1881f0e42220c362865b0cbe0ac45ef43538a521be437b86aa8673026407380290dfa1be437b85dd07560e5c0db8b290672318c09e859f19621f2450080e903b20d4c06b8bdf0f221aac6a147918df21bdc37e8c69073e0e5c3488699183e0a1419043538dee1bec37e8c6705da144c37c8c69067616040e080290dda17bc1d583a902fe1d9c38b8757105204b42ea801301621e7219cc09901ce1bdc37e85eb07560e9438086f70dfa0ce41a98c5701b233f219cc6f70dfa0e5c2ee809901ce0eac0db8b29073e066409d8c1f0f22315c3e48a0101b20ce434883228f9302640738ae08f231bdc37e809901ce0eac2f583a50ee30d4c380c13314010d4e37b86fd072e177404c80e7075606dc59485eb01d6317424d84f886731be437b86fd18d20cec2c081c100521bec63386ed0bde0eac1d4865d0a161b144428889111a1c5c38c871d0eae20a440b876d0baa13044cd8413060e0fe4627846d08d2266461880c70e0200b40098b6d14020bac09640ad873e0ea411686fd0df20ce204cc6f90dee1bf4634833b0b021bec63386ed074a0e7c04c8717110a02b41a9861b0fba1b244a28bde86a700a465f83530dee1bf4014839f075202b411b8b8b042e353a1a9c6f70dfa02b404c8717110a1be4634833b0b021bec63386ed0fba1b244ab8bde815b1be437e80ad06a618c2282c0d300110d4e37e86f70df231a437d8c670676026438b88850b021bb4056861b0d92197462b865b06a617ac2f28bfc815b0d4c05680990e2e205437c86f70dfa31a42c080290df6319c2f785e507520e7c2828445075e0eec62b865d0a16130406c8a01006208cc0f24505829a00a41d4839f06fe0fec664437f80521bf437b83a9073e014c1bf43fb8466068a1a9c353078d0dfe1198b8a86a7083405640ff8dfa1bdc054804d1716078401b9115007502b604c87170df21bdc37e8c690df6319c1bf865b0cbe2f7c07f83530dee1bf404c8717015e02b462b40ff8dfa1bdc0578c570bde0ea41d58029018e26643ff86f918d216042f585e5074a03fc09b84d914020ebc1dd814d009e11cc1fd841c86ff1bf437b80990e2e02bc62b88850ece1be4634833b0b021bb4364861b06fe02b407f43fb834631ec0f0801516d903fe37b86fd07560e942f581371402035c5ef85ef075200a4063899918620f1c07f81e1009a2e2a1bfc6f70dfa17bc1d483ab0052031c4cc86f918d216040e085e51336013c183844507760d4e61886f70dfa17bc1d483ab0052031c4cc85eb074a04dc6408017140102be37b86fd0bde0ea41d58029018e266444288150ece1be4634833b0b02070437d8c670dda179432e850b0d92186c057899b0982013c1d78445060d02be37e86f70bd60eac1d280d9015d03fe37b86fd0bde0ea41d58029018e26642f583a518f6005c057c137140102b637b86fd0bde0ea41d58029018e266404c87170ffe1d9c37c8c69067616040e085e50bba35941d783bb029a013c2398181196e106409c883b07ce333c2b48b0e81331be437b86fd18d20cec0e080290df6319c37685ef0bd617941d583a90eae21bc0568bdf0132280428982ed025604a400980d9018e315c4cc8015002e2db461880af03aa07845c5804d2222097c1d783bb029a11cc40140af8dda0e941cf80fe813317ac1d583a5026600a437b86fb0dfa17bc1d583a901322664063802b005a183204cc6f70df61bf463380af18ba02b45ef837f01320bac3b88b6c81331bdc37e80ad17be02bc62e87c903821be437b86fd18d20cec376886f06fe0e34414809881ff0adc32d868a813344541d286f70df61bf463385050dda0e7c04c8009168a03fc158865b0d0d026637b86fb0dfa319c28286f918d216040e080290dda17bc2ee8353165216941b085d5179a11cc2368307189e02641fd845c86a71bf437b85dd075604040ec835306b6307c5e6809521f91dc61d583a50bd604dc00991150dee1bec37e8c670a0a20a439c86f918d216040e086ed006230c423b85d521f202dc2d28c6300f2) (ReplayFast.packedGroup 6 0x1be437b839f0bca0eac1e38191155a070402f80ad07c2004c37d8c6b0bde17ac1d483a5026600b4018899d16de19bc17584d1019a002420c804d009e2e3462190ed02aa41541164419805211e413386ed0bde17941d4839f01721cfc418879710b2080c6a381d50c3608dc22280ae878f017c05683e100261be437b86fb18d600a437683ab0bd617941d483a5072e012c1e38a03026600b4018899d16de19bc0e2826708f20bac26880b9019a1cfc0048831007a1e5c42c824b0402194c8588bd0878f012c02f80130cb61be437b86fb18d600a437681c305da144c345887110e61cec1e38d5313390f1e37c86f70df631ac28982ed00be004c0e1865b0dda1a2c43b88310eb604ac07383ab0bd617741cb80bb03762cb4085c0eb09fa3182056c05f0cb61be437b86fb18d600a437e86ed0bde17741d483a5073e0e5c619860d08ea143c1068671055e02b40858a03006a0bb405d868b08c6094c4388c5317a221cc320825d10a6194a085c6f90dee00a42f785dd07520e5c5a2802b0082042c01e899d08b6092c5968c5317a201ec3208cf2815b0e7c02f86fd0df6183410686f90dee0eac2f283a903222ab40568a030056267411686f90dee2e340268cbe815b0e7c1d2805f0dfa1bec306820d0df219c41578d570dee30cc009865b18d600a437683ab0bde17ac2f283a902420bb401a84ed01860ebc26880d30012011422080ac80bf17bc2f5805f07ca1be437b86fb18d60eac1d285eb026e280c28982ed0cb61bb4345887710621d6c0e183c701ce04ac02f887110e620ac43788870ffe17bc2f283a9073e0ebc58d84f90776310c20c8191018e2ab44ce8b7b002a013c5f08b6f1ab602ba20cc02908e21be437b86ed075617942ee839f00962bb40c68aad0afe175420c83e70aca319429885351a6913e637c86f70dda196c1d583a50bd604dc50186fb18d60f1c073837f0bca0e7c62c83c301b22ab40c6819100c635621e3c05f0df21bdc1d583a50bd604dc50185ef0bba0e5c1f28b1b09ee098616782d7180d068e37c86f7074a0e5c1e3405f8df21bdc37d8c6b0cb60eac1d285eb026e280c17686ed0a261a2c43b88310eb621c443987cb0dfa17741d4839718661834338821321f641545c6911705a21ec460381a31886017c27e82ce80bf1be437b8c070052098437d8c6b1406144c17681c30dda0eac2f785eb0bba0ea4073812b002e267406380c500be01a40048aad019a0cdc27a87910d7e0472276c4750a1e1ae21fdc2930ce10f1e16982cf180d055637c86f7075617942ee839f072e01141fe8047063a06e40c78c2102aa2ab219cc58113360ce436440af8dfa1be4057814c859f1be437b879b059e31821bfc1c305da144c0948a690d150d4e2c0833b0d9205fc19cc88d060f20c43b642cf81da348a04cc099154e29ec0a08a228133026457e813d18390a861dd8444830334bc6d983091af5056e38f877682ab1bdc04c8d2e829717941cf83ab031e00a437c86f702962ab43108a4282970eac0aa85ef0752030c01486f90dee052c310899d17a2314c026807f1951052e01486f7170a2ddc5658b890c8204f469e408b8dfa1be40a686390346022a07fd0bf0ca9026609f813b1649024637b8a530df21bdc5e88bc9223a2e92045c6f707520e7c6648233011624cc029895e8117013c0288a4280531bf437b85e507560e7c014808b03222aaa045c0290dee1bf42f783ab07520e941cf83970132039c04580c70f6626645008091029a013c63d8123195902be31c81a31991024637b86fb0dfa319c1d48397073e0e9404c80e701161ecc50085ef075600a40638999015e1be4634809101fe197432f8c5717be43b461883c7002e31ec0269121171503fe04886f70dfa0ea41cb839f074a0264073808b0f66052c50040918bde00a405785e50882110c30d86f70df61bf463383a9072e0e7c1d2809901ce022c3d98a0105da144c1d580c713321be4634833b0b02070437685eb0bba196c58d86c9110a1c5c414886f0d0e13e462e84eb09da331464980b10ba9022e05786f90dee1bf463480290df6319c37685ef0bca1f24500851305da024432d808b060e110c30d87788117070437c86f70dfa31a42c0833b00260a8462b82cf0116060401483a9073e014c5c582330dfa1be420486308123070437c86f70dfa31a42c0833b00260a8462b82cf01160604048837f0299024637c86f70dfa31a42c0833b00260a8462b82cf0f92280437d8c670a260bb40ad85eb0bca134c06b8bdf074a0e7c15880d309b20adc0e0808b030200a42f783ab07520eec07f89990186002c00480431a5d022e37b86fd00260a8462b87c914021be4634858106760b3c37d8c670a260bb40ad80d717be02bc04c80e700521bb42f785eb0bca0e941cf87670eda1c5c38e87ef111a0ce432d84d309b20ac41d78353060e0eec2218c310c36022c3638285183e1a64631849b18ba03ac04883d686a700a4204835307f60dfe884837e87f710248848cc886a70e7c01483a90c360fea19cc7670e2e21bc37b86fd0f92280437d8c670a260bb45c0415b8382056a167c09901ce1bf437b85eb0bba0eac1d28397027206dc594813d0ee2318a150c0af0132039c37c86f70dfa31a419d85810df6319c37685eb0bca17741d583a5072e197428582a1027206dc594813d18c6)) (q (ReplayFast.packedGroup 6 0x107613782328833047c08c800d05f204da1e3c0d309550dee19d86c685d716fc1bd86ea859f041c1798092850f145c2da847d0be5094e1d8846f0839068e007809c831b17544c381a8826b0714027857f0305042e00090ab028502ce1768513015f175439e81288127146c0994027815e042c01e80790df21bdc01483ab0bca0e7c0138013001602ec004899d016607141338479016e2ab439b818d02a2024c0a98893027230845968c650ede0d5c2cf81a6804f1be437b80270bd604d42f284d918b20eac2f783a5026e280c0d18aad01b2341c64083e507aa30ca0d1c0270dee1be42f581350bca136462c86fb18d6068c3308be1078e012c2f783e518662fac1298b8d133a01a431141a38dee1be41d583a50bd604dc5018027026a179426c8c5902160e7c64e8d1101b2048c5568d21031a003c57640af8bca17bc09a80af0882042c02281a300161be437b800922262ab4059c135004e1be437b85eb0bca0e941cf84d918b202cc06e80d917c2280c5a282b081671be437b80270bd604d42f284d918b21bec63583a5073e3444683866109662f840598d0a815f1be437b83a9073e310c8848233171a02bc02991131559068e37c86f70dfa0eac2f783a9073e031c4ce81a3050e18c411942878dee1be46218b8d00a202ba0d1c5ef026a1794222861b00521bdc37c85ef07520eac063899d08f2099c0e28135021601e437685eb07ca30cc6a3885910621cfc6c183d5016d04d608580790df21bdc01486fd0df61bb41d585ef0bd617941d483a5073e04d401e8043008a063c55681c1050e031c4ce826708f20b3c30d8d4710b220c439f80b7015a013c62181a3026e280c00b80d9186643bc62c42cf8bde17941d4839f0466110c045428787c218341df820d2232110a0d1c10b026a00f465680271a221be437b85e500860e7c1d5818f155a1bec63585ef0bd60ea41d280c7026e32044ce8a03002a005c027804d16de30cc6218b8d21de356c20c4135834600241d2810b001e0e5c16b8134847b1e340f741358dee1be41d583a50216003c2f5800b026a280c60382cf0bd6177427e41a385d6009c37c86f70df631ac1d585eb074a0e7c2768d1107c204dc50181a318b219845f082b1050e032c11e8c0719f603a459642eb800a1be437b83ab0bd617941d2839f09da0f8409b8a030346316406c8aad05d606420d1c0270bd6179426980d3093a03340d144ed804e1be437b83ab0bd617941d283c109a6034c24e80cd034604cc50143c7804e1be437b83ab0bd617941d2839f056e04dc27684d917c2280c68880db18b1094e37b86f907560e942f581371406009c37d8c6b0052005c1e38c9d09f23202085c6f70df217bc1d483ab0216094a285c429008201c21e3c51308f2099c0e2801701720f5c3a087d30fe90bae01386f90dee0eac2f585e5074a0e7c09b818d140600fc00480d1019e05ac1588c5901b62f820aac0d10ed1042e37b86f902aa042c1f0850b0026009c37c86f70df631ac1d585ef0752030c017802d00962dbc50182eb0386144c1e3859b18b2188c5c68067155a0364298812d06661d6c5f088310fda1e5c0ea82028c471bdc37c8c43004e00a437e82150c4618e46ea8dbf09f2343a2cdc0270bd6179426c43c78df21bdc37d8c6b0a26012c01385eb0bca01ac0348b8d155a0cdc1e3853181b215ec431450b80521be437b826504ce2dbc017899c89f3009c37c86f70bd617941d784bd078d042e37b86f90216280c37d86fd0c1a00ac0aac99d0bde17741d481548217042c07386f90dee1bec6358c330a1e00a423a80130dfa1bb40e182ed02561d6c3ae88310fa621dc3fa868b07ae0ebc306820d09db009c37c86f70df631ac2f585e5074a0e7c15b84d908332f843308c5882171bdc37c8ae1140630cc00986fd0df61834106810b0df21bdc37d8c6b05da009c01486ed0bd617941d2839f056e2f8420c84ed1a220ebc06d83c682171bdc37c8ae1140617741cb83ab03762cb40858d1688331be437b85dd072e0eac0dd8b2d053a33ec085c6f90dee17ac2ee810a878f136462c4253818a26742ee8155872e118c12986f90dee314c0148bd10c821be437b8c5317a201fc679405f90b200c6418873e804f1be437b86fb18d600a4376865b0062445450182ed0a261a2c438887310a6017c013899d04ce0552130c5ef0bba118a02fc05f00961be437b86fb18d6196c018911514060bb437685130d1621c443988530e76070c0148079015a2674046808f17a2314c12e846b0c82194a056c26708f202d202fc6f90dee1bec635865b0062445450182ed0dda144c345887110e61cec0e18029075617ac2f283a5073e0644556805f133a099c23c80ad04c201e405a80b7009a013c00b8015171a310c6198b6f21f643bc33b426180521bdc37c803100be267413386ed0df631ac32d911514060bb4289868b10e221cc429815588f2194c2f785dd07520e5c23182530e1902b601482670dda1be437b86fb18d6196c018911514060bb4289868b10e221cc23c873b03860eac2f785dd07520e5c009800d001602dc0dd846304a62cb4629808117a1017e1d585ef0752031c00580c28063196c37c86f70df631ac37683ab0bd617942ee83a5073e0e5c02f8013078e064455681c10062280c17685130d1621dc418875b0256039c27e82608063) (q (ReplayFast.packedGroup 6 0x17523b4c82b0ba91d9e41485d48ebb209c2ea438d8f9e0e32389c7cd07190d9e3e1836680031c4c00041a5837e06920d3c1bf034d02de0e280b68503074c14041ef83a207ba0f6c1d103d906a60df81a888bf185422f46f988ea1afa33bc6f70ced13b637c84ec8d73073435c44f9839a13e2049c1cb012502b60e280ac8e7b1bd46a34721839e440237ec1c721f91bee17b90fa818f073406340c1839a0302062c1cd0189030e0e680c2831707240c54189839206220ddc1c7037506de0e381b68cb31bf432c4137839604da099c1cb02651b6637c86d88dd71bdc375468f8df61a3a0dcc1c703711ba637b86e88daf1be436b46d58df21b52369c6f90da516fe0e685be859f072c167471d8b1243ca386c34b21b91c2643987928ddb1ad43584625871a175487187d08bdf1f1c1c645eb871a1f4c3e845dd807a02ec0394491819206ac88544658c3218447eb445f8c1e3fc21d4c0430c490e962fb9025108d095623285db08bd093e127839304a90e7e12184510e0d0e5e30a870c86ff0924427826191261e8a0f8d02d0ef506060e8823c820f40b43d4408b89de0f3a013c107004e07c437c86f7073e0e5c35686ab0abe0c72013c0270e7a17742f7807908c60ea41cb824b03e2022c37c86f7074a0e7c18f81810eda12445dd8bb9173e1a5c6f382d10ed106061cf8397063e009c39e85dd0bde01e423183a90496060438e8b9e820f07c4013807901161be437b85ef0bba118c130876d020e157c3554107804e01e41d4839704961cf42488dad0bba17bc013807908c61bec5db81f10df21bb41d283970ed21d9c39082d70e122ecc0738285020e19c42f59027171e274c24d837f01b62ec2130c0270e7a17742f7807908c607c406983a9072e092c37c86f7073e09843ae832305220ae438e8bbb17722e7c38486971bcd1c7638e80268e131be437b8bbb17722e7c390869703b235d2130c1f104c21c246b1476d8aba101a3b4cb950ecf1bec37b8bbb0cf62eda3aec1f10df21bdc2ad86aa8eb70f3c34087e70e83212443341df839e077a39ac84911011c8637d86f7177619e45db465380fe02044a045eb8bba17bc013807908c6022c37c86f7080e12445dd8bb9176a409c34a8de28923114439041f19b5a17ac2ee84f5004e01e41d483970496408439e87350ca60ae42ee85ef004e01e4231808b0dfa1bec37c86f717662f045e38bc5178618f46b68dcf03e2112c3c58dc9104a101c4078529092212b432e866f1bbd1cf66b182431b411cd62738d928e43112c6e4428383a60a0a38fc87f0fc60f2a30ec1cf0c391c5e30790668c3f05343f241d9a15240720a6c865108d00a6007861e804f009c67286f70df20ea41cb83a5073e433c41d86ab0ac21c7a013c73519ca36846d98dad0dba1bdc1d483a5073e0e5c12690cf0e421d040ec82b905ae032c013814d1b26139c014414d873e0e5c255873d07f20c8c0a641d983b20b1468e80cb0e2d1d0604585eb0bba136c27a84fd01a6003c38b82b902221a0c0538869088e1cfa38bc39f072e0a4438b8322805300a45e386830c8221a439fc7e9079d1cf62ae84aa8e2f033c00787168c3f03240d5811e829b022c1d28397080e42b4148904505ad009e01480270dfa1be4318814d0c3e366a39bd07903dd1cd61308ce50e3f022c38f47219b5a0ea41cb83a5073e433c56190d08e3f36b41d48397049a0e941cf90cf1b42362c2f785eb0bba116c22486251a3a13f416b82c509de2fb238bc08b00111c3636e864c8ca71bec37b86530e1a19ec33c8b968e1b1bdc37d865303b219f45e34625801e06ac05345e590fe21121d5c83f0bed09862f285dd073e0e5c19185691b66362c697853d1b42362c37c86f70bde177422d844904c2312c34b8c4884c31be437b8c0f18261a54608418f96fa1a5c5c3414b92c6260c040893c8123074485c408b8dfa1be42f785dd0e1a1c5c0458d9b0c62109c2048d8b1b42185c0488ce50092118422683f30ff2219441c814b1b66189437b88eb0bed052e37c86f70d5a058c35540919ac617941cf83ab0e2e010c0c78d2f0dfa1be40458d9b0c621c342138d8b1b4217741d48397107609346d983230ad214f431280430dee00a404880990c82025c625408b87521c5c1cf861b04661be437b83ab0bca0e5c6d0871f008a011c128818f04c2022c1fe86ab029636cc312c6dd1b59022e67283a9075617bc061839f0c3608cc37e808b08a21c845b9863f0c4a42ca130c04504c11c7e6d083a9073e186c1198cbf0bde17942ee8d8b0886104438f845b0e43053437e86f9186a18f45bf8621186d1c5e1d483a5073e0e5c01e82510e2d18963128b828e2f433c38b8dac8e3f11246d0471d88a2368238ccad112ed1c366c186f70bde17741d483a5073e0e5c1268da1219e36b438b8cbf0e32362c022804719ca118c858883b08a21c3238cc6fd0bde17942ee83e70892103c22d8441186a053431f8bac8e2f368437b85ef0bba010401e803f1b16118467290b110761134386cbbb0dba36ca383c1950112000438387348e03070406c82e902591afe37a82650ca91ae613780c28cef16c437546618b6e13d2329cb9b20b22f0a311c2cd05220db408a45bf891609dc0624483890616142f9459b8dea194a27cc489018513b6336858d0da9127637c82fb0cd21a3a0c8c1c90321) (ReplayFast.packedGroup 6 0xc9266ec4bd076d33661d381d1072a0e8c1ce90ce99ab349c0b98cfe999f10241dc4cc989d2426a662c31f02c932fe1a4862909da0f0a65bc0f9079e32c63aa87ea95db00345764caf8a2a32b62da83269953156c2024ca586da16cc0b081b699430aa41454c9d83a20af45ff4c99807a02ec2ee8071192b0d2c87a4c93808a1012646d0df0435321e2db83750dd1320e213840299030d3431786d698ff14941808136823b149409941198232001408e4c7b8ab6101400384a8971b10ec1df4aff8b0a162c254499d80ea01c413780c4804f009c5c64187804e061a2f9c02713390c4e01383128907009c2414287804e0a1a1d6c02715fd0c9e01385f2864b009c1d642b5864a0e3c19342b3856a0e641594c73801e04bc6294c6b808e0c72633c67f0c9931962948447080d318e204844708052e966208b2294f304f453c4ba397462e9434a8ba090c3199424b907f10c12086410849690fb0edc43e81dc98c3111c1e54c5f88521c1262ec1f303cd316650c80e91355268e50680eb1345315e5458b0d0276302a564c0d10abe059a562ca07159204fc5624c53817600d2092c1250c491cde0e88736989f41fc24b4c4b83a213bc162823c98932aec5aa807d129d310e15e901a9883306c09d8aa4987f1ccc0434c3d8a72125a1d2c3a5072d30ee833905b203530e60059104986f011c2ae840495fb1a5457e4c35808210a42014c3388962ff2122c67904892106420862698630afc0ec4c23853a0772610c2b905260a325bbc1f316ed307e42983ce983b21f40ef4c1388120ed2608c24303d9303635187668c7718ec2fb4c0583b61dee3bd902303dd2ffe5ba81ee97fb0fcc38f87f697db1ca43f54beb819e0c7a5f4c041085e100a5f0d127079526661e589990fc11da60e2876f0ed21c6c3ac80b7070a04b2060c00301860304139803897bf160c2b44bdd808a00225edc0cd094d2f5e2af80d1095109ae053809f04d6031a5e8c0cb051d2f3e22483f29793139c1e747318e621ff25e3c51b026d2f0e2758494937310344dc4bc18e5a41425ddc07f016d2ede15f81ee975b29ec1ba8bad0db12ed616281ee9767136c5d7c4ad094d2eb62eb86ea973f136c25684a29737157c06884aa972f0e6c1d082b0972b09b41194b91867a0c725c7c2c105052e361a2826907592e2e35986ad0b0e290a5c4c66d0d612e1e15f901a970b12cc7674b83854e0c625c0c52102652dee138865896ef0a4c0f34b73857e25ce0f781f312e52d163a0878892e725cc0f34b2d857207ba594c4e707992c6e86b86e2961f0aa41464ae184160aae15581e6959712f43fa4ac389b60f3a553c3d107812a36069829094f71ac435683750ced294e35986ab06861b62521c3490db10bd617a868e9447034c1474a01876a21f40ed47e588961f9216cc4a309b620aa16ac2d907220b523f2c7e5079514b6296862493c308e480e49b987ea14a425484ad077126762a385510be5210642088349337132c1e14999a09a0ed24c3d091076925ce149901a92c70f441de418782ce07240c385f292bf1a3c3064957896e1252412c5391049219e1608866928b0f841e04933876a0164449c7310fbd221e0fc81da829f053c442c449079d2206162901c90ff1dd41c6487b888e064c05347bf8eea1efa439c40910bd21c628c868e90df14a424c48678532406a432c3d110c712b41e0483d87a220f41e0485f895a0f0a3f7c7ef0bed217622583f3209e0f3a42bc3cd10a7426424a48498246211e07b8751213d211638788438f5a406a41fc1ab034520f6256849486330c44147431386260c6241dd01b01b6125241cc29b2035165624280c486330c641d6434f8b2a0d3c0c843b3a09a0eca21cc439078520ce1b981ba906302ac02c482d889640d2415c3c107a20f32414c3d50799209e0f981da904b0fdc86487ca904341fc3bf4801852e200240fc4b705361254839901a902f07cc01c4815896a1f4a407c0ab20a21cb402c48038532200680d906503bd1ffe19f82328ff30aa43f847f5881a0ee23f8c31b019e0a3a3f7d07f09291fb602180c920891f961f987e387a210241df47dd8e0640b41e647d3a11a12523e8c41107e51f3e20683b48f9b032c14847b18f6217523e5c53909311f2622583ce8f8f19443e2c8550edd0b6e1af82da8ef3074c82f40b3838602ca19cc1c106711bde37887788a63143429842eb8dee0baa1a9c1c106a51f0e4dc90e88edb011c3b647018a1a1c02311c0cb0c45094e2bb825286f71bc41bd47c18de61f723d9c6f513c11a2e379868a8d131bcc344417f838205fa0c1c1c103051b8637786e08dc71bbc37146878de61a1a361c6f10d85076e0e781da83bb073c0ee40b9838a02e205ac1c50169195637a8654825b070c0964129838604a2095c1c302551b1637886c48d931bc436446c18de21b02363c6f10d8d194637a86508f631f4c3e0477590621dd2000c7c500011ebe3e287ae8eab1f143aa474b8f8a1d2a398c7c50e611ca63e287288ea720943a9472f904a1cba393c8250e4d1e9642b88008f47215c3d2479f90ae1e7a3cec873102d1e6e43987f08f2f221c4104793910e1ffa3c8c893103d0d9e42483668f1b212442f476390921d8a3a4c8490e911dde43288428e5b2194396472590fe1c923b8c87b10b917de41e85f68bab20cc2ea476f905a))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c0e3888f0d1e196c333866c9a9f071c0e490a4860f071c35d813b03920c1c55e8d4f21212a961748263002a0e34552803120dd353e34982e9039a071c09d894304c6005419681bd0be20e9c3778359154a0e340b98031017211e46a74307838e1aec09d8693031e419418382df05da0b945748b2115be181c36f8b1e9bcb19a436c46df838e072409d8aa3013207344a18479065a17b40de849d05ea270c59186af0cb63794362888b111a215441786df1a690c1e0e381c9060e42961ac909195460262183c6bb027607340e389430be20e9c18382671a9f196458f43078d7604ec83281cd038e250c1968693037a06841c687590062420458183070c162c82336c6c516450c1e35d813b038e353c56f8693039a250c0de9065065a06843ac838d006242045818609163e0c1c2f5881d111e33641ce85e721221b6432d866d162e15ec09a4d4f837a1aec09d9065065a06843ac869301ae353c096413581b204d44c384c0a1231aec196813b031e071c0e4839d074e270c591837b0d8a197c3108adf17e62b12840c01708ee41d6096906f82e602e2832c1c70dea1bcc58f86071641353e35d81c702761a4c0e68943002e180c5814aa5802a098c6a7812c8d77072435d9065154941ae35986d6a0cb179c1ce86d71a4b1acc551c5df072a1baa35dc1c70392286c1ab8693065e349455182ed0a261bb40e481c7031e177c1ca8ddb0dd202640e381c9143616ac37881cd125a06f482f8aa104ce11e42f5862510f21aec345505f8be20e9c32c4d258d6a1a4c82f86af1a4941863358a949a4b063c0e481cd125a071c50d8cf71946005c00a8a830c1628c267bc1cd039633dc692860b006534960e681cb006933de005800d19ee0654692505f8d6a41662ef839520ab1ac4374418f8bbe0e5434886e9031d40be0e681c71272099c57b4a77838e072457c813d14ed29e60e381c914f1409e0e381c90396269409e89bca04b02b40b9812897472a8c09d8b20938704ec2c08b228d27071c0e481cb138604ec4d6418f8bce0e7434886d7039a071c0e485f101323b3c6f3897517461a4c12f8267031e2dec60b4693839229cc2f3839d0d221b5c60d85810676071c57a85ab06ca072c4f181cd12ea1bbc0de9025071a17ac44d90c3204e305c3498c190c0a302423b85110c491a4e0e48a730bce0e7434886d71836160434981c715ea16ac0e589e3039a25d43778cd9037a144c417847708da0912813c1bd0bd6216c0e68d3512e940960e38af50b56072c4f181cd12ea1bbc0de82e905da2d1c60c8607182e11e4305859b18122164288882e9747179c1ce86910dae071c0e480991d9e379c2f883a70cb2305c31f8ba320430e9c1ca824c9d9f071c0e4869d0d2e2e926f3c1c703921a5453cca7915f5378e148828f06ea0bbc16b4de189ce255a6efcdb30fd60f2a06ec0dd0771377663284969bb3162487a4c958b1232526eac70b092d0c3e067830f051d374e0059102942307040e281bf123a00b45084dcf8ec205126e4c2f91b7f148409b4dbb822216e40db406d80da348a063c26f018d36de26684cf064d36d621384049b6707440004d8b8c2e362a6d6c345055d369e69e853b21a93686202847b080d366e36586b0997f08a4625843b0c6a32fc31b4d93a13e1d2482d80e5027e0a026c5c44d2055360e214840099e70da40f48cf303cd32be23d8aff095632bc2544d7b89860f026bac4b5092d35c630788348f7f320c2d78404834f0d5c18687bf034d35be06790a69ad717c42f3843f1ad535b6852880883b7085c0ed4d6b839a07240384d658552079a6b1c1cd038e0e9c1ca8d5b849a028a6acc0a319c1207e27482bd103d355e1e880349aa707340e4806e9aa310ec6bf48418d6e21023b2c3d5191505fe0bf81a510ea1d926a7c7590341351e19d86c48f571eac1414d43a09a418c1db80db03b935060e681cb03e6005401d8c78989708a40f440a587aa312a051c0a30006029269ec53b0931124602181ab0922032435cc1650b12064211ac0330072122435c423184620e6c11a4933881e24ca69cc2ef03cd2f3e30b8bce9a6b099c23c859a963b0bb4289812b09ff2c7405b44fb89fe176427d4d3380f60d840d4468785da1a1a4ccc00d023d23f60698999052206d60da836d037213cc47e499981a60dcc67781b911fb16cc25548eb8a76125a474c429077d089611382210649087e10f8225064913b61a484ec91af1c8c01048d389d21252468c4bd076e038c464c74b0fbd231624088b98b5e118a455c42f045201ca453c481018d22961ea8998914722ac45c88d0914302ac44e88a50036228244fc8a31192231444f48a391a6228c04088a691a701ec46288d28f631ec447588d70c8e23a2475c63f0c7a234a46cc5b10d521ba23d8c8eb11fa190446c430b86b21ec41854d2f878610141df851d0b5e160c23e832699f716b467d48c580fe01f44624d298d6e1992693cc0d0d89348e2c981909a43102402b4d1f8b1e064268ec1e905ee079268bc20903cd344628a84fc8e531ca40104d0f83ca0d140f34d0b83a607447cd479f8f3e1ef2394c7290fbd23fe1ea83b491c3238447b867f11fd341e0918022904b139c4124cff8ab612aa67eccb101ed33ee28b848299f311341fb48b9802a22e2679c2f119c933be1b981110b7206ea672c26d067e) (ReplayFast.packedGroup 6 0x278c09a839d0bce18ac31786d5182e302c1338479009e15fc056876b0306036460a81e101ae2f620f0c5e70bda134c0e689750396278c1d1839d056e0ac40f08b470d662bec069801504a2296c6f180e7163902b60e6897508f2099c09a861b0bbe17c438d87a510aa02b420d865100f211345f1c3e708c2303a0bcc175026a0e0c19b817906762df460d862b182e2f8c0e6897508f204d430d80b90062216432a4be3839a25d40e589e3174b005400b8b470c063022595c6c908e6303207fc26708f203fa592c1c9039a24b45398175026a097c1338a3f0c562a8258fc5730d8128163148de68f8b11e43e2873c8f2711cc02787670f26106a058c1c7039205d409a8d9b140a282c09e8afd0132167437781cd127215d4813865b037a199c3348af315ba143406c82e50161282e0ba8a05204e04d46cd865b0c3607340e381bd0392248c5078afd0b3e02643778a0b0cce19a45378a550ade143417280db0163345429e853b1a1212fc310881d21b632ac88f8767016204b2505c1c9039a248c81381cb14f2379c2b986c11116215439e8a750c0e18145958a26940b04d46cd865b02ea186c0e681c70392072c09f8141123a267c57e80990d3a282c510832f0d86222c42a873d143a181c3028b2b1409282e0e381cb0392267c3338669142e282c06d8d149543071c0e48aa102762c7a4bec1c7039205d42ef83950dd2026434981cd0396181c302803b174a2c9400a801b12f92e960e381c9146204ec55e4ba3802a0ba405c81790bd52e860e689750396278c3038605168e2cae01d8015164b328c64f86dd192d2bf62ef83950dd1296e0ba8a5b18311e56389879504052bee1d185ed073a0ac417a8a8c95c705d40e381c917492b3e83687430dfd296e0e381c9174528360ba81c703922f8c571813d14b527be23183fe90831dc433247c78082101235ec3a7072a092a35dc2670ca109460e38af5074e0e5403c807b04a22e8234cc26708f21f1a31dc6dd0d051886020842f0809173e2738c1e860f1844420423d89ce30c20c7c18f0d321a5c592418f95fa2bd20bac1c7039205a46964135838e07240b48d2d0bbe0e5437585cf0cb60c1c0e48175026a05040e681c7027e247482f8a1d08f2099c37a81cb133e063c66c81bd073a179c04c86b306b21b5c5108573065e1b14446888f105e17ac6b985070a220ba416f823c8b9f0c1c0e48175026a05040e681c7027e247482f8a1d08f2099c37a81cb133e17b41d1839d0bce1b642e78a21013215cc19783590c42144c3478a1e8c43071c0e581c9133e17b40de862505be0bb450682f5143d173e2f3839d0db24162183c1750392071c19941778dd6026209ac1cd038e05dc49c813508f211dc57b85fb15dd04d62f883a70cb205d4813813514ee144c0de81c7039205dc5078575060e2a8c04c859d105e21640e6893919b22bdc387863b1a690a8688f833520e908de36c86b0826b0c1c0e3817702ea072411b82a1026a0cce2ce9090860f071c0e486ef21210a860e38177039205d4813850d0a222bcc5778aa301320a84302902f038e2bdc11b81cd12720e9c1ca860b1566005405c803110b2166c31f824d159d0a860e381cd1272072450785f10bce012c02782a115e108de0e381cd1272068623c847715ee1814577413582ea071c0e48177141e15d40e68939204e06f441787670baa223486090db066a447c09a8af70c0e18145598aef04c60ba4840413582ea071c0e48177141e15d40e68939204e063c2f683a304ce04d432d868e826b071c0e689390392283c66c839d0bce351c57d86d90cce19a45798add05ca0ccc840813482ef0e742f38aa320d607340e48175027a248c82f8a7508f2099c0e38aa301321bbc0bb859f204e063c0de8a790d5e15cc6ed81a114ee0bb42898625105e1af443b868a834307340e4892319ee328c00b801514d6182c513419f8dc6225c42a859a82ef07240e390a482eb0c1c2f883a7046e072c18389e30342306428982ed0b9e072453981cd12ea071c57a81bd073a0e9c1338479214e04a4199833702ea05e45ec8b7d165600545f98b468253067c23c82670c4a0e340bb817b006227bc05681950251067e133819e8167099c28982ed067602cc0cfc19f033a06641c6803113de4092059c33b0b0211e4133851305da18942ea819b032e0cd40568173016506862e783070396278c0e481cd12ea071c57a818f0bda0e8c6f281a105d20b945a38bd90c0e2a8c60b809908f216ac34781cb13c6072453981c715ea06f432d866b0cd23054620857b0a1a349a2e7c3070be20e9c37a82378cb2305a0d0c307214e37942e781cb13c6072453981cd12ea071c57a818f037a0e742f383a7071a439c0d0803113de2c843518709181241bc5a380150e02305435d86d9188218142c0837b0406305c0ea84790c4202e45be804b046d41be18390a71bca173c83750a7838e2bd40e490a586ca42426f2c1c9060e29cc0e38af5073a179c199833b17b23794620506f8396278c0e48a73039a25d40de838d1642182c6044b2193de00c428890808d77196c3338c410b021b122e7c1cd12ea098c1338b470c0e305a183c18f039a071c0de86930d7604ec1968943060e173c2e4850d0a22144c58b8b031642353c33690650bd6098c1338abd0c122c7a832c1c705d2182c55e466d8bda)) (q (ReplayFast.packedGroup 6 0x71c0de81c9039605dc09e8575027e24e44de8af90162182c3038aef03422bdc28886f50e7a2164199882e816302b40ba8177027a071c09f8af9039626f40e689390aea04d430d81c9156600540bc865b1b362bf4058809914f2379c19d86c911121d643808af30cd62b7406b8d1482f305d40568177027e071c09e8af90bda0e8c3474177815a05d40bb81c7039229dc0a08a1e82ef02b42f683a314161a3a056c175039a07240568a73125a05dc131826714622a840c180ad02ee05d40e48a73039a24b41338aa102f60e140e38a1b039626b41d183950a2605e4128812a82f302b40bb8b2515c607240e6892d04be28fc09a817514e6099c550862d151615f41c1861b0eae1a8c0bc86c6831f06540ce896d025505ee0e481cd125a098c51881cb135a005c3048a8282ef072405681c71436073449681e1039202b45398175038e33640bb869115fa026434d904882ef072c0e480ad135a07344968177002a28c400b8603150505de0c7817b039202b453981c714360d5c0e6892d026a17b41d181bd016e00c41728a5b0d1e05dc24e8d9b14ae31dc194838c85cb07240e680ad125a05ec0e38a1b039626b41d18395163a094607380e905ae298a0bbc1cb039202b44d682e514ae2a8c0bb418f82f607240568175038e07344968ae3031e15f42bc8c57152a05e455186af04a2114c17a80b688a7072c0e489ad039a24b466c80171506261c20dc3bb1b810bd60bc81c9015a29cc571832f0de2071c50d8357039626b409a861b0bda0e8c0de873900621a8c1c686c305da196c3478a5a84a3071c0e480ad1436073449681e180f64084526418f95c6063c0bcc6910bbe0e540e381c902ea2b8c056817914e5063e0e480ad14e60cbc378817b038e286c1ab81cb135a05d409a861b0bda0e8c0de86c7111a223c2f582ed05ca296c52b8aa3013216ac417850d20c21a3a0bdc1c9015a29cc0e38a1b06ae072c4d681cd125a05d409a861b037a17442e5847308f2315c550862d0c522b8c520817b0d8e223c2f582e905da28c40c1c60714b505ee0ba85df038e07241ca869102f31a5c059c6e9013102b60ba80ad02f205ec6a780b282f707340e38175015a04ec4a1813503921bd43788aa1164618a43158b0d00ee013c6364179839a071c0ba80ad0276250c09a85df03920e5412f8267158a2a843159055039a071c0ba80ad0276250c1338aa1026a072412f8ac50c562b8c357818f1b6102ce0e38175015a04ec1968693037a07241ce85e70166172428685130a222c5c52d8b031546419404c85eb0cda1a4476786670da902ce0e38175015a04ec34981c901660b7c17682e515d2296c56f8aa3013205dc3578ecf12fa1b7c5504177873a179c33481298d661b52059c1cd038e05d4056813b12860cb434981350c3606f40e4871321ce0e3442a8b2102522a9405981770c4a270c2bf8c570c5203fc550417782ea02b409d81c7157a2c0c09a861b02ee19443048aa082ef01e40e38175015a04ec2ef85f108a6118c58940b3837a02b419690e7025217ac44787130e3607340e381750276250c09a861b0bbe07241ca80b3016a1704026804f158a315c3178ae30d8e1a44374818e825307340e38175015a04ec4a1832d026a186c0e4847308f2315c550862d158a013464640b38e26189438d817b016902b60e589e30306296c28986f3016605e40e68975038e2bd40ba81bd015a305c13384790252066c0cb8ba5163902b60e38af502ea177c0e48395015a0d940bb40ad8396278c0c18a5b0a2602cc0568179039a25d409a81bd03c108762c086c883c31bcc30d86f70d16306c43c862b0bd6097c5be4183816602b40bc81cd12ea072c4f18175026a186c0de90a7030631d407f8c170c0e18145a3803b002a326a0c1c175214e02cc0568179039a25d40e589e3038e2bd409a861b037a07246cd8afd01321bbc0c18c1704ce04a42f585c90a1a223c60a86c90cce306a0c1c1c7039205d409a8d9b15fa2e8404c40b3815a05e40e689750396278c0e38af502ea04d430d81bd03920e1c17682e514b62f6455180990b5602cc334866b15c630542c0850d01b21b2419c888d009a013c4178b7d18ae11e43168c168167072c4f182ed14b60b7c50685ed05e902b61ce85e70cb602b460d8d250da902b60598a5b0cba305432f8bd90396278c1768183039a25d40568b7d009a097c32d817902ea04d430d85ed07460e742f382b709b207541dd821d18122c843d040b3839a25d40568b7d04be02cc60b86f102f2072c4f18175037a429c3038605168e30241748b210719060e0e68975015a2df412f80b3182e01340e589e30392302c03b818314b6181c3028d41168d060e0e6897508e602b45be804d04be196c2f683a3073a179c32f865d17b2305415b84d903aa0ebc86c40ad8cb607344ba83a3073a02b4571818304c6099c5a38c170c0e296c32f912117b1060e0568ae30b0207344ba81c715ea04d430d85df0be202cc60b862d181611cc02781830e361e9405a841b00f201f45f14183839a25d409a80ad15c602cc60b862d1816013c0e589e307460e743b58b5117b20adc1148cba8167160437881cd12ea072c4f181c715ea05d409a861b037a0724059847914b6429c39e885910b621540188ba3168e182c5518c09013214442d5876e815b05e40e689750396) (ReplayFast.packedGroup 6 0x1b263ef83b68d8f39e42248e7e8d87129c255858309b11aee1fc84a28b7f16fc30646af88ba16bc2da83c6845708ac11183248cbb102432e469d81a60a3234dc30314451a661ea83b68d27139c3f746898efe0772343c5830b161012336c00110221f2a334c2b90169199e14c8b868cbb14a43e34651a0fe18a61e78625888e21bc203460797c20eda302c3d5225117562ad8ca90b9732bc20345c9a12e125226bc2991885135626b85e109a917161f68dd48b3b14dc30c907c8b3714a43c28ccf080915fe1ea81f910f910b621683268afb159c04c456d808215b22b9ce9b0c223a4a2b6c55b195218842168a528ad717642b3453f8806101c2048529211d14c62948409080914be1e88986898313a425984951012201c816904d0772318c1e7449d83a630ea16dc6ef05b505de286817688e71bd43e24453838a1a6220dc1d31019061e01f818687d3074c000438d9a5e100a1c1c1cf0e1d0ce619d8338831f11ec0c7405f84ce017a059c25d01650dee1788d3886af109c3df43538de20d4a056c51301590cce23c86ba865f0f746bd42f58082360a176c04111550b962c0837a85430dcc6dd406d869601b2128c0d3094d0476180811c848b0dbc46c41e18b2232020eccb2909ce214a0d0c2fd026506761a6858d0dad063e23e83be8307132c1e0417b88a2090c0ec40b581960a3202fc479016a017c35d41798ada175c2b54175896e41f20a6c4ef079904fe0a68786826b161c36a412984d2092a07fc2f90561035e11481e4816719042cd40b1883e0efc23e8402815b0bb4344409982ea071c0e49091016205d40568099027e071c0e581c90282267c1768513039a247437981350c3606f434e859d06b202cc5108573065e1b1c446888f105e17ac239847904be284c50e862d158902ce04c8359015a02c40ba813f038e072c0e48141133e0bb40e6891d0de604d430d81bd016615c450986290c5e2874562832b01fd02ce09a8175015a026409f814101660d642ce869d0162071c0e581c9133e144c3798cd9037a1d7444887910dc61b8433c8a1901ae123429f86172091035e2f685df09e902ce0e481cd038e24742398479142618a450e409981621bcc0568175026a186c0e681c7037a0724813851305da02cc32d8d9b01ae04f42ba893915fa02642ce8129002e11dc0bd8179105e0e0c12f888d0d922b143158a78825302b40e381c902ea04d40598d9b01ae04f457e80990b3a073449c85750cb602c481385130de6186c66c81bd025211cc3c9882f07d20fb443b82450d0d04a6056817501ae04f40e381c9026a02cc6cd8afd013216742ba865b0162409c17685130de6186c578812902f218a437b8a7882f3071c0e68939037a2bdc817847902f105de06c812d0982436c3ab4129838e2bbc0e689390a261bcc00a81771565035e09a80b31b3605d4056902719b207340e4892301ae005c53581290ae215bc2978a6d130e106c5374129815a05d40e381c9141e07344919027026a02cc6cd8afd01320d942cf865b01620bb428986f3037a04a40c1887710f220bc2f5847308f229b453a862d0c5229020c1c2ed0a261a2a094c1c9039a248c0ba80ad204e035c00b8a6b002a289c133860914e9035e0e381c902ea04d40598d9b15fa02640568a0f0b3e0734491865b0162409c17685130de6186c0de80d7031e29d4094838304be28dc316862b14da2cac53c4129839206f481381cd1246071c507859f031e29d41b2818308e604a45028a6c831f099c23c818281af05d409a80b31b3602b42978db0816707340e480ad02ea035c09e8923204e02cc00a819d144d02ce09a8175015a035c09e81c9039a248c0598a750c36063c03c807b0d7a29120cec1c9039a248c00b860314d5063e0e681c9124611e413380b70062216439e40b3839202b40ba80d7027a167c05890270a261bcc09a85df038e06f41ca819d031e289c0f085d5105e0cd444682a1146e0684536862904a202cc53c42a1833a072430d83a3073a18ac53c87c1224229520d0c1cd0392248c12f80510172005c0d04251833a186c0e4862d0c5229043638a7883c302b40ba80d7027a07240c78a27039a248c23b81a18c1229aa0c7c13502ea02b409e819d039a0724491859f0162409c17685130de6177c0e381bd072a063c2398a6d0c5229e40d080b38d221a5405941a1827a07240e68923037a409c2cf819d031e11cc536862914f218b4520801504c6186c09486c7032e22243ac812a833b07242b9857114f218a4536418f802a098c0c1c18f0baa0cd405b4129839a0724491861b037a172c2398a6d0c5a18a45208a790bd6223c36340d7816205d4056902705da04d42f681cd038e07242f38939141e035c559801515460264094818308e611e45788af70c5a18a456286af066e013466685310876136457940d781ae17f4817412982ea02b40e381c90132060c2ce8a0f0aea02c481385130de604d430d81bd073a179c417888d06f604a453c4183873a179c34886d51bcd05de0e381cd127206f4304817682f7005c23b81798542175206bc0ad038e07245078575039a24e40588175204e144c37981350c3606f406b85fd02ef1f1457b40d782ea02b40588135038e171430d80d70caa17f457b40d7838e072450781cd1272409c17688591642180c57740b1815a05d409a861b039a))) (q (q (ReplayFast.packedGroup 6 0x33c2468179096a032c1d7900909d2214c29d85391fbd409625a902509d21fbc43b8efca04b3c6c7ff9048901b12d406780cb000e12341d79027201213a44558815088e1024200902511da16b44068566a04b160c8125031915640be2238f30a04f12d40038f31088e22ac79388ef8e1623aa429c8ef11ea203442950258ad613421f6c4b510221f7c1d58d7507da0ee2810c53907ed1c76310842f04521c7462540c584e60312804c1d11e19401630b8f20a003185c7df4fff8c323c9a773c6cb1dcd341e3928d069f5b312c06b827f852607cc13f4f658c2e3f8a7b1cf2501923d5a773c6750ce21a1c7734f5d89d60b040e9909f08361d4482d80f902822e3a7a3c9bd1efd3cf678080c91e793d1686990869ae71b2c6b98d9a9e6312d42018407081214a47984f438d9619d2566c19504862b32799c2bf20e12dd65ba90709e6342346ba4ba397463c7a797c12301ed3cb67a380c91e293cae2b280989e533eac30a8fa49dff18547134abd9dfe2af23d3c7a720353c4e7f486151fc53c1e7ea86191fd13bfe0e9870e9dfb3f7c30a8fd89df711947f847ab83a61eaa77ac4b31de915f60648f5886430e542f3839d064215f2778c6151e4d3b9e28f84d09d9f3cdc06590088b3712d42cd4ebb9faa034c7dc4eb7800a296a756cf1301923d12752c9231da539ee77880cd1d6539de0ca8e77213d30660ca8c19213d166e003859a9cf339e477f80cb1ec139e606480cf1e5d39de3a880f89c6f1d0431d4de79e1a03247a04de59e86033c7d64de39e7e03247814ddb9ea603247904dd58c223fda0add0c30352056c44d4dc19dce033c75d4dbb9f86033c7ab4d939f82033c7aa4d839eca033c8044d7ba00e033c7b1419d8ce606743384d29853634a262ecc5d03dd35060e990791a8135ce3558d6d86de1baa6a7c5910889351e15681e89a830af424e8b7703dd34e60e890489a6b184c7ef4d278d6a349a697c3091f15349e14986749a4b0af48184a4d949a032c0678ea49a2b034c78e4cf781a23c7266ecf21019a3f8a65ac303050532b60e89092908b0af442247ab857a1eaa651cca301a2034c73b4ca39cf6033c74f4c9b853612723e5c4350f95232614e84bd1191177610a85dc9193103c4644c8d897a41b2640c12301c531de6218fd69657184c59544c9864e17cc26484a298eb1dfc53a4c6d8ac2188262bcd0b2091310e30b8fea9883185c2fb4c3b8ac210121d2c615074914c640890930a6235d202dc41702e6016c1dc4c318c263b5a60eced31837033c75a4c198ec6052260bc3b90a62125a60ac2bd20e1303e3078fa498170b0431d4a8b9816034c5454aa5954a03340698f0498173ca40669000981312dc24b4bf39e5603348024be3889640aa51fc139147d2f8679880cb1ffd2c3658680d1019a034c77d4bd9819a3eea5d2c0d11e7d177620485dc8ebb1d744028454974703247a84ba19d56033476c4b7d9e3603247a64a45948a3aaa5a8cf23019a3f925a3cf19019a3f22595c60f1fb129a60e081c301bd02b60568a6902552c0e5818eb4964b40cc4374b238ffa2f3a464c8c920d91cbe397877e964312cc25e8ed8963b0a5c76b4b1783e63272552cf8f01963c1a449c1951549016e449805a96273eec0658f1c961b2c3406480cb1eb92c3677e80cf1e592b0e2238ac29607034476c4afd81963c62567c1cf053a2b3a57ccaf915f7032c0678ef895f33c5c0648f4895ef105c8494af583a621e2579c86f2132234a3d3c7430f4d2bc614d906c95df447c4474ae9852e38da571c2010f32216a56fc299052e3b7a56ec4b720d902163998084958b3d3c0678fba957b1eb41404939800e24e42034ab389de0b0465b477b8ef629d2552c4ef01f12a863c5901c9517032c7994a838c1e412253cc1cf209129de2b0840694eb0a5c0ee4a7383f21dec0ee4a6f9eb218447a84a6d815200da376c6ed0cc9298e2738a629437286c7e54a6b89d2001c3f4907f0c4a24b2531cb870ca31ea432887ac94b702ec01947578f2e1d5a52bc0bb00dd2956223892c949b3ab40648eb6948b032475a4a4183e62eda51fc0e7196928de003800114631fac4088628944f0afc0c04a219f7a287e3078fbe91ff2f8447f4a1b8c1e3f32500c03500660f440f98a00941b0a5c24e4a0b820e022a344c0011b26204424b438387061a22502c3d519b919b6274866c834302ec00281a093c70f541e548d187aa23424e1c0d31c3926f629c8dd48343314c0d08036919323241dc497d8a4600ca49cc005000e24e24bac60f1fc125b61ea8606927302ec1bb85b3013d0dde002800706ed24b627483ce9247032c75548d99e42183c78f48ab89d235b4469488d896612d476f487d888e181a2cdc5f70b3641f21bbc0bb2096027c1bb81b690f31c2c46948778a720004408849290df13a41e64651a05a1942291c1310266148c01b48538a2a1342406c5d70bc213da3eac06f00e6164c87a47cb887a0c9a3e2c6130fa91656037859500e9053e30b814e885b0d1c1a2842d07360d1c1a280c500dd1f0628a84d88f7f100c2d785668f430c8c546479386e22a323c8c0d305651e1e83984948ed730741dc471d8e3a01d2216c075090a01ba211c42308591a9e1a090f486871a9c1a186d48e733a3c389c6171d291bde2038da119591bce2eb85d909b11b7e2f185e909b1) (ReplayFast.packedGroup 6 0x136c25680f50e9a163e3a1878682bb163c4704151801a070c0e081bf0e2205440ae8163133e0b3c1e34695838607044d689b10d2a26ca2c1c6cb1b361ab42d885830ac9289e2738a2698771a7451181e703d20b2c1668ce4919f160c2d88326919b058447e48c7832a231c466867b119d238e06984ab0f82238606984a891ab1a1c61d43f98b0a0fe42b448cb9b92046233cc8e10cf219f447148a99196235403d88a891f323e447d869711c915ae2c1856b09a52e165c28faf1f6212dc7654b859b262e147664d93897a12d47d94d83819e032c0db4d7b819e0594692c3730521226e1948d248f6f1edc44d4d438b1e43d2692c2e30bdd09de13b80c299f722dc46f80e9119533ce00282a9051a315e679828e80471c8c0fc8d430045314e00287cf094d12060388481011e267236ac6350c620d342c686d49887132c25343fd877e0ff41e38c568b97172c2024c3b8a2a1bda60ec5830a2a16b419347cf8f9e0f0260bcda121fe101a5eeccfb084a0a1c20347cf878633ec25447c58f8a1f3a5bec4491f3d2dd67e682431f392bce0e88b748d3f090c7df44af87ce13a40e8870f164a1cd457a87ab193a106c2fb83d5096a0b8c34f84ae83c707cc0f1409b813605ba53bc0471e7d29ae80d8a4d852e398a16dc5a305b50e7e0e8839e82ef15ec0bb4473838a11ca229c6f508a50ce63788338948b184c62140b388d602ca51fc00b18a526e60238c3a8f77011c53b47578176002c01b44b18c2626e2257c1d3213e1d440008811057a1eec20d8847092a03e425884af0b3e150c3ab812c84ff07a413f81e4946f09b41a68232937b0cfc18e49238d961aaa43cc1d31a49211615e8fac902b111c1ff47bb8f763d747d447bb857a13a40e9909f083621e43d5478180162f723a5c05d006d1cd60e988448a6308340f343ed8d6a21821d9c8110fbe305a14fc3b3100d05e6298829f15f220540e981790a620a7c5be83ed03a614c414f8ead1e5a139c0a743ed9b660fb2196c6cb0c6d05e60bc8531053e39e42738a4d096a1254404902d000e40bc1e741798a620a7c6f38179102a12d4298829f0b363d8a0bcc1790a620a7c6f341798a620a7c6f18815096a05e4298829f0d22001c14b87351e6215fc3a587810f5e111c07280e314ea406c1408c1f065a0ba415d84dd061a04ac3ac87ba902b14c414f8a448e3b0f8c6394645800e1c72298c531053e1914752881501963c6c29c8d75053e20446d98f0c902b0a7c2988ea51a16191425a8815019626f478d4815937a3ee2322c29f0a623a9425a8815019640243224815853e14c475284b51a16191600087348a6314c440a8645096a074c491859b137a3e7a491c9bd1fb914c629880070c8a173e7988447096a173a298c64503a614c47d448159246205432284b503a63d1a491c645096a001c7988447102a307c477c4e71f11205632281d3147d1c2e09081188c8b3b8427386450e163b5a3e9c7e70fd6416c345c71516e509ee15f81d320ba127485b902304f5166e273859a8c8b0d6477046079dba183c76d435989ce074c51b42e78d6a085431b429f8fa613a414f82e7096a234c404902306b222ac30385f5102a17146c18d7b1bca1914440460785ce12d457983d509d21f4c073848d075e13ec3f781cf1a1623b406784d50cb6248c79f435985ce12d447742e7853e1f4c60e429f9b26317441b84e902f20a7c77782c10c0d0a7e6e084e90fa605e434888ef14d612cc25787ad10d23b441608b8f0d061a0480d835905ce1a2c194829e9b83317441b84e902f20af46e0860795ea12b42598606906f13a40e9903507de106a303ceef1dda181c41b8eea9b830af462e84e914d61e2c434901d1dc21a0c3218edc98bb074c82448378c1e1b2c77447d3906e1f4c25a84ad0272039c246888d01aa3afc6b282a90c0219ca43cc751028203e241bc1cf0cda1f4c25a8ed709d2073c51b47d391a6202481684e911de21e40e88f9f110a3e9233ac29320d9181e33a866f05261a1480d88370d01166e35084951012204481187af04f62e1a2bec7b9061905e6303859b0afa166c79386070b3631746e084b502f213a468587d30fde23bc2e2900a98bb31746c9c4b515e90a7e14f830c98bb166c7714c1b857a25ca3c3c1c10f0d09ee149827b18b91e1e0e180e08d43139c3c390688b37166c60d86a1096a181c0bc8d0b0b3a2df22cdc60718361a840bc8d0b0b3618546ed4d27837e070c0784c1b8d4212d4469907b02f2342c47790670c323bf2350c1791a161a848244afb87a221ba350c6151db91a2627384948a6312d40038db30a61181e3508ee3096a05e47e28d0b000e26f47ef8f31088e181c1ea8e27147e3e2c10681e705261a2251fc4b5052e1a22477c4e9000e1f4c63188aa8e6b1f7c4088007182d1c2e29c841a8d431a8429d81791a161cd43858ea48e6b05e451f46a18a7605e468586a10c2a1c2c76e46a18a760c240bc87351a161a8239ac1791a161cd425988ee8e6b14ec76f870b8e1635d2350d07d095a419c82d87350502349c35046c99b661b22491c0cf04f238146c9880d841a35920bcc1791836203427481791dc634f483d909f10a70744764480d924605e6812880d096a033c06583af15f613a44558815091a05e47a68f590a6e0fac429907ca04b12d4003903115f62036065880d204a)) (q (ReplayFast.packedGroup 6 0x4c476490091c22048c459829105720cbc04b83d107b2042426d819e8213342c0c580d319b207441e384a7119e17cc45f8fab09da1a5c45e409783a2342c0e78f6903160254764802d2012384409180d3051e0a8c098800905220ae414985f5116a0f041df84ad081232043a287470e9e425407b84db078a0ff41f98f9e805b00b40e881cf1ed2342c0c580d3012a0a3c15182a705220b3486782071f520ae41548cd903ca089413782710712025c26d88710c1a0f441e68a7b1f4a1f9c71b8faa812f129c08b825d1b921b0c1f08036805b07440e78f691a16062c0698095051e0a8c1538291059a433c1038ec9052633640c98111078e129c29484ad001207940af821f1e8239148368173005902560e881cf1ed2062c68581892012042413084f3048a1a7415182a704d20db408790cf040e07440e78f691a16062c069800903ca1bf404a809704e21ec47d240f5840e03d45fd426983a2342c0e78f690316091434e8ec90546042415488711f4e0a4c0c4900909b6034c134820d17f600340808711048e04840718745205a0f341e783d1006e183402e802f008a120e5be8fa484d3074468581cf1ed2062c122869d1d920aa47d382a30312402408484f109b6034c7088137022a09a47ce8829224e2812134c1d1031240240078e890316042427984f109b6342c0698cd90bea1f3c263832707b20efc204841f10ba3e7a123cd0b0316034c66c81d1095a12f43e78f9c848b07440c49009039e3da46858cd905960b3414281fe8213062480481d1039e3da4685818b19b230ec685818b01a6129c25683c70a520c0c0e88cd905260a1476482450b6623340b08f412116391481e836d1b920422122c4190a4204620ffc1e719ca07a20c4cd0b0316034c0c484db094e0f1c0e881cf1ed23ea4122824705460aa414282690cf106260e881cf1ed2342c0c580d303fe091c15182a9050a06241e384a7048a120c134c51f0d1d06260e88d0b039e3da41238ec9050a0a9c15482a301ce062c66c8871012609842a481231c2209a4106832506a20c541b6836b1e82231c0c4426983a2073c7b48bfb040e09bc134803b00660f8c00584fd1d1216d42dc889e8a9322c445d867b117d0986685836f04ed091e07381d1039e3da4685818b0d3a0da416b82f103cd07fe0e88fa8831307447a08d0b039e3da40c5869d1d920a9c0698e8903fe048c708903d1c8a06240b988c301d223020ffc1cf03a222b445788b104b60b740ff824704c21e3a2a1c3c711c214542da84fc890723dc46f867b11f50e2636986d90a8e1634470438189fa1b0a1bfc045014d0a8628f84a684ef1bac33b85b7078d097628d8521094d067e67e83cc831707447d041578c8202cc12e837e82a714542c68326823700fc02085688213360c0db81b9001e046a080c00d022903f63b387970a8502fe2e983890702171c31e819e80d30104004406384de08b2030c15702a60022017c48b04ed00b68448144804b07140df80251b1a018468c800d0a9212b407e802f059e040468084b51afa0f041e183d1005a28444a085930012123c031894302ae062a017c0251b1a018468c8549095a03f40e181c1037a340425a8d7d07820f0c1ed83df005e0dcc08880691356123c4d685b3090501a60de8593064e06bc0c58069054100be0e181c1038a06fc4cf89030b2601a4036802f017e07944db89b51376075c6a440fd838607040e281bf02f2032408480fd1afa267c48183c30b2601a40c54549804a36346d48d010f0e1d0c403868886970aa462b42a1838607140df890321062bb481e80411a5606e46c285b30a72245a0aec26f03c903d6137803280c300946c682b91a02349c3a687510e861f9c3c384ad096a35f457d83c080b70fd43988056804b0ae40128d7702ba03d402d8d1900c234020b1c55b0d65018614b8d4903ce35740f98d270ea21e240f7405b81ea05740128d771a1607040e2800d1a020a5c6a481e9042a016c0aa8cb91782015202dc0f5004a35dc68082971a920334006800902ba0a6c6d18d1703d2079c0e181c1038a06fc695805b00c22474015899e80c30d2c030818880b7085406681bd06e60444112821f094e310c6ca8cb9095a016c6be40f58572009407a8d7682bb00946bb82b9052603d668081c303821e9c06f40bf868e0642012c0250526340406981c3038206fc15c8a690e8a1d3c05f815d094e238426d82cf0a9203d41508d190222267a0aecd01057200941498a690e8a1d3c05f816319721d1c39681c1037a07140ae855d0aa615242af8d8509da015402b82150812103c2088d7d1b2a130c31c83bf090e0c9a0b1c1c3037e058a150c1c3037e0d1c0c8816395da03c468c415d817e3404012829314d21d143a78285038606fc15c83c709b603d468c8aed022205a40a8c3471a3d02fe6808025052629a43a38761038607040df8d2b028a14a41e388e105420b3c4cf83471a8500960e081bf14460c0c0128d2b02861d7c3a180bf0d4e16240ae40bf9a0200940698151054202fa0a8cd0101a6070c0e081bf133e0b3c05fc4a7095a1e1a012ca2301a6070c0e081c5037e1fc46d78151017e058c0b0899f123a009400440bf838607040de81c5037e0f1c4708c87059e1454480899f0d2a33bc2dc858d017e0c9a0a8cd011446054468c81c3037e0ae40ac83c711c2) (q (ReplayFast.packedGroup 6 0x167237fc02d1ced1bf60168a828db300b457b46d3805a310235ac02d17c51a9e01690408d2b00b45924685805a21da336c02d0cd91a0601687dc82eb00b40ba4307805a0c1a2e2c02d0b8919f601690488cf700b44164679805a362a32fc02d20f918e60168d708c5f00b48154627805a1c5a2fbc02d0fdd0e9601683a48beb00b482945c7805a29622c4c02d108d152601688488a8700b4381452f805a1bfa28dc02d20a1143e016909e875700b41d544ed805a419a26ac02d1069122e0169028890700b42fb4461805a42da000c02d00010ff60168706861700b481a410b805a042a17ec451079d09a60168c1884c30f540e94247805a203a122c01b1225073e20481d2826307340e38130831306240e741d3805a261a094cc850252336a0e7c02d0812073a0e8c5ed074617c41f2895e839f1d944c3419f895a057a0c5c5ff0cdd06260328409005a0e9c1ce822d0a5e07340e5820d0075057620380978bbe17c42314065812e01941d782291ad610242f681c703920e742f3839502ba0624203809902ae2b2418e88e1078e034c26c800905520a34089854282af02642f685df038e0e742f8839502ad0626114802d075e35ac2ad83a3073a0e9c1ca8d97219e36c43089042830f00b4387415f805a424a0aec02d07460e741d383951b1e341425a909282af0c7c19180cf030d04a622883d5025104ce2f885df08c60ebc2f683e5039a071c64b8cf107aa04c6568812912c2020449d4129839a071c38c4097812e0e741d3822f085e361a088c5290606026204bc5e70be20ebc1f38441087e08a420483e70bbe07340e385f1074e0e5412680970213116c051409787ce0e8c1d38d4b012e084c2ef85f107ce11841d38395049a0e8c1ce8d9f1916433c670844d048607e45994097842a177c2f88395012e0424005812908ba043e1d181c7073a0e9c1ca81cb1b3e433c6708d1b0c2e1134121885d13a603ac5694109839a072c50040f5863a026204bc1cd03960034500402d81ea0ae40e8802d1f52042404b84ad09ce125460f8809101640b43f98777079a1a0434183d10a1e11a434285a7077e10242c5810f022204c42138482826307447d386db005a125440387710e86202c3bb80f51aba35844298d0b03a63e8c0988293050a290c072866511ca23e419d8581061504c60e881cf1ed217d40f488db042a197c313410f881207440e78f691a1617d4154867103d21ad431782150c4e3e8a04bc10903a23ea41e083d101ea0ae40e881cf1ed2214c0168d0b09ce0f343f3907b0e8237843408fa70d0a025a084c02d091a043c26a8853005a07447ce84b51f5203d408484e7059e23b2087c1d1039e3da468582a901ea33640168f9d02f2315a07ac1d1039e3da468580f50546043a07ac0f503a2073c7b4813105fe079a098c1d1039e3da40f3813103d1043e016885303a2043c7d384b701ea3ea4347887109ce147c4764131821e03d430581d1005a12346858cd905160a3405a8ce502f2033c80483171f3a3d042748fab02220f0429d856b11e9043e0e880f5039e3da40168d0b19b20aa46798ca1051a02d41818007019e40246b281e91e8213a417f8ce506da0dac18b8fab0a76369c84d8195088e029c74440f583a2073c7b4802d1a1603d47ce8179161e043c429802d03a203d47ce84b51f52123426a88dd11e219ec33e88f311da146c330410f81ea0426429802d03a23e7425a8fa9039e3da42468d0b09ce1254404902d10520f3470883d10a620834154803909aa003408740f583a2073c7b481091a160a8c68b8e1103ce0bf47d48853005a123427380b501ea4022088c02d091a0f0408883be821307440e78f691f5200b42468d0b19b23e9409980b5051607fc298900909f60db40988108826700b427381d1039e3da44298d0b05260aa47d384b71bc2307c403844708a211243a187711d123e7c3328c35008a320c7228fa320da1adc7a0910d1f55024e17e8092822314542c584d2821f13ec4764109805a13ac67d40f589f6048c45b4097855219ca04ac0d306da349202ecb8b051d00b60e8805d1c2200b468581cf1ed2062c04a8ec901a60a3c15382a305260a4466c80f5219e081c04b81e5043e009c1388e450212136c1e384a7095a3724451810f001e0434744889f114211f41d6851d07c9043e0e88e11201200440918c8100f222cc457889d115a1d141aa815700321c7a084c1d11a16073c7b4818b01a6025414782a3054e433c016820703ca3364013809705220b5c0e8800f021a044c4548e8881eb074402e8e111a16073c7b4818b01a6025414782a91f4e3b2414882b905460a4c166900902123ea409184ef01ee22dc3a682470e86320204bc20702b901760168d0b0316034c04a8291057207440e78f69051e0a8c1068bfb001a002c80481091d12017401d8fa909de025c3ad86850c1a00bc245822916f5025e0e884511f4901760e88d0b039e3da40c580d3012a0a3c1548fa71d920f441f183e10d863e7426d8247225100b668581d1039e3da40c580d3012a0a3c151802d0012025c1068bfb042a042407a8033007202a402e84f907a239140228f9f07c224cc7ce410984ba04ca04bc1d1005a402468581cf1ed2062c0698095051e0aa47d38ec905263844091809711a23e7204bcd0b03a2073c7b4818b01a6025414782a3005a) (ReplayFast.packedGroup 6 0xe9c1ca824b0bce17c40258441021e177c22e814a81eb057408780f5038e072c0e881e9022602641428115001e33840ae810f038e072c0f48113013203d4142811909b619ec6c3415d822606040d1800302b9068e0d180cb0302071c0e58117022a0ae43a084db19c223446af47f7a15207ba3adcb311292005c4e347418396180e0e6860302511abe59b8b5901022b020d1c1130132071c0e4839d072a0c743a0875a830307340e383a7072a068a089c1cd038e0e9c1ca86af03461abc07a80cb073a0e543fb855d0ab60c8c1488d5f0302003408988c0830333843fb80f50196357c46686af0ab615741ca839d06460a4415c818111a307340e381cb030e1a04185878b203a07bc040807f1916006c48141819abe233407a87f70d5e156c065855d072a0e74191829105720602466c0f50d5e1fdc0e380cb0396136c08b800d1abe23062ae8395073a156c1918a2304a212b414981cd0392322c69688c10a1632ec68188c7a0da230e3a1852e9183094425682930bda35fc2bf8d4b05521b0a3fbc7f7117f363c2738daa917b061c3c541338266367a458c52909311d36495895d00a626120a5c1cd038e07243a6814b11622dc40268a46916301ec03f8b088d5f03d406585df038e07242f381cb0d5e15942b18d6f0006045c26d87f78a5212646c746af9b0e043c07a80cb0a520e8c0e681c7073a17c41d383950396433c45e86af0496338422588bf07e222c43fb84db205a408c08c811707960ae400681ef1916006400d8910917f07340e484090e9a01dc65d48bd872a0e8c1ce80f5074e433c06581c70396003c08b811509b6126c15c818119161a041e883d5078235fa45dc187154122d61818a8c916740b4230489d98fa0f3441483d10782339a07ac0f51af121de2ae8561064101960e681c91aa6019403844998e321262424d0870ec2146a1fbc39d072a156c04c831d0e820fda3afc75f1acd04a60e681cb0251068e022824d0345210e0c3884281eb21dc06682790746071c1ca81cb1166003c07a88b50396071c424811909b61a04185889d07aa35fa45ac877019a22d245bc10f00ed1d061ce839518d50f263a083c8916b072c0e38849020103d613c80f507a20e8c1ca82d1038e072c08c84db0d0103d643b80cd04f20e8c0e38395039603d400188b385a20452458c44b0f92413c1f8484984f22122457c427077d03d6457887704f20e8c0e3839503960b4408c80f509360f0207ac39d072a03d2457c87704f20fda456c087218e07b2454c1f90705228e20d81870a521eb465a80989143185c44fc44917f9214e4298d8e913b31f42288c9690ef09e42f685df0746071c1ca81cb09ea0b4408c485382f235fa424c3a3072a0b4238cc00110210c8619081c703920e741ca8719063e211e02381648643177c1904181839a072c019803503e60f440c0483583e600ea416c40f0e1d104620885c6904f372c684870f1b791d360e681c70e9a209c4168053126e02044ac482d839a071c0e4892101022472413c1c70392014403e804f140d1d36407804f0e99203e0e681c912b6014c493480787460e741d3839518f20f5466047ef838e072c3f789d9137e03bc4f347ef8fde2f940758ae48fdf03b40748b008fbb010c0b347c589d213bc6e847a799a61e9c63e47b189de0c2a3d3c54919a11e3e15e82c51b711dde3bb82930e691dde58b81e68ebf112c66d410f821e000c3af80070f1e1ddc6af478f8f1e1d7a3cbc44b08a2371a3c7c3a7072a09342ef85f108b6071c0e58d871b3e346c225813313a62b4c3c4c0eb06151dde0e381cb022a045c15c84db02f6367a3afc1cd038e177c2f8845b074e0e541268d588eb703240b3474d838e0724524807b14291d1e1e5874180021faa38fc3bf07a2377a094c00d0069043e09485df074607340e4839d0be20e9c1ca81cb08b609346b1871f0452361c6cf90cf19c232ec30b8449048629244b280ab009e322c0878d5718651c7e2ef85f108b6358c1d381cd03920e74119807108121c7c004810f874e0e5412685df0be2116c1d181cd073a072c6c38d9f219e338430b8449021e090c619800d13a6259400b8c8a8e3f0e741d38233039a072403884090bbe17c422d8d63072a09346c3810f03a303340e8422f8bbe0e742f38395045d1c662ef839d0bce0e5418f856301310fde0e381c9073a0e540688ac9198908be1918569013107462ef839d0bce0e5406580c90e3104ce1d1839d074e0e541fb4129839a07241ce83a7045e08b438f812900e200f409986bd1b3e33842ef85f108ba11441d383a304260e741ca8c8b03a20fde12190ce83a307340e589d312ca0054599413387c22e32098c1cd0392001c0384129874e0e74116871f039a0724038803d045e00fc39886bd1afe0e8c3a387410a52084c0e886310c9e17b42ef85f108ba0f9409881330c2e04a422483f70fee1794324824319c1074636581d08e8f07340e4807100061d160e580350c07180c019413199d2177c2f8845d0bda0f9464783d50d7a04c23a0c3a7073a08bc11685df0746055c5518d7304261aac0e8c62b03a11cc62ef85e70ad2055a38fc189073a0e9c1178d5104591c6618e8f2a8e2f061c3bf470f897a057a383c1cd0396074c29783d120c6209c01d402d805a2ffa381c02d0f891a4e0168692829f00b40a7459d805a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6241e8875f02860b145da87c9106a1e9a0cccd13159e41b46aa829303d106262ba81cd038e0e9c1ca808b088e356a099c065095a15d43e2850f20f612546c740658bda03d42ef84fd00ca128c2ba87c50a8640b4415804c80cb17b407a85df09fa179c2b282510a5215d42f881870a361e2c84a845b02661e3c0324157965631da099c1cd038e0e9c1ca824d0146019480e813319d233c4389905681bb22cc496406587460e741d38395219d01360268065019e071c0e48157008e059c2948575064201340ab86031b1d01960ab804d0c0635fc2ba80f50bda177c1d185f1072a0194002817909ee096416983e519220f543f7406582ae21dc026c15700ca35fc0c485f10bce013422280411aa5013603285751a5a35fc0c4840901ea17b42ef81cd038e072c00085430fbe408c06e819909fa2fec0ee83d1007607cc01a800b1b5613bc5da8d4519b61c1c0ca809d009a25020eecd7f182601920cccd2d0aea35fc2a1902300021fac0e681c704d20f546428c9f11020b14277808b04721bfc22380a318f903766bf815700ca10bc20480dd100e074a06ec15700ca10bc0c3877f00021f7c0328d7f031210241d181cd073a0e9c1ca81cb17f632cc1da83d1007600d40f9800b03ba32ac65380dd0139055e6bf819900ca10240ab43f587ea18646d841998bce17c403284410332179c2f8806508821cc425c84ad1b4a17c42f38065087e35fc0c484bb8d9619bc2fc8632897335fc03284118812057a134cd7f039e019212fcbeb02cd08663078482837b07442034199839a07242cf41258c22120a08dc1970222013c029c053120d04460e681c90396065c4d08051120102762ba850f0ec60442032c0651afd025e0e681c9116d0196092809d00ca15d408d809707fe14a442981731a05025e03c80968237046c09289b91a590276092809d008a338204ec11b024a07340e383a7072a32a42018447033233ac00087eb07960f54648800b049a02720ccc57509d20494458840480cb32ec092804100c90496134812502361a442ba85ed037a179c0cc840f082e104c20a8c711a6234246e2810f024e0cb400084d91b9620445eb84bd1b8612546ba85a509c203f20ccc125023615d40cc810f032e049c07580e91a5a071c0e48043159235bc6c788a31af1049e09388e4832f07240e58197134d0666681811b19c21c3c0878199065a36920cccd871b2e184c2258410832f07340e589d1009a243a0a1c5751a1233a40b98111832a050c0888852824f07340e381c9024e284c026893c824f07340e381c900a6014448e412584d2046c0878127065a043c2ba852f0e5600043fe81c7037a07240e58c6f1b0e340c6cb840f02e61b643098a391426015c4d384b909760fcc12f82190332065c2368124824f043c1348127081e36940abc70f1a05049e2f685e709b207340e48d091b96209c0b984bd0fa224a208dcd7f024e177c2f38cbb02ae046c0324269839a072445b8cba826314dc2fa41278262012c09382691b0e35fc20785630a52049c46d4563833e2382134cd871b62363c29b88d0824f04c42ba81c70392049c0678603008e363c0b385290641051e30a867c824f04c4093839d072a0c8c2b1412784d2211c0988d2d0a361d8406981270a52051c66a82691ac6111c6bf81870f1600043f582690f42278402281cd038e0274005876507951e86098839d072a0ae43d042699a5a211c2ba839d072a0c8c67080990a5209a2472c1cd038e07245638a07009e24da46fc1cd0392260c5bf804d151123760e481cb1342013c4e848cd87aa377a093c39d072a02640938322908f04c42ef85e7060602642948563108e046c466860311a335fc6d888d1197523361818099108e177c2f3811b0a5215d41d1839d074e0e542b480451a5a32ec670885302e63412423cd7f0262211c6af4853832a373c28d48478606158c54682b9039a071c1d38395049a211c6b1809d088e002c3b28dde908f33845798d9e8ac702642ef81c70392179c2b38563019e211a190c4e9093104c60988853064104c61ce8395063e02642ef81c70392179c09888cd02ca21dc08d8cbb013214a446dcd7f1b6223466c3840f0c3217d2466cd790aea0e8c1ce83a7072a36c469683090f56433a098c13119760e741ca831f1af2026425080d10aea0e8c0e381c9073a0e9c1ca81cb1b623414696830902e6269450780eb14e1230624b83cb095a258a301c0d10c0520f641e8b2890ff1f7402b4877838e0724023887702cd1f76396851a8c07071c0e486028fa3014451e474580021f7a3a0c0d10aba049a301c55d008e059a2cfc10f21c915d607a8d1a866f033c8814259839a1d12109c6130fa10746223830a83471c8c29741818a7612620bfc4ad04a105760fc81dc829722f40f64129889a044e30b902081eb05746c3815d01ea044c01e81c703a2072c001811709b619ec67040f581ea32ea089c0f502ba043c6a98cba81eb044c07a81cb001e180a093c1c703921f7207ac1c7039605740e88113001e045415c80f507460e741d38395219e322c6a581f90059044e670812901ea0574087811301ce0e8c0e681c7037a07241ce83a7072a072c125821318de433c6458d4b03f202ac4a8891f120a24d44a489470aea0cdc09e859f04b208fc0bf81a5024e21fa094c14b07c204a20a5cce102ba) (ReplayFast.packedGroup 6 0x104143422f86d207a40f382f1045d046e7d1811b1fdd06f61f08038823706f47f08359095a0b14275811b092a202483d87f30d0613b43218fea837b06f47f683591db6034c7de829b0e6a3e8a0dec359037a3f840698fbd1db63e8c0c3878b0f5a1cc20dec359095a3b6c0de8f51019e3ef446988091022408c3d78fa30e630af460d901b052e3e0a38cc71909291cbe29c866d8e32125a0dec35902f23f2c274872f1fe206f43368fd6837b001c05881bc8e5f13a40c04359895a3c7c5d180cd1fc20d647eb8539092e202c84a872f08923faa397ca4520411c1e4638e5086b33c7c0668fe101963ef41ac8fee8777097c1dd8555080906f612f85550379041e0458107171d0d062de876c82cf05bc0b383411a450c9e023855d064d0a161428a7a8d7b1af40f646f98242007a2f9c1670be605b237bc7e90f0a0f2c63183b48cc7198c374c77109a91af603f80208a23156c25443a3878e0e8c47041bb837606e4285c00d01921e0a057c1c30af6036405744ff8df20064571415b8b560204323815a816702cc04083610a150dd618b86b306ea0a420d4c00300e904ae1ae85a90351005e00b82df0a2204aa1c5c4c7078501360268b0e870f1da41c3838b025b13fc09646978e761c6c3ac876f070e04aa10ec33b04391a3e2d38469105d194e0e08581181a0b92316c3dd0781180e1688bd105ad17d60df846d00fa14962d4818c86030c0429290ca8be70db40dd40fb81f62e022f8c485018d17b629283010d1d179e2f385ed139603bc4e445ed81d203ac59f45e7957626d40768ab08bbf320c6da8199115d175605885cb8986050a190d01f06420bd22e4c1990809171e21481dc8b3f22cc5944575858a13bc07b438d89960e322b1c451048622b228fc47d0285142e47381a889ef0b0415e8e1489c30af415f8eb289b307e46fa44c99e2a139c78844b98812171a232c3d5004511760fc814a88b7152c202442f9f6e3f4c1848f4a88472c847e484b71da9106e4468fce88333cfc71d82171ea108b631882710459013e08b811f0a42013a1fbc00f0356045a18fc16706820c7a1fac7a9101220ea1f2c4e70f521eb4816907f10790f661ec83be8793132c1a543a788ca34d477d434b874e129a19ec33d024d0136026834a875b013467943a7809a1f3a0a9c04d02a50e8e02688d4873b013460b4395809a1bda1c6c04d18a50c9e02685ca864b01344674321809a30720ffc04d03fd0c4e0268bdc85e701343e542d3809a1322143c04d0ba909a6026842284570134115425f809a36da10fc04d043d0896026822484b30134657422f809a33920eec04d0719009e0268026839b01342f941cb809a0c4a0e4c04d050d071e0268418833301341d64197809a43fa0a1c04d064d049e02683248237172444040c780d6031a088c1e503ce0efc1e0862d0c1a147c33582fb0d1d043e022835681eb0ee404ed04d09a9019629c85f480a7045c027c2f3026d0136032804d0392073404e806500a6011c6c3804f0c2e367a027c06500a6010c67080010ffa013c204805081331cbc4184053830e1eb403281c70392026418180531ade15d46bc8b8f1b5502662ba80f509d201940e381c90132059429480cf033103d603281c70392014c5648d8e80a7013c02980010ffa10240a1852907ea361a029c0650c06363c2ba80010fd60194274805314aa1eea029c8b10285014622583f2809f046c6708cbb0236019402680f50bda177c0e681c703920e741d3810f008e180c27b80510466320c2238053117e2c2c50c804f1281014e02683bf07a207340e58053117e24540e481cb1356013c4f640538aea03ac1e440518aea049c029807d0f120142087c5df0be2043c22e879703b9014e2ba812700a603ac0e681c90e99014e0e681cb032e014c0884199883635e208dc199039a071c1178447014608e465d810f039a072c093811b0aea061c3c580e9203a357a117c10f039a072c65d8127045e046a028c19700a22372117c7890ae907760e488df101e01440278a3a833315d40328d63088e1d043e2830a828701940e381c9073a0e5412f8168813b142c2cf406580ca0274117413398b2298204ecdab0aea34b402681c9039a142c032839d072a13bc0c3868107a20c8c04c8529115e027409980651b6104ce03285e7073a1b5c0c38133024a3432099c5df072a019437485ed01ea13f40e4817310922a7c34b8a9c813b33340928cc680cb34b46d585ed01ea177c27e8065013a04cc2ba81cd0746071c1ce83a7072a1f140c3830b0f16111c05182391102433a099ccff01a60fda04ec04d03920734032850b013a17b407a85df09fa15d40998195039a071c277830b0ca61af456b41338aea01942f680f50bbe13f467a84ef0a86143c000830b0d0240b483d844707a2025c6758495095a28c4001857509de07340e580351139025e67f855b000e101a032c04d00ca025c204843b0266050c6748ced0313184c33e414380021ff40a18dcd1bae112c30983f28287050c2a1874f00021fac2ba889301160b143af41438aea34fc6988d3719ae13bc309885c826700f40878d5280cb15d40328d3f1a6213bc18584491a7502766658cf51a2605cc04e4065809a04cc03284cb1976369408780f50aea143c3a48543205a146c3b081870f16019425681cd03960664277814d0116)) (q (ReplayFast.packedGroup 6 0x1f0c6248507108e0ccc2fa875b0cf2108c787461d9e861b2c33782fb09760de405181190c62186c32d8691099201b43808e6e863b1b2c337868d0c6210247a184bb068a0bec149861b0cb61a4483b84210856025c3dd81430e1a15544918d9b067a101c17583790dce08841378003000e011418e8117050a179c26487011cbe39ac7398e71096a1872380c7c31892141c3db8847066603641218b34899339b42648c488beb37fc6f481731be904b6548812d189906360e185a10ece2aa45e5857b01b201fc1c3412d8e022bbc17240eb8af60364096897f185a30bc6128ba9160a1bc41b080eb0be904b637a812d12c225dc49d846b06c202044bd81c30b4203ac0c6412d84ca0ba400a8ad108f204b241dc925150a29f45408a8714fe11e42d0889c88a727ac06c8c2a8667211c199894b169e2d2c5a68b490b02114a199c83b107a11dc378821d0ca6222c42a833316ca16845ab483b929e253441d8954908f28ac514891f145a28bc51985a108d207143b3483d96c22d9c5ac8b6b0af6114a404c0d9131a26244c889790b4220f23bac92f01b2263a370c2e501b23152229c5a108a51abe48a89011222243441d891a89ff13fc59e867f16c513fe2d180d90ede19fc4e4415982b21c32133c26709fd18fe3578b5d167a2ae4077863e8d5f1dbc370889511321a8c3ba888d16ce2d0c56086af16b203bc095476f96d22dbc5ad8b6d146a1404378846b0ca518fe5b18ab9166a056c5a94177838227d44fb89d313b627cc19d863f04b61dba074c2e902ee202458a80e917e90d8e05188471cde1f0c1b188b501b222ac4584847814604cc42388ad0d8f1b1c0b98e2e916f04cc423c84713e22e9c4e04847908e036462248b58f860d8c06c807b942a249c03d8a489163282403e8920915b1f0c06c836291571f0c1b1808100fe036448e48a39be21144709489d8a021d9a449c5090ca522362bc86c08ecf1bc42bc87668b0b16142b285db088121fe1a2822904560c5c15747678ece1a8c36048778bae16146b9486d81de02ca431c2dd03d60d6c163437986f2009a27fc2dd03d613fa430c6cb0d5a248c2c285b302c2159242ec5850b5a050a19ec9231b361b9c19e48538bf219ba1b1c36310a62c4403d8bb090a701f403f8ad486c726241b189668f871f0c488890301022422099c133134603bc076899e908f0364404483d88d2194a41dc5a108d21bc4329476f85ba1dba2b4c5ad09fa17842b448358abe2f5c3f8831b171120c62ad83fe9043109c66188ae8fa309e43e8829b053238ca390c00708090b9e29d8f4511d50a7614e82e710421c82417c3d508921d1a415c0b104be0f0a413c489077d155e2ab82f4822308341f081108c3f187c1cb480f89de0b140bd480b8d9618ca3f7c00707911ede3f78eb28dcb3c24782829b1d4d0b2633f835f05be03b437287b705911b9633f86e4901303ac0768ae6900f297c549867f15311fbe2738eb08acf0ffc20180470acd056e1b0815a8f4b096c00a8bba8edf1bbc58d45a38b42168c5ad4577965e0d7c1ad8b3884a715dc284876f0f4a094a122c7ef048a25e23f7c019002a27921b1c993127e244c4b8836301d2056a211c2431cdd106e211841b1fc91b961af86e48fa339045748e5a8f9f0d9437047cb83920efa3e2c41f02850eee61a88e9203e11f41dd478f88a222aa3c4c4cb0951043e087804504be115c641473f9dfe3882393c045050d163e2638142853b12dc14e886080e701c464a8072894b09dc35541a3852e1a9a079c47d0912027a042c21908a21cfa02bc457080500960128057010a337a02bc1a3191203cc1e8805719721e5c6c6875703e608346a4903d01a6061c6808c751aed03ce2a1902d079600960128d8508923672012cd9d094a346401284db01e500960d18c89004a129468c858f088e0c2c2778da88b1f1e5c6c681c1037e1db404b8d2b1b5e1f3c6bb88b50215068e3e28d7d038607141ea81a2894b1f146be80571972070c0e284a519120f5400f87890e4e111c5f482191b2912963cb8d8d00ae32e4200c0cd00b7010484140578f8a35f40e081c5037e1fbc66f84a509b6016c695850f0a5e0c2c3b1872b088e051402b85290812103c6c28045080103ce0e181bf01e5016e3e587971b1a03443e28d7d17ae36bc02d84a8894b1f146be87971b1a163c256878f1a5603445eb84a500b636ba3c7c58f095a201c6bb87c51afa07040e287d10f1e361202dc7971b1a07040e285290aba016c6c248078f2e36343e5825080b7103c30c805a8b1f163c68047ef810a11446ce4085838a06fc04247d18f2e36340e081c50f9e14bc6d7872b1a4231ea3e7c1c1037e0c2408547c58f8a25143e5cd01095a163e2c7852e8f8b32240e181c10f9612b468088c301c11e9e066834a8347068c00f47979a021f143cb8d7d0d02143c1e887490f4d1f2e0e181c50a861c94553801e8f8b139c6d445c78082171a3d4c00f20711e9e43187868f43162c0a147979a02230c3cb40f38a861d3c0794797896a1e1a3c7c40f10fd1e260e181c5003e2fb44f1478381a601323b8c3a9158600a23b4c127043e1d9610381e48ec30afc0bd461f8c3e0f3a3afc2a3004d12e622584b907851d3630b8cf88e8302ac042c0850a851cee0c984db023d1cc61e084408d8b1b1443684be8c8716bc23d814286b3) (ReplayFast.packedGroup 6 0x1b2c3378f4305f612ec1a286310d1a21dc057802701860b442ff8601002e186c32d869110ba16b4354815908ce13d427e848d17ae128407381fd0586108c199857b063a040c19c84bf103a206419a88550d7e265c5e587a513fd0ce6286850913d50c76051831c866730ac62a8bf91322099c5df431d8382196c2bd830104ca02fc42c881b097e14245d5831d13010c065938c2f132e2f2c634836100fa142437785248587039c30d858105ca220c444888b10ea1ed43ce885505861afc03d84bf0b8614244bf8ba91a662c1203dcc4716322fdc03d898e8587039c30d810306da049c12b8655137a09e41618bbd10c62fda161c4bf0a1a14244f441fd81ce196c0fe810306da06d4093807904ae088c5488aa915562a144978a97135e169c28480190af20e1a111c655109e2164428889100621a8c161888d0446108a161c929048a02da111caad14ce0d7c2d3863d0dc507f632d80a3033607ec211893115520c7452841fb8d8222342e08a97151e292c0598a168337220c445887510aa1afc5488a65143a24bc03dc07d0255017e365866f1e860bec25d83450c621a3443b80af004e030c16885ff0c02186c32d869100be066c23385db084210d46b983330d52056403d81fb100e2234445885503fa072c12b86551556299433f8a9a83fb15948788005019a00dc18081331d5507ee36586310cde1a3443b80af1e860bec25d8345004e030c0cd84210bb635cc02f86f10bfe180400b861b0cb61a440e0833b05ca0d4c44781390aca43c412880051b5a00dc1128df706a23b240fe81fb0bd501ee36586310cde1a3443b80af1e860bec25d834501860ccc0518d7305a217fc30080170812085430d865b05863b4403d835302721594878848d04a2001473d8ef71dca399c123803709ee2b3203dc0a304464064751844b00f5088e1118ea10c2e112444f8927152229741338a4885870ce472e8e471c62088e12184511491066e25d86cb0c62066c43b866f0d1a050c2aa8559039a3d0c17d85ff10fe0f042c2419b8d9618c4337868d10ee3d0c17d84bb0286031c2ff833d04ae088c110873112461b6c36586310cde1a3443b80af1e860bec25d8345004e030c051805f0de20c0c16885ff0c02005c30d865b0d221eec1ce870d0006001c01b811f18fe09bc447837f0266070419d83531d7e3b240fb81f90bd637e46f782c3033609041b3850e86ff3aa426c8ea684df2c7c446821d1529056e0e086f10ca622742818c28818f0bac2d989228187121413780c700d6030c0a18127128a11040d9800b06fd017e7a186cb0cde0bec25d802705a217fc318868d10ee02bc30080170c36108c0ad81430b2e017a0adc61b0d9618c4337868d10ee02bc7a184bb0c02005c2ff82fb05a2009c21185db084235cc19986a90146093c62d8bcb18022c9c63480ef0cfe056a127c24f05bd108e6138bf11772262c1338c4c80bf1b2c33785ff00be30bc1e28c5a80bf1b2c33785ff0c621a3443b80af0c02005c30d82df0782017a127c24f063b190403f8e6485bf26041e2899480bf099405f884f100a017c127cbc5078a2eaa02fc46b0c8201fc22a805f07ce108a115c6b10b621ab205fc46b0ca902be23d8643032e248a00bc6cb0cde1a343188f4309760d1417d861b0cb61a4405f85ff05a221dc12786ad1246009c0ac885d0b5a119c24284fd01ce08ac081836d024e095c00b831d16c22dbc5a78b431466273c377850905be2d642d380ae863b223410e8a2c802f2224445875910aa19545a689cd12a6005c5a0424f8c361a4417583790b6e19840a184fd17ae119c24280e70e1a08ae11585c1049e214435186c116b216a4560424f849e16a44a6873d16ad093e55f87b3155d08ae1158a2b169225345ab8b5316b2160428484728457093c1158b6b166e02cc560424f95722cd40598b5e845708ac44687671106142443a8ab5166234cc4a540bf8d9619bc2ff86cb0cde1a343188f4305f60b4443b80bf08420c740a185551246101c1758003000e047c08e40bf8d963d0c33782fb05a218c425d861b0cb61a44199824f08ce121405f8379045613245aa8abb16962d745b385a909fd132626485a10b4a2ada264c4c9113a2d641e28b4e89932cf455c8b3516a621b45af422b837e071449a40bf849e119c11583330d963d0c33782fb05a218c425d861b0cb61a44356802702b215dc05f85a30c7e132437885070cfe289459d88931679141e3b78b62817f2d545b48b4b16ba2d9c5b280bf0b4e13fe2848766849f0ccc127822b0d9618c443b8f430cde0bec34684bb028616c4356887f088113265b7867f1685093e3658f430cde0bec1688631097625142f8824e84570ccc365863110ee3d0c33782fb05a212ec4918d9b1ae60dbc2ed833d045609bc2208945049f31fc2f3824e86671b2c31882eb0d5a248c4308bdb19490b461428a7b06d20b42127c6cb0c6212ec3378f4305f6186c348811906661ab44918159049e009c26480a31cdd132603c84ff0991009e1b5802689ff196c380442380961102127c4bb0d9618c419986ad1246056408c831d0cde3d0c17d861b0cb61a445eb84a710fe001c002809f1cde3aac12787c318920d8c28384ff108d0cce08c803b063a1b2c337868d0c6212ec7a182fb0c36196c3488379014618745eb84a30e1a14a42d882f31cde))) (q (q (ReplayFast.packedGroup 6 0x414265849f0986131c1ab82b3080e065c52984471a5e0ad408386e517a5036e1008f3f019e03240b18005000e036c7bb8f931e163b1c7c884e9057a28c43aa871501ee3cbc0f78121034e383a06dc0cf0192058c002800709ce036c7c68f051d823dac1628a310eaa1c542ba8f2f03de048470581a783e606f206dc4e702c6001c1018f6d1e7a3dcc75e82c114620f943aa82832036070c07b832907ea036c3f98c1f0f1e302c22781a6840703242738007057e28c438a901d1e061ebc83482bf20360ca438a8bb705c60d5412d87551a4e3afc6a68f2f0f29058e0bc816304032e947c0416382c63e220fdc20f024d058e0b181fa82c3152434085890f1638341e8816083f705e47c0416382c6034c7bd4163819a3c0c7c282c103f613bc0c387ad10d20a0c31d86830606058c7bc41fb858213bc0c387ad10d241a434183031a5e058e36d8162838f0fd407b41c58c2640820e1c4eb058203e20dcc4b70bed06d60c386d2833714e4604418d95fa3eda0bec2bf14e505de30983aa82c304840adc817176904f65ba8e8c826715140a1412d895a005420d412b8e1e3b6208ec51d0649041626385d48207160c00a40b381661a72079c041077503be001848081d7034419340e9862a35ea06cc5ab0f9d031e06483f6818716bc1fc40c18b0e0d0a05fc7971b1902de5c6843b0452035c304863481670034007825111fa232a057c781001200d402080c0815b001400380f304d501f60bc8fc680f7085c443406d84e6049a031c4b50d250186368806280bf0af415f80ac80630e6c126402783e61dea00cc4e71e9d005e2be85ee802b00543658852802b3d0c25d83450d9619bc17d861b0cb61a44318868d10ee02bc30080170bfe0b4400a86b10d5a08ac17583790cee050c061835108ce009c33084fd091a2f5c073870d033601ec0e0805f01b206d43e1803100da0b941c282dd111600644854031884627144ff803113ad017e2bd805f0846018425f8813103221d442a86bf164e3004095807d132d01862e18509160e30bc0598baa80bf15ec0e0806d06760b9416e86c51106170c284887512de2b946998b92804f1b2c7a1866f05f60b4431888770d1a005411581430d62119c356867706a212ec1a280af06f2030c17585ff0c02005c30d8691036a028c32d803b02320044030802703860ba402f806d08460ccc19c80d901d6093c00d8997031a316a036c6f106760b94445888f10aa17ac35f825b04c625a202fc1330335009e3e1802700bd0186030870c804f009c13180191116223410e89a880bf108c4e289ff13be27ec4eb80ef006316a405940278d5e24542808912802b1b2c7a1866f05f60b442ff86310d1a21dc05784bb0c02005c1a2861b0cb61a4401380c300be01b4081801505d60dbc35486eb044a049c2cb8dad04ae0a240e3811d0076031c01887c3016e215400c86bf123102de445882304de27f419989b1138a27ec2b7848f027a150200cc71b10aa02dc35f801913d100c606380a3038602fc0748031084609bc44588550d7e04b46234031914600c435f810503d605f2018c85910a200c435180b70f4a09bc03e8ad881d31dd435f88510d4609bc16f8422818f174c2e885cd018e1abc40480bf02b624a2063c47708f211b4612401582063d0c365866f05f612ec02f887f0c6201b41a2868d10ee02bc01380c305a217fc30080170c36196c3488923036a00ec00a84670b9a050c06385590aaa028c08c8441075e0d8c07487c30d5e39bc23688b681d304642e980bf02b6201c07485f482b7174c06c883b08ea11a409640bf848a006c06c883a802b01b417d8027068a186c348815b04ca1afc0bb885b10a201e43cc86a302c21f0c17480bf055e07541018245003600544468980817f443418b86910c360bec013806d02b609940bb807902c21f0c43f82251b5a09e414481b90bb6155422080bf075e04cc09180e88373050c21090f082b7056c131825b0eea24220dac11d214631fa0b0c5b306da05840dc415b820a056c0bec223149d056e16e81eb02b62a6c5488aab135e191c164415b82fa22243848201048a03644fc89ff13e616840ad410593ba2fdc06c8a6482073d0c365866f05f612ec02f887f0c6201b41a2868d10ee02bc01380c305a217fc30080170c36196c3488159124621742d68467084213d427e8bd70942039c0828225024e36b412b8279017e040c0da807902ee07140be88830f6a088c0fd89dd01b22fda0fdc2dd03f607ac1634223977a03644ea41fb86b60d7c5e641c595222aa45558a85125e2a5c52789af0af2169c28481c500321a5c3d2417d8dc208744ff41778dea088c35f81c110b22144351821d08460ccc229833901b215ec3478a02817f028c0cd81c100f603642bd81fb08461b1c18087c30dea02fc63f884f10b2216c00987b50062099c0bb82dd03820b1c0f585eb12d605f405c426797ce301c284868e83f70704378833b05ca220c445888f1122215435f81fb0bd60b746018bef1732169c84286e283f705dc601836515d505de1ad835d06be2b6a082c0e7004e1a441a8836d014601240048105033605dc03dc33305ca220c445887510aa1afc03d419b833607ec5438931155229441338a6682ef028c06c87c30d8e27040bb85ab13ed05662db8d6c80bf017c0ac81fd924616dc6b9415980be) (ReplayFast.packedGroup 6 0x38947998e168b4338647e685771d190ff67118e970aee3fca030ce971fe63c8c12183fc805f00bc31a80610c61167e0bc835c8b3712d400083b28b2f10a402b81968b1f023c0394589857e2002087c10f00291616307849c86bb061c1c1878b052607bc15c828c833323a42148c3503321f1a157c4c50d1a128c337867303921b3415783a105ee1964306418383060d721eecda1080e0e1c1ee84450d621aac2eb8d6c86270f0418984a287770eec27e82a08b070ae401645818ab60f1c4708515084e15f619283348af70afc5794579897a2b3a2bbc1f90acb22f46084563858a1bfa264c6170991005e19580168ab30d2415b45178c2e145a2a4c3d1077d151606687a885a30334168439784860e5a011c3d513c6008c3f04525881e12fa280cf571e9a14942588f5300321402292cf4d1eae3d0479f851f09623d2475a82bf1419147e06984b10a2e3d4a28cc8b313c5145e22485068a271fa43fd87e48a1b1fa410c414f89ce053a283c30b0a0b2e7431745019166221227fcef91e92219c7aa44f78da2049a27ac7e901151366121809088a70ae422944cd88660efa264c44901b912fe6d98b228203000408044bb8e8a0eda258c6171ea5128625684b3002a3d52249c09d0fe9017e289805e890f139c24c4485896a11b2240c3d50e0511e630c8f5888eb0a4c34d446d8cfa17140af446b891a005408184ad06061a82233c3d10ead1156207815e88a70a4c539444f89ce1812180c4e706010cf619e863a860f0c1c35b840910be1992221c7d30b3611064328b28887713ac1628f2f216a2ed221cc2bf1086061c149878b1482079a21bc41701e905760f78c2102b910c6090857488470274502414d89de05346588f2e884316cc02743f9871a1fbc28241f1905207c40ae43f7824615d21efc6f317bd08be34e822f14450ce61ef833887bb10146d08d4e87b7148428e8034873b111422184cb09860e7452943bb88f61e821cdc4e7095a1c621cac2971db90c7e18f816e86ef1ae40b741a1852e3ad2049c0d1019a06843ab8a3f0bc21764049852119321aec1bb4387924616ec6b943858f261d7a1b5c4cd203d00c61b5803106450dfe020807286f3121c457436d86120a0209ad0771b6a04d431a43678082131c1b3836d063a209c039436d8986131c1ca83c686cf15741e387cb05e9041622b8104869b065c81c4135869a04d21b2c51d0a2e09421b1c5d70bb2134a1afc4c70266050c202832506bd014e029811e86c3162c2e542a1839a128a0dbc3c704a2154c2e540a38286146415040a18142028c0078095036d0c76261813283c3078418e86d6868b2e5c119c34504650d7e00384aa86bb132c2514237871e0dbc11b42b38dba0aca1adc00d007109c6138860c86a714542c7426d84da1ffa1a8c1430687131c21c433d90d21d4c79742fb85f621c219dc5b714a50ce61ed8142866b0ccc26388310a3e0efa0c1c7ef13360c4c0c14333884a1f12194c1530d610c9e2948814864b16b42da83fe80af011402b431d869207a2174c43105d10c062fb88650b3d0bc6265801485d30f6c1df42e5886e0e2a171c32f05a20b7e21883d885bb210426a42d18286073427984aa82031ff4080429f853e125a164c303052210ba163c2171c9d0b0e7f086111fd104ce2a78132858310ac210814285670b144408b450d050ab625e80f4851f1d940934289855a049a137c045084e20846da83c321d6043c269426b8156158a133c43321ed0996437886511a5098e069872684b7139c3e441fb834e07ea12bc29305721a72127c619075505fe1db84db02fd088e80e84470445093626d8cfe848b112c3a3422384720ea210ec6191c99080e069838906920c620a8c8e101a2288c0a8816c8403139c25b87188383011c0688286837f139c5184145837e07040a241ed88960f543a341c3891e0fc20dec717110d06c625a83b282031f7c25840a7801e029a015c02b0201069e17882f70d39058e2568cce8103020407cc0f90ea2143a040cdb30fd60f3c04088ba81ef112404540db85221ac4147834905de049a058c2cb051902b60b18f7d000e02c405688e9085230d40cb85c8815b03dc06d83d10d2a03dc06d81bd095a0f8400380b1078610941ee814307a2070c7858747034e111c74381b10159070e2738680837b036c1e880f703b203dc0038f771b66377c4088ddc834f3e5c0b0c4510e8d036e07b80db078222bc2568161034e06f40ad80051c863ddc7cb850f02e6061c12184510e921d1c070878b03da04840f9801b0072383a0decec709ce307c2288ec4834f3a0c74281a71d0d05861e084ad02c206f407b80070162036c75f8e3f095a001c6d9850f10221d24344849720da14a414d84071f32116412f41bd81ee0f0425688af1ee63dc47bb81a78c1e1a4a0b0c0f7000e056c7c880cb1e160004274881109263194185415b89ce1c6207bc00501ee2a940b080d31d823e447b584ef058a061c34085890a921e2c1e8812102b6382a0b0c0f7154a00147c78ec31f2a3dbc27782c5030e05820cbc007203e23a461a86870a3a041622c814281ef058c07b8f6d1ede03dc0668f771d7a3c0416084ef030e1a043d683d110720f042658f7481ef3e040b18f7d1f12036c00380b101ee0f0c1e084250626128c2a783dd028503de00380b104f2033416a82bf0272)) (q (ReplayFast.packedGroup 6 0x3eea163c041058e100c203855504d10b1e0208459020a09a422d4199858e0504017819900820f6c2ad84071b42118c2da84a3095a0fa4746855b080e111c6548409050e03341dc87d71d320e7473743e98af60fa21edc1870f161294748439da05a022a163c02f02820b1c0cc83fd07b60e7474e839f20050ff6163819915160d647e442c7858e01041fe857b1d3e0e7c80643fd858e0f6c1cec0d307390f6e1ac839d9d220e7c7f142c7858e3c5c68a83591e390b1e02082c7069a3eec1cdc0cd050d0d36065839c858f0b1c1a680cb019a38a21a6c3591c390b1e020805b0e222f620c7c041085230d40c787c70b1e0d3214cc29714c5050601785c70281084649c903c828300bc10881411fa2000402081b084233b840a0c041020f00040df40fb884e36d46418529088e230201ac193023100be0178107006a03ec0228e4f0ab636d47298e510a1a0a6207dc035005e041c0228e571ca603ec728860f060103ee6da8c830a52111c84e4035805e041c0a08035008a03ec6d987eb05323eec7f3811b852e043e15f884281f73b648508298806b098c76c81870a361dfc39680351c3a07e403d8c231fc2043c7f24035928a1e0401a826f058e046a01ac0450e0a25141f0800b0f0210242128059015200dc1ed80350422041407d809e828300bc08380451b6606fc28d872d030e1dfc24681411c4a01ec1378fee83af0a44181884882831c141f088af08123b842d28fee820f00bc0eb839b07fa01147278e490ab60a1c6548407019a0f742238e3905aa1f443c88e57057a2f54083814115650ff61318e4e8737075c0178e4b008a38d42e78e5683af00bc0eb83fd008a061c3d6839b1f923edc2ad828719522d1c1ee84d71f9d0e6e022839b0af7156c65485498b6e101a1fec1d7005e0ff40228db3037e3f421fec0451b6606fc1fe4441825a3b6a1fec50f0e923b8425a906d052e3f0a0ebc02f04c6075c7e4804507350e760fc83d50dee05763bf878b02b90e6e28787490a361cb476c839d1fc204b41cd8acf1fc90e7620b82c7207d0e6e773812d0ce9075e01781d7008a36cc0df8fd10b3e07e471241d7808a36cc0df87df1dc23f440b9850f0e92146c396859f096a07cc1db906d01c20f440eb805582420154054803a864f1fa483f81da8533156c654835305b109ae1938496841f20443f581db88821a22017c20f005e3a2c0c38e990f5a0afc535402f841e00bc1cd839d03b609ac2ad8183030e1e2c14c439d841e00bc1cd81db1b660e7214cc29907f90e762d385770b81076e382894507c2102421384ad03b60d4c7dd8fe70af63f8a1a9c41f0b16109c2ad8353000e0e720edc1db02b6395a0edc1871b66146c3bf88110e5a1a247e18fef15ea085c0ed8f2500b207cc0068a6c87373edc1cd83e99f9204f47e6887908a22d1c126830a87370fa42d18fd0841f00bc1cd820f0a9109de2ad80d30b021e2413b45499d1a38bc748855b01a61e242888e631d2e12b4567420f841e0e6c017854884d738740fc826a8a9316842a48deb0aee394a2a4c1870efe16a42bb89c30a9116a67f18e210b0201ec7f5454988a215dc185824d1c390d4e2ad878919fe0cec1a9420f873600bc2a48705128a109c2c5841f041e3f8c2ad84cb06c20cec1e3420f9b661fac10745499f92156c1e384db061611447e6439b805e0e6c2d485af1b661fac0c3877f1d1a38bc03d8e991d262ca421385488b5f07e42bb81870f1607bc15c8db30b5e0a3414988a88b83168c7fa45af800e06fc7fa45a99be636cc2d3c5a31c490e6e01785a71d1a3a641cd89448b4f36cc2d185a71fea032c1cf8f248b4f36cc2d385a390221fac5e48b290d1211441e884ad07823f32030c0070b6500be01785c10b4601846f985c10b4601841ea82610e8e16bc74845a38b8200bc2d48db30fd6061c3c585430e4a170c0c3878b0b45170601785c10b91172e67f851109b612b4302426b9c9e09ac7f145c98b6236cc0c385430fd61e2c3928e911c3a170e0fc89e307aa1af22e0c02f1b6620442cf81f90b82170c6fe8dfb09661a222e1c4b50d1238922e0cdb31022167c0fc83fb1bee12d4344815f1bda105c71645b78812111c2d5c15f173e0c2a2b1c4ef0ac500be2d5802f1d223a642d88e8b057e293442145b18ab6238425683c709b616c2017c5ab005e01860c3878b075e13dc2ad85b3000e033465484070812111c0af830b0b6e0f7425e80608b6f2e842778ee08b6733fc28884db095a16c6185815f0b5f111c204883089ef3eec252cfe71e663f8a13bc20306ea1292017cdb30fd616ac017820f1fc63fac729855b0db212b4470420f88a20f3c26d8d3912ea034c67f402f8b560fec0178fe70b5e3f8a017cdb30fbe156c06983a311c20dd400184ad04ee00bc35581a7041e13da2d7c5430e66061c3c58db3109a1fac608845115e6090c0f983cf0796021c33f83d10152192c01d864f0b5b17b430645ab8b5616a66d988111d2a16a437e8e928b5736cc40887eb02f2169c3448bc9096a114476e45a78a861ccc6d987eb1fea0e7c2288af30486169c1e743fb802a1b2c256815f08120cb431882150bf20fec353402f82be0edc20483d1005e00da2d4c5a90d123a622d4c4ad0966005474b45a781120ae426d819313323c922d2c217207d0a662d1857711520a647df45a39c42) (q (ReplayFast.packedGroup 6 0xbc01185b11ef900be011802f1f01009e46b852e804701842b087bb137204ac2048059088e01ec011802f01020b1c21487ed1f923c7445282bd1c3a002c81e80bb07c62c0c01380368103016403087bb0ac226e4095802f08ae116403d80451c9e02047e48db51fc21fb410b8f1d057a200c6028fe503f2097c4a28e1c8103016403087bb0ac226e4095802f008a039a030c08100b2018403d827902820b1a040c06100b201142ad840708b23684654802301023d2c1b0862d0665020602c80610ab6008c39380cd008a32a403d83af080e111c13c8ef907ba3d5c50584fe80f70164017807b0f7626e42b0809b02563eea03dc059008a008c01780610ab6098c3938ca9080e368400280cd161a116403d8f5b06c20c4a03dc447081222947038f610776022c1ce83e30fce07cc01c875108610186011802f1e9d0166011805900c2156c1ac8621019a034403d80811cfa39a473082bd052e161473f408180b2018403d8359004603440668ef9057a02042778f5680f70164020806106b203442ad83a3004600bc5868ca31ebe203c7b04061805e3a44017802300b23d3c4dc84291f9200bc01180591e9e01844dc84090f76111c4528e1d15da0262030c10d1e9d0166017805900c2065c2b087bb137204ac20480471d22393c7e484271fc201ec70e818f01333c7415e8af31fc501ee10b809900f5065e2b087bb137204ac08640618046016401780611e9e065c2ad8f4b1df2060c15e8adf1085065e2ad80cd095612a47a584f109e60cd2030c059004600bc7a78f490ab60f1c4708f4b09b60d4c0e8883080b300bc1d7805900c21eec4dc8561008e00240958fbb1e3a061c3d684d707ba3f92095c0d104b10186011802f1e9e01842bd4059805e01643dd89b90ac2011c064825901cf10241d783dd02563f9202cc023005e016407381970ab6033425484ad1c76068420c8f51082e1daa0cbce3d1ece085c0d18eb881cf0ebc011802f1e9e156c06684ab032e12a202cc0e7075e008c0178b0d1c763d3c2ad8287095612a42e580031e92136c2568e0506ea065c89484191ea20f4420b83b90ed61f64149872d063201640fd8a6c832f13cc2ad808508c60e1c36f410d80123eea042c097106213c427982c0805f043401787bb1372111c2048429010a065c04d87ed1efa05e481e8299095e22947004197810a043401789b908523df40178009010a08f40bc810d005e02144dc84090f76111c0738196853322947054197914a065a11ecf7b095e3c0a042c10d005e26e421487bb088e31b404287ed047a3c647e582991f9908f64dc87ed013610243dd844702f2229481e8300810b26e421487bb088e0024042823d1d1a3c647db834d89d20cde15e8080847b0cdc2578e6f1e4a3c84121823c866f3a2c78b84e901020b147e14085937210a46368aed010a38640fc813d14360242042c9b908121eec22388a51be6387c71284e7010a3882180ce17095e380a017c10d0b8e00bc0868f4b00820d32118c3d70f361dca086c10d04621eec22388ef061508c60178f3f021b043419b830113721fb421387bb088e08c47288e531c720a6630780dc84630cdc18089b9084e08c43dd8447021a026c02287ed091a0b5427d8299042e0ed41f484e9057a2de21f4ceab0b123c921dacf17143e037214ccfbd1fde0a6476d4301821a0cdc017848d04de3d447a9860f06023d5a19bc10d076a026c3dd84470ac226e419b80451daa3edc14b83e902ce032478c82bd09d2194480d43e9832606ac78c82bd09d232da04dc0cf01350cde1da89b90ac20434022840907ba123420d815e813715843dd80450636026c19b43db8fe2114c88643b5821a01140178f4b069b3ad42e78f56821b04341da834d1372109c7178e511cae139c0428e52876b00bc71d810d821a0d343dd8447005e0c2c27384e9030e1dfc4dc8427008e3d8c7f78f25210601ec712434d821a26e43dd84470616139c204847b069a11142eb8462869b00043ef848d1fa204b41dc410d805e00043f58811021a0ed47a5410d800220441a68a791ea2183c7a94009808e15843dd80cf001204321dac1db1ead0d3625086891ead063e0649082821b033c18d810d0b761aca086d10d063620cc0b740098ac2443418d8009021a05ba017c18f005d024e29f83d510f900be0498023005d0abe63187468127008c0c3878b1efa3a0404980031f0a146c8628db30fd63044228824303e61d1c4f1808707a229b47044237a0fe1fa4273862883330f5437b418f808a063a049c0010125065e781805b1c11063e0118db3012706fc7c4402f9f1236cc1074023805e0664163802304f2024c0a0c0410ab6101c31085e90bc20abc0cb82370ad9024e011802f03320b1c0a080410272063c7e4834d04f2010409c903d01aa31cc09783d11d6e1bdc0f98092869b38740fc83d50dee024e3bf8a751db1008e01781990126008a0cbc0410ab6101c31085d90bd2178415786eb0ad9024e16385e900820a1c0cb82631f6e01042ad8407088e32a4204828704c60b1c4528e1707c6024a108c7530ae9008e01781990282008c09c818f1f91008e020834d042207e41ea8f1d0046111c2018409076a1f5c6838ed88047008c76c4211869a3c7470e82c7027208441f184470eae07cc7f3839d858a13bc3fb434d858e010438e8e1d069a) (ReplayFast.packedGroup 6 0xc34012804b8f72226a00bc04b002e3a3401c8023000a140405f80f11d222f5c2568e63052e15fc6f98aed1cde0af4389849c81e338bc748840f033e2f5a05fc4851cc5012e0a280178072005c76a8297032d005e05f803900460014280801700961a440c387ad02f60a5c078417b80021fac0bd87c909b62e6c76c40f180021a9c1c18843050205dc0fa82bb0656086c3cf830c802f008c0028501017e00e40c782970d2236146c480171faa2e6c26d80f103e2386a078caed066e3c6a00bc297096a03c43bf87ad14ea077c0fb81f5002d063e0118ed681e31e1483f83b9076e12540c78496802f406c14082bb002d02fe0118005017e008c002850101e200e414b8195030e1dfc03d8197821e3f4203dc40f03be057c10b84ad096a2f5c03d419583a200e20c7c5990ae2140c23780fc82f7112c2368001048a19ec3fe83b1038502fe7258e4d017e393c0b1c5171ca502fe65c8cbd0d22123433d8245031211b427283d304a602fc28480010ffa112c33d83d307e21664247856f0a82364485d40f19c6a008c76b8023000a140400087fd089619ec10984db1736036676a8edb1db204b4236408b850a1b2c36882b6807300e404580b9a00219f2045c0230092001401185010fe2443418d806180c20bbc2ac8a7a80c31b2c53d404982ae19f201cc023000a140401c8fb90abe20d43f8910d06361ac417782b70da2080a01cc0231d1e008c7dc80231faa008c0028501221a0ae47ec817b09ce3f72002c18f0092022c06680d9000a018474a40058a861d3c0028691048a02e41e88f21057a065464e80f103e607e409080391c410366069848d1d163efc6d987fd0fd60e7c30b81630fca2a2a05cc51b218a00043fe818710961e2c121844d0c2e15dc2b28f33047a022404386490c9a07d406c8471112e1c6c42a80b904261afa0c7c0230092022c74780cd01a612341168bf3073e401a045c0490046063c04581971d21044e2248112831f022c747412987ca2e1a045c0010fd61ff40458129031e3f247b287e4831f3f8c0b1c2450cf6140c225851b218a00043fe818710960722094c24507a2112c00087fd0fd605e429c81630252096c1f884090b8a12b40c7408b9faa022c06580010fd61ff40ed81a304b614e40d081291e75068e0658fe30a860e7c30b81a31e71076e00088110fd6032c13c825502f209640ed8fd9073e3b3a12ccbe1073e404212acf35073e405a11ec44d0c2e0fca11dc3d500021a043ef84db175e1a620aec1f9030e05720a2c0231d1d01260248023030e1ce42414141917a2ed2027c04f094d04ee7e18bb51e2d01260248141004605142a19023047a112c33d850709b6185c25384ad027637e40fc8bb71ded0516024814100460964287867b0ec6136c2558529028a36cc3fe844b0cf6136c255852907e2102428386130c2e061c3bf85432046095416381f908ba221c45481ef04760854149833105720b6c870828d201e18d431b85f90d4a3142163c5070c2e388212cc049004609642bb8fd884b3008c70d423d83f638ac2bb823c83f7150c8118f33047901260fd804904b2050209dc1870efe150c399850f20b61d2414b8a7501ca210c140813b03d6022214cc2970e69096622585070c2e046e76e811b1fe908b6116839f047b406408d8eea845b3abc08d8f3683f701240e8c023022f3b5c08d8fdc8093050401180491f72112c80085068093050401181170272012411681d080931c1457f832f21060b442198048822f050408b81fb045b112c283867b0c2e40142778ff483f7008c0e8cf1b073e3f6208bc139028223f408b81d11f99045e00681390046050447e81fb0896141c33d84db022e097436183fb02ad07ee09c814111fa07440118fd883a311441858af309b60ae44cc41a1889633220a0c14103423a420e4c2430c2e12fc3a68649010e102c206853508e5071628984828343008c0a081a11fa9068e121844b205a408c2f287c918ce41c20d0cdb3109a19ec2258fe71eca3f8c1218c6715e505060a080231d1e065e29c84871d31060e273848706161a0438c86fd0a6614ac23485090eb9050601180010ffa1fac0a0844b04b6091429c816307e2060c2e2418f877a40520c1c3b1095a10241e883bd1fa105060a0808b8306061c3d681391f72022c2358fdc82c714e435a41418282058c02580010ffa02fc0c1867b0896091429c84e5038a40841f88d990b8a11bc1294183830e3f5c10c8fd88283058c30d804b00021ff405f81410cf6112c122853909ca40841e883f1171a171423783b11b02094a0b1c16300021ff43f581830896096c0e28fee83073f5c72682170d4e0a4c14682b915e63f620b1c0010ffa050422582450a7204a481083d107e210242e284ad07620ef47e6414180022044073810c825715e476b410d9fb63f741008ed681cf005425686891fb902660c48fe081173ee47ee86671fb5020630b84d880f704b47f0402f802a058c01740618c2e29e201bc217082e40fc76b402f9b361b2c19683110459008e017803706b2008c0564037804602b401b802f004629dc1434037806e008c017855b0a5e1d0c030818300b23e1c2548e3f1d7e12b45784061804602b4011802f0b663df202cc55b000e32a42038353084a128c0e483c0806f008c017855b015a12ac2548f7b0a2a00dc1a9857c806f))))) (q (q (q (ReplayFast.packedGroup 6 0x1e22121c29b093a0afc7c4423f896e34a2007c00f047e088e7b48f3f1f123e0401184e703023e2a05ac4590aad003e7c2823f00123e241028009019e3da475f8f8b1f021b7427381b91f0e090474087811c12003c0e38f02801f003c15c868310d221ac3f4871504460f3a007c00f0356033c05a8029022a0a945e3424188a2090c30f423f8cfa09dc102423d88a20e5a118c451179108b6003826f0bbd086e213899a842f12d43644211884e0ba406d83c2840b3e2c30a8f8483f714ec42440dd890641fc274862501b907de2148367203d07d637b848282ff14bc340904d02fd07c630c8e2683c312d418482e683bf12d483641db8c263ef20eac7af0d15074630b8fa4839307341ba41c7858a0cf20e1cb9b0abe2f5c3e086cf01e1069610281e48347124c7de41a19736157c0fe419f9dae0a6c7ed419798623ba20cac05919fd063e2ae80470745024612186150121062630a8e9a83070a5c1b6417d852233bc0b4415d878e0f7c12841598c263f2a0a9c2bf04fd05167e581251fa5027604e83b68277043c5bb8bb6826b18647e9412b8c2e18647fb41298c323ff208dc001049d045e149822e822718647e241018c323eaa073c4c30669036e261835e81b3033417140bf884e1b5205dc4270269026e1ba80da80c3175c0304099870a288a044c41f0785021e2c881e080fb109c31b4079884a0e2a004c09b001100160ea800480cb12dc14e405f85c2017a030c58702a6238200bc0170da5012e3f3902d0ea2071a01cc0151fb500be03288730e5d009605d897c802f1fa43fd807c800b012c03c80051b661fac3fe807d023500160118005002e01e40258061004a140413c80d1005e3f2472780390131009601281870f5a36cc3f58087057a022443c8c9d03ee07d405f8d811daa3f3414b8617089212fc442824104fa18bc3a3846f0b32138c182852c817f061c3d684d704f20a6476e8edf097e02fc2068eda810f2d1c5d08cdd030620bc14b8449097e0334701840f010e38e2030c04b00f2005c011817901ce140406480611e3102e630b8fcc809701e405c801700f2012c0698158817f03443658015028a127c2fc89231b3619c41b78b908113150c8168fe301ee3f9a03ec449179e1f8c1e5404b802e01e4025807d011202fc6dd8016817f13a434088650d09022657c80010ffa044c79080cb1f7d01f600b807900fa05e42648fcc809701e4273804b061501f60bc818c80f3005c044807d00463f5406680791dad01f605f8023002e022403e8b1d0251022600b802301123aea063c1230421022604480170046386c0fc8ed71f723f74065843b1e3502260448945095a008c0ad8fdc8113008c03e801680f30a6478d4061906e19f200bc061000a005c0118043207604ac03c8139008640ec044867d1152185c1ca40898d2202247124061802e0014021903b018e061c000878b0fd601840fc815d08ba07bc11c82b90ee204ea030ce170fe2443418d8061148a34e2063c0231c360f6c7dc40999c3a3b6414b88a880f712046fb40399f763b6414b807b025a0262017c02f1f763f2476c8297007100be00281011b66143c40881770e9200bc7e580d9025a0a5c24a88d301c6136c78c8121018d04060178fb6810f0e0c0c4874680f71a9c2ee815e809712641f78d388073061c3bf807a805f103c01c815e802f00bc0118501002e012c011800502023ee476b8297010e22a470d40878026251404384ad0996045a025c0230a02005c002802f02fa145c76e804b128a40f41fc84ad1ca62b3c7f9417d9dae05f40ae8e1a82fb004c4a2808707f212b408bcacf1fb500be0178017004600de7e385171f9900be00b8037005e040628b811b1f7d00be01b80170a2e08ec7108017006e008c28081010a2e3fac002903d0a2e00bc7298ff311923b7201bc023006e045a095ce1b1fba2c740be4117822e3ee201bc02302ba386c297872b002e008c2808005207a04ac72680371fad04ae002903d004600bc726812b1fb500be00087df005e00540a28551098a126c32b82d2831307cc23341839eca29e200bc023002e05ee7ea8159830e3d942414145802a1b2c25684110c6103c635581590d61039e6d987fd02261cbc25680e7002a3f346d987fd02261cbc2428ef481cf36cc3fe811302ee404c2428ef2810f393481e8e1a802f005c01185010a72121c6d987fd02263fd2025c15d1c4100e60c484b50881005e0118501002e0014011850100f23f746c48797040236cc7ed881101ce060c7eb40179dae00043fe81131db9001601c8023000a140400b804b01e203440c3878b010e30547f14087819233da025c023000a140400b804b02f203240438ed505323c62078c0d11589021e0118005010d012e06480cf1f723c5c274867a802f005c01cc0390046001474c8739057e1a4482e83ab0e6e127438a81f5052a40741aa830d004a338c0254089857e061c087878b0f5a0a545db901d20d207d433e8355061a185c12487a30f79005e01180050a0200e400b8087011202fc33d84db17363f9a05fc0231fb9022613c81fb030e19ec3c584db173613da043c3af017e0d347ee844b048a061c33d85430f1613742728733010e090c7fa408788ba407404480870576069423b8230817f139c19382bf0d221e2c3d68869176e40745c390690d0607d411f82950dde) (ReplayFast.packedGroup 6 0x5a619b867c8263005c21c838318b903ee35982eb02d1005e09880fb03a6086c7df80171f71074e09880fb1f76083c7e1413181f6047e01c8fb681f700e407d8131023d065672784431cad04c6000843910220bc400a84ad15c20b7c7f3825f0456125c1818529157a248c14986e703fd047e21c8fd081f703ec21c8e568217109c0ee40fb807203ec1cf821b057503ee1cf80010cfa10e43f588111fce3b847fe812903f603ec7ab40398072385c04bc1870f161eb45b98e248073047c08580391c92025c726813104c20fac4664039823e042c33e819507aa000446682610fbe0fac20b83b71dae3f5c25684bd007106561ea8195055d025e1ea8097119905260f8867c823f047c15d4131875609f438a87af019a306c71c411f823e1cfc33e411f821604c411d410b821605e408f4131800e0aba085c10b023f3eec21c8fe68217042c08f8df7096a056c712411f87aa085c71a83af0002074c3ef841708820eda085c1311c9e3b647f48fbb1c3a0f540a48f4f02e6061c184810b119a1a043d687ab10920a0c0c9844709b63c74294853d05723f5408f8003080d05260a483411e0d052670e81491faa20bc7f14149867a3872098c1311da6385c25a83d503b104c6098867d029207c40008261119a20441f582b31dad052625781e11bee3ad47718eab0a1e0cac0a44131826212d433e834103e20f5436441319c6a3b8c098861906823b5a098cdf7067a04c476b43dd87aa085a0f0c21707aa389c0f08dea856712d46ba82b31e9a14dc7ac41e183c238121a0c04707ba0d041578e1c868312d41a043dd855e37da1a0cdb3076507660ec8fc2803f12bc78f8eab1e4e38e425a801e863f070c74641bb808e157418f8341037500ce0f28d0f083a00ca1edc1351f8d0f661c38fff011e3c6a08cc37102310f5e627878a80bb3f4478c8fd300ba3f321e5cffb0c223fb2176c27b1fb904c62078130811f0f2c322806917d2023c17643d39f6e3f3474687611fa10f3e7e384491f9900de01b827d1c42145c70d43cd843e07921e5cbe905da231431043c582f23c7218ccfcd1f923f2c18c8f1887773fbc7ee84811c4907561dd8fd4837f07540df43bd852614c21ddcfc91fc2120470e43079c9a184c72842e58eee3c92147c225051d0ace61e88eb1fbd07ae3c587ad1835024631380910f1a07cc0f381e5052608541834035819e00d2012c00b0049036617280d8832f43340cb41ab819206aa0dac00b14b501862f1806081071e2c4f0405d89d60aca01ac31b00b900866d988111811007e3088436803b136c15c852f0e46146c86280ab003a0f14010801f03d6048401a8082803b0ae42978723015606d43a081eb03261c2c00e43b5807e10b418743a387aa38921cfc67d073b3f3430a8fd2872f0a747a943958cfa083c1c1438b9ffe3c6a094c1291fb90e1e79386111e3d0e168028f1a87073fbc3078ff483e307c470d433b9c9a185c729424d9f9618447e9418983123a520cac24d0d0105660ac8fc681cf131c2ad81950676039a107c001041d076e0ed8fb884d700043a3881104d50d9e8008fb886c30d4c7dd435f944219f21a9c00110221fac457842707a20d4c1e1435585a619f21a9c4ad092e14a463083fe869b011c2ef433d808e07d219bcfc50c223ef20e1c44b038505b6001816c81f7011c07d43359ffa18447f743339cb21854729433187aa1db461b8447081223fa04bc681088e136c04b424d800e0932195c003055d0c9e22889e28633183c06e41498ec6416c0a443138996407a188c3410be508e62148c36829341ec184853b1a7a0a0c11c8148861b109c4dc4305808a3ee20d5c1ab02c90c067788f20856f0adc7df42ef9ffa18547fa42e99ff618547f942e7854a19f2171c32f06a10a9622f82a485c329ec14542db81723f1a16cc69305b23f6a032c52900c908ae00a86cb0456097a16cc4b71dad0b4e4ba8fe2855f0f54157826085a3387c3078e20858f3c4c33e42bb825619f2089c1131f710ade30a8fc4825704ac77e40f989de1ec443d80f8854b37547f5429d8c2a3d6214cc2250c690a566a188e085031c9c2cb8058822b1be408a427787aa103c4504249819a094a120c43307b1070e282867a815b03442ae876d1b42118c2da84aa80a717642da85bd00a5003e0e1800f1f0a033478180ad1efe11243d88f88838709047c241a18342070a120c00f04ee09043938cff04923a0213ec3d5047b118481683cd17660272097c365098a04bc278868d0a4d04fe799813f047909de102867c83fb12ac25481fd01e216343e0425b91c234441e3425987aa05fa12ac55d095212ac28a84fd0b6a1db20fac3d503e9094e02290448493136c127400f9f0209240078f7d090a3afa124cf7f0cfa0924102424f88a20c2a124c0231ed1090e3dd89b9088e1024452400f801e3e120e3c4ef038d090628b8f7e84730ae439d41b5815630fc2a1400f801e06d47bf40db884e31ec06d85db01cd07ee18481fa8447139c31d400f801e3dec7b48023040a3afc1218f870492088c0078f7b1ed23e1401182051d7e3e2c1218f8704923e0411c8f8880970af443784e9009508e615f84e7048218ec740886910d61fcc3f487530e2a0fd41e7901d0aea111c11c83a91e05092601184cb203e38fc1248f3f1a5e21242948db30fd60b62124c0d10aba)) (q (ReplayFast.packedGroup 6 0xda419182b9067e078c0f740319c4209647e640118002143c3ef87490021006e0698e4b1daa3864287818702e61d243c580df01ca12b447082510a52136c42486810592006c5964011991a28146f5400d81a6003401f801106960d0c11784c3054e0a8c0188125012a0c540b78553067213340a14031845e0a8c15380d30696130c1a180310242049c10f81e504e605b2018c22f05460a9c3b4824102d20b8a008c783001a00c4069801115da06442a9838106ca097401d403186362f5c2af8b9b0dbe1bcc1944011801a00443f683b5024206c2008c0d30f06003401881910aa60e0406b81f3011e00441ec81f107b602940944031801a1e0c06981910aba154c1d38381002300340aa801100620a9c1174031801a00fc0d8809501d20c5454682b906e20422006c00d016e00340fb817100570e9c69c400d81a60034015903d00b6034c04783591a720f642b98a6f0ac60cd2015c00d0056092402080d300d21e0c11782a7033606c41c982cd0b2a02cc37d84f309e20bec134899d00e212242df402b801a1e0c04780d306b2064401580d300d20044020808f06b21e0c11782a7033600c403a8409054a07d46fb82ad1c4500c611780d306b21bec0338031013100ae76a8fd11c323c640638144801b00dc3c1806d001a035c625822904120a9c092819b00ee00aa006c03700da1c4400680d3207a028c0bf83d1041a1d2c5fd40a39f8e056418f406d806e01b4050c20d01ad01b63c181b70329013e1d3867c806f034c01b8b830f0601b406b8229034e0284088807711fa049c13a82730c6a1f5421e84350006238c0e684f1009d028603680d7034e07cc01b822901a62e0c3c181910a86408c0f782b905220c5c060812704ea18ca036c0d3006e2e0c03681b100ef034c1668317052101b63c180d3006e2e0c0cd81910a8e15441c085e906ca028c21f80a100da079406280768143034c5c1819b007a01d4036c22f16f61bec30640378f0605740ca84f309e200dc06b8c4b04520bcc0d382a7026e066c0d480770c4601b201bc3a701a600da033c54f0082034c034835903ca019c2f880c30141019e02080ef080500ee01f8531041a2fec151803b043e019c074402b81a640f447e815d032a13cc27882cd00560bcc03b41b78f06080c0698b8303620c5c53d8a8c836308bc15187688337376414a4195832215a40ae419191c21bcc12d41098bd21cdc0f981e500ce04220b8c22f05460a9c069834b09861e0c3b480b704820c5c1c481cd0d6105b60aa826700220d4427981b68243055418a8121002105a604a80d3062a154c8854125824e087c0d24121859a2a32088c03d208d007e00b801f01cf04441068bfb0a620f844a28345046619ac138401f8242007c00b8d3902d2039c2ad8777030e1e2c3d68b73024a0e0a073c1870f161eb45b985310526039a0b4c017030e1e2c3d68b730a1e1d2409dc53105263f9c7e88f571dc2077c72b41259e4a03340fe4033841a2fec2988d0f0066107417c8522824334e40c3878b0f5a2dcc08fcfdd0c2e3fd2073cf5706da3ff201cce4f1faa14947f1401f802e19f401c801f0eee011c085850b11b1007e00b80390cfa039c075850b008e007c4dc87bb0ac211ec22285d70b26047c2f9818703d6016208fc50b008e1e0408f8058803f093400f82c2823f0c6425782d281cf005c01c850b008e039c0e080d10aba30dc61c81bb0856059c1c781910621039e28580471b66061c0f58f191d5606c478e4097873a05e47894059878a3c6201cc67d02ae00e40888016807319f40ab867d030e1e2c3d68b73007206840944039802e19f402c81870f5a1e2c5b9850f0e9207ac6d98811041a2fec29883850526032455e83031dc23f9c01c8fd080b3005c33e85310526016439a838480b303246e940399aea12d429480e301ca04840b8816d0469005e00b8e17002e025a00ec0590792039a00bc017024a007401c811f01ce0d7c13781fa823f00e400e8fb902623efa01cc11f003b005c092803903ba05a40cd80e703c20654000818710221e2c3d6813b1dc20b947f38e99107200744ab40e781b60164073851083f7109c41083c309a60d8c2f190eb13dd066e01c8017024a07740cd816883c33fe42218fe483370a043bb852f030e1d0c3c5813b1ff23b847928e571fce0a6c3f684b720da3d5a0b4c19b0eee061c3c587ad027625cc7ee8f251cae05a474c4131889204c425f419b8072005c0ee81870f1604ec0f08ff91dc2061c3c5813b1fba061c14d878b027614bc3a1800110221ddc7928f571cae066c8368fe7095a1e9a0f0c1870f1604ec3f682e483bb061c3d68ed51f9e20e415f8fd082d3007433d4125807204947db811302d20f9c08588af060a0f447df81611d15044e089867c83a71844374823e824b005c000852f030e1fac3a187ad0576074c3bb81251ff63c9c7718e591fee20e414d81dd03c23a6a0eec2490fda3fa456e8f58824b1ddc0c387ad00021fac0ee8125045608ec71a8eab1dba07ec731423b830e1eb441c829b06da08ec457834d07a239d47a984511bbd08ee00087eb1fd63a4c72881e11e3d08ae022810b1db63c7c14d825306da2e8a0eec0010fd63c8c7f98edf1caa077474b81fb95e6078600e82fc83bb3c8c12987ed16a207ec7aa41d380720e7a098c4090e3d005e00b813106bd) (ReplayFast.packedGroup 6 0x3f3c7a58ed51c963f3428781730e9241ec0708957018a03b45798e8c80430174008801900ea006c0048035001a106c7278f4f1db23c74463829303ce07cc0a08fe6803300d402e802f001a106c01081790022057c204866d0a5200641ba8225053217f40f2402f8042003470e8ed91fca36cc3ef8a04804300d4008805d0036002400682790072106c70c8fcf1e963b5472580210a1e05cc46385290e9203841498123031a3c641ba828d005e0ae411281e3005900e601a800d1f9100ce0bc8b83006e01dc1ba402f8196015200dc01100e2028402e801100e201d401a800d083609e401780cf00b2150c000852f205a20443a1813b1786006a017c05d002201c401a800d0836019c5c1803706ea14a4019802f0cda00e2017cfc91f8e0b6c017407580ce032c0368b83006d00ce0338bfb044a01b4110820d01ae14c4067910d0066037c14280030c5625f411a84f90b5901c601a805d0022003403a8c4b01ae0a4c15382a303e601c420d8207051e0c5c03e809502f202cc04d82910a520fb41424095812a3f1a03ec0cf221a026c15c852907ae07ba038c075006a003420d8fe5001a38747e48ed90022312c15182a7052601740388f1d00da0a3a03ac035001a106c03a807d021a1cbc258867c80fb0174006803500ea106c88687f106360a141a780fb00ef14a433640759faa3f8c7e48e4f04ee387202ac2a3016100d602e8011001a00d4213822d0146006487586cf06ea089403e4035806a043410781311fe900d6006817a80670c6c5c184910086037a00cc2a306f60a32008c05d003200d400882a90a6200cc006804d1aca032c02c817903e6030a008c2a901e607a40f38011146e0b8201ac035001a106c019867d02b60e0a01ac395006700341aa402f9fa23d2c1e788248033017400c82a903d2079c02a81f300ee087c18b80dc80373f547f18fe701ee2c4a00cc05d001a055c019801b0836120c83f802f0a620a9c01a80190d2630f47ee402f8066006c006841b02ae120c83f8785005e3f7476b8de11fb500be01787f500e900be7e8814f1f99006e019805d02ae003400d8019005e0b647ee402f82ae00ba00ccf571eaa3ad400c81b88067055c00682791db23f547f28fe11fc63f9c31c90370906413484a87e915963f240e280f708923a4478e8b1304261ea47274025841a0094005803281bf2e0c88687f106360ddc151837305ad006e00d803481bb160c6504035a21a0c6c5d68034812b1cbc7a54077972a09b41c78603051501b618b82cd0f990176036880d012a0374036807700b90376036800d04f23b647f48e1d1fce3f8c0e38b130099017600682bb00da031c70c8fc91daa3f4c15482791f9a01747e88045046e071c434818d04460ae458740c7845a013204ac06d05520eb415d800d012a01a46b281e9019607cc0ce860b11d2016406181791db23fa47f18e1d038e3f9a061cfc91daa386421d8fd080bb3f34746813d15e619a402e409d896a1a4c1d1809c812b01b415481e7002207a41058ca1172a0e3c301406d80da0aec04782e680db01b406182bb001a0b9c04a841b018e34e41ce83331b660ecc023839701a70ef446340c780da19f41ce83dd0e7d03163c0817909d20632061c00d058d025604a810a81830104060867d079613041c340c180820e7406e8f188167388c2278ff8814b03d432e865e81470efc0b583c2812b011c04a4099835a0dda04ac42705be09bc1e183630ad627ba03bc179009901d634c8e1e80e332043a487db1409019e1518d1680ab0a8c10581e6802307a413681e6801b0034008801b00aa034c18d8bd70abe2e6c0a88d1f008605f2030c40f05590156008818f025634e200dc2a7061d0046006801100aa007400d851f1e99015600d8011045e0a4c069834b095a1e0c030807500aa3d52030c01b1e9a11e469c40559eb2019c7a8401b8022006c02a822f05460a9c069834b09860b7c0e4828e80ab0034008801b003a015476b81311db90156069834b095a08bc14988c7001a0074183867c8037006c3c18edf00360044069834b0f0608bc14984ad001a018200dc01101a60d2c3c1801b00ea01c402a4075817e17ec45740718022034c1a584ad045e0a4c0338edb01a60d2c256822f0526019c006870680cf1adc30882dc80c3231c72a4055845e0a4c069834b095a01540068e5880370044117829301a60d2c256800d0036396402ac8c71dc5006e02a801b1dad01560068011045e0a4c069834b095a231c10e867c8037186469c40118f0600447a5800d00363d347a98055053a19f200dc7831eaa3ad44168e3a80230184006801100ce1e0c02a8ed700363932033c00d0022019c00d806d9dc6051c76e4067866634e2030c00d0022034c0b1801b0a2e3b7200dc531041a2fec149801a80ab034c2ad8cff11c601840784037824e08940d2401b842a05cc287803b0a361d241e8872d00aa037a008c0111e960964702401180360034008803700ce0f54036803b0f063b7a01dc50f00761a02036c7831ca9019e3c18e2280771d2426d80308023006c006803704b237dc08b8010806f034c7258ed51f9a143c3a4851700623f1c26d8263049e3a32018c17304a20f1c256852901ca11d4424401b81a6006c7a58e0507aa0e5c11e401b8062006c0a382591c4d006e006801b030e0a4c3c58a230d3a))) (q (q (ReplayFast.packedGroup 6 0x23c510804107060a941ac855b019a101c46c844709ea07aa008c01904f6007400b80110032006c7708fe7003e05e402d809c8037006400e80170022171c0144019801a00447698fbb0042003400e8017203e23a425683d103b1004600c801b04f60064008801d002e006c7fa801f1d32114420085191c490046008801d002e006c189848d001a3f441e98e8d1f9a203c09f84db168e33fc7e9401b803a005c0068e8b1f7e1a7c2288fc3101e0e9478b8fc5019a0d6200cc02504f6006c012800d0022007400b801900523f9c00f81790f5100a600e801700823f240df8fd0804b0034008801d002e006c7698fbb003200867e180631f6d006e008801715c2007404783130a8a009400d827b003f3504792401b801a3b4c7db8f171c2e0f547e182c5029900665708029008203cc214901f11d20dac12084cf18be36fc12f8105016a06cc17a8321056a01cc08e80190232029a00cc2d501aa0df40468068802f003400f80110032003400b801b003a00841d7803d002a00ac2ad854b09a200bc290851d041a0d6a017c019002200f400a801d001a005c00d802b0ab600841d7854b09a2148428e85e90ac2035405780031f86041c7dd402b92460dbc6cd401b803600ba010c01d001a006401083611f6d00860068019003a004410d8fb68033003400f80350056003400b80e7007200645108fbb00c63f0a00cc00d003a005c5fd8215004200e4019800d1c923ef400c8f488067142c0688254804300340738016803b008476b80110066007411480d7006e0084019801d04522fec05b812b1daa3b7422485191bed00de2fe880a8067008476b80211db600cc01b80211daa05dc3d7807b0a620a4c5c38ee08067008476d8613006e00840198ed908863b82019c01d0022266c1e4802104820cbc066803709c209fc03583510fde132c1c684b900660a842da85b9013e398a01bc021006b00347694021803a00dc114803502a600847ee4037806a00840ab82ec806b00840068fb880430074008802100921b2c06b82290bfa18ca014cae1043e0f340f4820705110086010801d17f608a40274021803a0524014802102363a6c0f68fd28053007401b8035029201341d783d50902014425a804b10ae136c2ce8ff11e4e08a413f82b90e5e00a47ac405183aa08a40a98fe6809b007469c83a7016e0f6a01ac037003a00d4026805500a20f5412284811d2608a40a98e9880a307c402880cd038637ca02ac035009a1514028848100aa3c7c11481531e4901561ea82bd108a05341dd405183e23504701404d826a01342a280cd063d013670c8f1903d61d4c1fb8fd0806f00340894035816e0044019c99b0996021c0c583c0805f08946a38036803b003400f801c8033105c00c401d801a3ee4006801f001a00bc00e840f097e3efa017c039005e003400f8fb8805f04c4006801f1f7d00ae006801e803b0034724401b84120aaa00cc7dd207d0046008800d00363b4c00f808f0c0e006476c85c708361a4c7704019803600440068ed3003e023c3038041091a00647718035050d006600d800d1da63b7c008801f011e3b6c76e82190c0e010400c8ed5033237dc0158eb5061241747704019811e3b6c00c80911cc5006e008800d003a007c047804d0b8e006c20d802f1fda3f3c7f28ff30c1e0292017c02f00660b4c40f8179042e236402d83d505a100be14d8a1b005e3f2200dc011001a007400f808f009a171c020848d0ab60a1c2b68ca91b42101c06685bb0812111c23180511f9e229400d8e2280a3014425e80f5077223643c281ea80a3286c6a08b46809b0034008801d003e023c2e3804d0836014402a83cb014a3f9202ac01d0022003400f808f0b8e013402880330586085c060817907aa016c70f81d31c4d01467e98fcf1f96074c7e4404d8022003400e801f011e01341e583ab0e2a1ebc5b98ff8809b00740268011001a007c047829b0066043c19a404d8022003400f85c71f9e0e743bc80eb085d0076008800d003a023c1af401d801a3f040088017007a00747dd82011f85007672481c1003a3d247db84bd01a500f600682b70cf900e60068fb680670a6c01940198032407a015c041187202b200cc4c3047201e4214810505ea0c7405e837e802300440158019001a3ee411481531fb900ae00680191f72067c7ed8ed700563f1c0ab8033897a135464d866308461d0c02f80e2803300ac00c841b00663b542368ed8803300640158011091a00cc76a803901ae21140f98eab17421ea473180811db900e60cb8edb0916103424090951bee0144731903d006b35045d040338056004400680491896035c11482f705620d2433e86170c6e102405c8ff3097a32b200cc00d1f823b4c0158fb7097a004400c8e8b089625b470b820d01ae00ca00cc00d1f823b4c0158fb7002200f40198c4b01ae08a40f982f705620d1c00c806f1c2e02a450283d50e5100ce0068fc11da600ac7db84bd03b6068a017c77902ea13b418185290f1a1bb2015c011016e0122010ccbf0055006e10685311a1e03fc0da4019807a295a008c00d003e39247698fc11f72005c0738fb706ce0182006c00d00ba004400c82a90036031c77380070099006e15486cb0ce21fe4081831703ce0bfc0ff40198022006c047805d0036002401a8011001a09e400c806700ea008420d80331e32) (ReplayFast.packedGroup 5 0xdc00482b7031e3c4c1028047005200e41ce842706ae00b4011882b05d100e601b800900160adc794818f1e260f5410b802c801300640048f9a806f0054014812b06ce1fc488682cb011500d60e88f9e80670abc00540318126002a00ac03300520034005801502160abc7ce402b8016090c7ce4015806600ac014800d0192002c0098031006a08a405b8c4b01ae081c0e58037030a0a3c0d6806d02de0ac4294855f002a0cb47d084ad0812002c16d83d5053d00de0d58594806b00340188033005600a401a8221044e072c01b4035801a00c4015802903ca081c0e581e90066032401b8347035600d40b24037819202641474033801a011c0188691007e00a406481391d9200cc000852f10221d0c01b80391f422e1433684950f0e166419d82db023e11540af84df1ad2105420980fc8073157c0fe4037805200c40058015095a068416d811f089e3e82019c00d008e00c4014811f041e03647d0402b8056032401f837b0006347410a8043008e00347448f9f1c8a002c0558543048e1c94204840f07d63e743a083bf03260f4408a402b841600a4006802b02163b247ce800b0662166c7d0402b801a00ac018c1011f3d00ae005800d0052035c1d08013005600c4019803583263a247cf800b1c8a112c3a04033819200a406b839906ee0c6c18181e705262af41b340318752229c41f402b87420e443f6824a8053055c1528019181e3e8a013c3d5119a009c03f814a804736d4213806480330034011400b805200940958033005600a439f800b01d60e5a005c2ef00320c042b1800b031100661778019006a0ada00cc40106660034102801905d215e4016401988020ccc06682a5001a0814097802d0076143c1ae83d10e9207cc01884db09e6006201ac00d040a043c14b802c80330c2c160844707fe0d6c29482cf03ad002e022800b003100ce789812b005600cc0238045072e062400087eb05de139c11881811fed00ce01685cf05dd00b676e86151dc500ae095802b073a0a941a98f12805704ac152873f04220e72014ce111f4a185c3078f9f1f4600a40158f9c80533e9430b8f9f1e5200b47d0855b00523a24228816100660ec42d540299f42156c01440338ab6093c0af84db08121c8467f402f895a12cc00a8fa6805b05e424683af1f4a185c7cf860f1f463ca409687811d12114460f84e71f5100ae2138704803712b4259801a805301142a48c92804b001400b4021801a3afa00fc4051172100a00ec7bf0809006e00a8fb480330b140c3808301f1005e006800e802322a412b802c801b007400b8041011e00340088a2100320e0c0df82d280330074008800d002e)) (q (ReplayFast.packedGroup 4 0x3c002812a800700a400a801b084e0f0c1df80030bf602fa001c015003600a4004842707860efc00f80070006002c009825f00a60c9400e401f8052109c2f185db06f211f405f821b0acd007621083fe80370024003800b003600347ce8ec907aa12ec34084ad096a136c2538fa08037006c00a8f2880370024022800f0036002c29781f9004e1194731401b802a0e72004c01b002a00240148033073a109c641801f08fe178c04480bb0996007200dc0150016006c1ce83d5039e00540058023019a006c1ce8403080a015c223813312da13c45d74023802a006c04b8252803700a4124826e803300cc7ce4015803200a400a80070036036c2888085095a111c005896d1f39006e00c80290036109c45783c307a212b41358fa0803700647d08019002a0114744852f0a8641348168f9d0052002c19383d500360eda00ac39b0052042c00c80291f423e7401780308013008c00489b90052011c2b08da118da1eec06487ed02ce06bc2314009802a002c0048215037a3ca200ac015001d008e00a800f006a002c0048215037900260048023004a00d2011c12b001300540148047001e002464184271b6a0d5c31a854d08fe20840a140098012002c0158f29073a07e401183d51e26289c177402b80520064186802a80470cc40054009802a) (q (ReplayFast.packedGroup 2 0x647ce8045064e3a22004c0050052036c1328fa0800f3e7c002c009000a001c01640098042001e00b8003000e00141804007800e0014789800b03f210ec00282ee800f0024003800b03f20042004c00b03f20014001877b14ea0af43be905b1e4e0e2c0c180eb1df1001e00282b68007000c01a800d0006) (ReplayFast.packedGroup 1 0x67d00020f9c00280348003001c00280031e1a150c000902d102200240028f28801300140058fa50012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32625 : (runProg 6 (evenMask 217) (s32625,get4 s32625 0) p32625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h35 h50 h51 h52 h57 h66 h74 h85 h115 h116
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u119 := (R u116 (R u115 (R u113 Z2602 113) 115) 116)
  have u123 := (R u116 (R u115 (R u113 Z2603 113) 115) 116)
  have u83 := (R u116 (R u115 (R u113 Z2605 113) 115) 116)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s32625 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z3675,Z7690,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R Z1014 u52 52),Z5053,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1919 u97 97),Z5703,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u116 (R u115 Z2663 115) 116),Z6765,(R u116 (R u115 Z2663 115) 116),(R u116 (R u115 Z2663 115) 116)⟩⟩,⟨⟨Z320,Z3870,Z320,Z320⟩,⟨(R (R Z1279 u9 9) u57 57),Z5151,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2065 112),(R Z5964 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7083 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z544,Z4733,Z544,Z544⟩,⟨(R u96 Z1458 96),Z5271,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3318,(R Z7307 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z695,Z4866,Z695,Z695⟩,⟨(R u32 Z1630 32),Z5480,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2364 48),(R (R Z6455 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3496,(R (R Z7505 u21 21) u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3735,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1134,Z5071,Z1134,Z1134⟩,⟨Z1953,Z5752,Z1953,Z1953⟩,⟨Z2749,(R (R (R Z6825 u21 21) u85 85) u119 119),Z2749,Z2749⟩⟩,⟨⟨Z349,Z3985,Z349,Z349⟩,⟨Z1333,Z5183,Z1333,Z1333⟩,⟨Z2122,(R Z6024 u123 123),Z2122,Z2122⟩,⟨(R Z3130 u57 57),(R Z7150 u123 123),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z565,Z4754,Z565,Z565⟩,⟨Z1515,Z5304,Z1515,Z1515⟩,⟨(R u112 Z2281 112),Z6284,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3341,(R (R (R Z7339 u21 21) u85 85) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z741,Z4906,Z741,Z741⟩,⟨(R u96 Z1652 96),Z5537,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z6480 u21 21) u85 85) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3533,(R (R (R Z7571 u21 21) u83 83) u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3810,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1166,Z5100,Z1166,Z1166⟩,⟨Z1972,Z5815,Z1972,Z1972⟩,⟨Z2797,Z6956,Z2797,Z2797⟩⟩,⟨⟨Z401,Z4121,Z401,Z401⟩,⟨Z1376,Z5206,Z1376,Z1376⟩,⟨Z2162,Z6062,Z2162,Z2162⟩,⟨Z3179,(R Z7204 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z634,Z4778,Z634,Z634⟩,⟨(R u96 Z1548 96),Z5359,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,(R Z6344 u123 123),Z2318,Z2318⟩,⟨Z3399,(R (R (R Z7411 u21 21) u83 83) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4929,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5573,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2456 48),Z6566,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3596,(R (R Z7640 u21 21) u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z281,Z3848,Z281,Z281⟩,⟨(R u32 Z1216 32),Z5132,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2027 u119 119),Z5862,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2962,(R Z7038 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4501,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5246,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2193,(R (R Z6122 u21 21) u85 85),Z2193,Z2193⟩,⟨Z3234,(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),Z3234,Z3234⟩⟩,⟨⟨Z660,Z4816,Z660,Z660⟩,⟨(R u32 Z1580 32),Z5401,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,(R (R (R Z6403 u21 21) u83 83) u85 85),Z2341,Z2341⟩,⟨Z3445,(R Z7442 u123 123),Z3445,Z3445⟩⟩,⟨⟨Z920,Z5001,Z920,Z920⟩,⟨(R u116 Z1860 116),Z5652,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2477 112),(R Z6704 u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3642,(R (R Z7668 u21 21) u85 85),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3699,(R Z7710 u123 123),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1029,Z5059,Z1029,Z1029⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨(R u116 Z2673 116),(R (R Z6794 u21 21) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3876,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1286,Z5157,Z1286,Z1286⟩,⟨(R u112 Z2074 112),(R (R Z5981 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3077 u52 52),(R (R (R Z7095 u21 21) u83 83) u85 85),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z550,Z4737,Z550,Z550⟩,⟨Z1485,Z5277,Z1485,Z1485⟩,⟨(R u48 Z2253 48),(R Z6202 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3322,Z7317,Z3322,Z3322⟩⟩,⟨⟨(R Z718 u74 74),Z4876,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1639 32),Z5502,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2378 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3503,(R (R (R Z7510 u21 21) u85 85) u123 123),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z174,Z3759,Z174,Z174⟩,⟨Z1140,Z5078,Z1140,Z1140⟩,⟨Z1957,Z5770,Z1957,Z1957⟩,⟨Z2774,Z6832,Z2774,Z2774⟩⟩,⟨⟨Z353,Z4025,Z353,Z353⟩,⟨Z1342,Z5188,Z1342,Z1342⟩,⟨(R (R Z2134 u97 97) u121 121),Z6032,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3147,(R (R Z7175 u74 74) u83 83),Z3147,Z3147⟩⟩,⟨⟨Z588,Z4761,Z588,Z588⟩,⟨(R u32 Z1520 32),Z5309,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,(R Z6300 u83 83),Z2295,Z2295⟩,⟨Z3359,Z7343,Z3359,Z3359⟩⟩,⟨⟨Z749,Z4914,Z749,Z749⟩,⟨(R u96 Z1656 96),Z5547,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z6485 u21 21) u85 85) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3555,(R (R (R (R Z7576 u21 21) u83 83) u85 85) u123 123),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3823,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1172 u21 21),Z5107,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u35 Z1989 35),Z5830,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R Z2810 u51 51),(R (R Z6971 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u65 Z443 65),Z4221,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1385,Z5217,Z1385,Z1385⟩,⟨Z2168,Z6084,Z2168,Z2168⟩,⟨Z3184,(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4785,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5374,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,(R (R Z6353 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3417,(R (R Z7423 u21 21) u85 85),Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4940,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z5580,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u48 Z2461 48),(R Z6616 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3615,(R (R Z7645 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z288,Z3856,Z288,Z288⟩,⟨(R u96 Z1229 96),Z5137,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z5871,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2985,Z7053,Z2985,Z2985⟩⟩,⟨⟨Z518,Z4633,Z518,Z518⟩,⟨(R u32 Z1430 32),Z5253,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u35 Z2204 35),Z6138,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R Z3260 u123 123),(R Z7267 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z667,Z4822,Z667,Z667⟩,⟨(R u96 Z1599 96),Z5407,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2345,(R Z6419 u83 83),Z2345,Z2345⟩,⟨Z3454,(R (R (R Z7489 u21 21) u83 83) u85 85),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5017,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1873,Z5671,Z1873,Z1873⟩,⟨(R u112 Z2481 112),Z6715,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3649,(R (R Z7672 u21 21) u85 85),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u83 83) u99 99),Z3706,(R Z7744 u119 119),(R (R Z139 u83 83) u99 99)⟩,⟨(R u116 Z1035 116),Z5063,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1934,Z5730,Z1934,Z1934⟩,⟨(R u49 Z2686 49),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨(R (R Z1306 u81 81) u121 121),Z5168,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6002,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3105,(R (R Z7111 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z557,Z4743,Z557,Z557⟩,⟨Z1499,Z5285,Z1499,Z1499⟩,⟨(R u48 Z2260 48),(R Z6224 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3326,(R Z7325 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R Z723 u74 74),Z4887,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1644 96),Z5520,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),(R (R Z6467 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3509,(R Z7520 u123 123),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z187,Z3763,Z187,Z187⟩,⟨(R Z1144 u85 85),Z5083,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1962,Z5785,Z1962,Z1962⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6899 u123 123),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z366,Z4073,Z366,Z366⟩,⟨(R Z1356 u74 74),Z5196,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2141,Z6044,Z2141,Z2141⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7181 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4766,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1530 32),Z5330,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2306,Z6318,Z2306,Z2306⟩,⟨Z3380,Z7354,Z3380,Z3380⟩⟩,⟨⟨Z768,Z4919,Z768,Z768⟩,⟨Z1723,Z5559,Z1723,Z1723⟩,⟨(R u112 Z2430 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3564,(R Z7594 u83 83),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z263,Z3827,Z263,Z263⟩,⟨(R (R Z1198 u85 85) u119 119),Z5113,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u35 Z1996 35),Z5836,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2864,(R (R Z6977 u21 21) u85 85),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z450 65),Z4297,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1408 u83 83) u123 123),Z5225,(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R Z2184 u74 74),(R Z6102 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3193,(R (R (R Z7225 u74 74) u83 83) u123 123),Z3193,Z3193⟩⟩,⟨⟨Z650,Z4794,Z650,Z650⟩,⟨Z1572,Z5389,Z1572,Z1572⟩,⟨Z2333,Z6384,Z2333,Z2333⟩,⟨Z3427,(R (R Z7429 u21 21) u85 85),Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4957,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u48 Z2468 48),(R Z6646 u123 123),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3619,(R (R (R Z7650 u21 21) u85 85) u123 123),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3860,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1242 96),Z5142,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z5923,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7058,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4661,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5259,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,(R Z6154 u119 119),Z2219,Z2219⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7276 u74 74) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z671,Z4842,Z671,Z671⟩,⟨(R u96 Z1603 96),Z5422,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),(R (R Z6444 u83 83) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3462,(R Z7496 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5030,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5685,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2485 112),(R Z6735 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3654,(R (R Z7681 u21 21) u85 85),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3712,(R (R Z7813 u119 119) u123 123),Z160⟩,⟨Z1115,Z5067,Z1115,Z1115⟩,⟨Z1946,Z5744,Z1946,Z1946⟩,⟨(R u49 Z2698 49),(R (R Z6819 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z342,Z3885,Z342,Z342⟩,⟨Z1316,Z5177,Z1316,Z1316⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6016 u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3115,(R (R (R Z7116 u21 21) u85 85) u123 123),Z3115,Z3115⟩⟩,⟨⟨Z561,Z4747,Z561,Z561⟩,⟨Z1508,Z5294,Z1508,Z1508⟩,⟨(R u112 Z2274 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3333,(R (R Z7333 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z737,Z4900,Z737,Z737⟩,⟨(R u96 Z1648 96),Z5528,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),(R (R Z6475 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3515,(R Z7564 u123 123),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3769,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1148,Z5093,Z1148,Z1148⟩,⟨Z1968,Z5801,Z1968,Z1968⟩,⟨(R Z2786 u114 114),(R (R Z6920 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z379,Z4105,Z379,Z379⟩,⟨Z1360,Z5201,Z1360,Z1360⟩,⟨Z2151,(R (R Z6053 u21 21) u85 85),Z2151,Z2151⟩,⟨Z3165,(R Z7195 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z618,Z4773,Z618,Z618⟩,⟨(R u32 Z1534 32),Z5339,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z6332,Z2313,Z2313⟩,⟨Z3393,(R Z7381 u123 123),Z3393,Z3393⟩⟩,⟨⟨Z774,Z4923,Z774,Z774⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5564,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R Z6526 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3589,(R (R Z7635 u21 21) u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3831,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1203 32),Z5126,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2018,Z5852,Z2018,Z2018⟩,⟨(R Z2890 u119 119),(R (R Z6981 u21 21) u85 85),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z472,Z4417,Z472,Z472⟩,⟨(R (R Z1412 u83 83) u123 123),Z5233,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨(R Z2188 u74 74),Z6112,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3210,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z654,Z4799,Z654,Z654⟩,⟨(R u32 Z1576 32),Z5395,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,Z6398,Z2337,Z2337⟩,⟨Z3434,(R (R Z7433 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R Z904 u2 2),Z4992,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u116 Z1856 116),Z5603,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2473 112),(R Z6684 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3635,(R (R (R Z7663 u21 21) u85 85) u119 119),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z300,Z3864,Z300,Z300⟩,⟨Z1254,Z5146,Z1254,Z1254⟩,⟨(R u48 Z2050 48),Z5954,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3005,Z7074,Z3005,Z3005⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4685,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5265,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2238 u123 123),Z6168,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7295 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z679,Z4861,Z679,Z679⟩,⟨(R u96 Z1607 96),Z5448,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),(R (R Z6450 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3488,(R Z7500 u83 83),Z3488,Z3488⟩⟩,⟨⟨Z992,Z5043,Z992,Z992⟩,⟨Z1899,Z5691,Z1899,Z1899⟩,⟨(R u116 (R u115 Z2659 115) 116),(R (R Z6760 u74 74) u119 119),(R u116 (R u115 Z2659 115) 116),(R u116 (R u115 Z2659 115) 116)⟩,⟨Z3665,(R (R (R Z7685 u21 21) u85 85) u123 123),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R Z7693 u119 119),(R u65 Z24 65)⟩,⟨(R Z1015 u52 52),Z5056,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5704,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u116 (R u115 Z2664 115) 116),(R (R Z6767 u21 21) u85 85),(R u116 (R u115 Z2664 115) 116),(R u116 (R u115 Z2664 115) 116)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3873,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5152,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2067 112),Z5968,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7090,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z545,Z4734,Z545,Z545⟩,⟨Z1466,Z5272,Z1466,Z1466⟩,⟨(R u48 Z2247 48),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3319,(R (R Z7308 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z697,Z4868,Z697,Z697⟩,⟨(R u32 Z1633 32),Z5484,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2375 112),(R (R Z6456 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3498,(R (R Z7507 u21 21) u85 85),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3738,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1137,Z5072,Z1137,Z1137⟩,⟨Z1954,Z5760,Z1954,Z1954⟩,⟨Z2750,(R (R Z6826 u21 21) u85 85),Z2750,Z2750⟩⟩,⟨⟨Z350,Z3993,Z350,Z350⟩,⟨Z1335,Z5184,Z1335,Z1335⟩,⟨(R (R Z2130 u97 97) u121 121),Z6026,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z3131 u57 57),(R (R Z7168 u119 119) u123 123),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z567,Z4757,Z567,Z567⟩,⟨(R Z1516 u85 85),Z5305,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2286 112),(R Z6288 u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3351,(R (R Z7340 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z746,Z4909,Z746,Z746⟩,⟨(R u96 Z1653 96),Z5540,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),(R (R Z6481 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3536,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3813,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1167,Z5101,Z1167,Z1167⟩,⟨Z1974,Z5816,Z1974,Z1974⟩,⟨Z2802,(R Z6957 u123 123),Z2802,Z2802⟩⟩,⟨⟨Z403,Z4141,Z403,Z403⟩,⟨Z1377,Z5207,Z1377,Z1377⟩,⟨Z2164,Z6064,Z2164,Z2164⟩,⟨Z3180,(R Z7208 u74 74),Z3180,Z3180⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4779,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z5361,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,Z6348,Z2319,Z2319⟩,⟨Z3412,(R Z7415 u83 83),Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4932,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5574,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2457 48),Z6602,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3610,(R (R (R Z7641 u21 21) u85 85) u123 123),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z282,Z3852,Z282,Z282⟩,⟨(R u32 Z1218 32),Z5133,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2028 u99 99) u119 119),Z5865,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4509,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z5247,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u35 Z2198 35),(R (R Z6123 u21 21) u85 85),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3235,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z664,Z4817,Z664,Z664⟩,⟨(R u32 Z1581 32),Z5402,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2342,(R (R (R Z6404 u21 21) u83 83) u85 85),Z2342,Z2342⟩,⟨Z3446,(R Z7464 u119 119),Z3446,Z3446⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5007,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u116 Z1864 116),Z5658,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2478 112),Z6708,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3644,(R (R (R Z7669 u21 21) u85 85) u119 119),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3701,Z7711,(R u65 Z115 65)⟩,⟨(R u116 Z1030 116),Z5060,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1929,Z5720,Z1929,Z1929⟩,⟨(R u116 Z2674 116),Z6795,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z329,Z3877,Z329,Z329⟩,⟨(R (R Z1302 u81 81) u121 121),Z5160,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2076 112),(R (R Z5982 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3078 u52 52),(R (R Z7107 u21 21) u85 85),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z551,Z4739,Z551,Z551⟩,⟨(R Z1488 u21 21),Z5279,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2254 48),(R Z6208 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3323,(R Z7318 u123 123),Z3323,Z3323⟩⟩,⟨⟨(R Z719 u74 74),Z4881,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1640 32),Z5505,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2385 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3505,(R (R Z7511 u21 21) u85 85),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z184,Z3760,Z184,Z184⟩,⟨Z1141,Z5080,Z1141,Z1141⟩,⟨Z1958,Z5772,Z1958,Z1958⟩,⟨Z2775,(R Z6861 u123 123),Z2775,Z2775⟩⟩,⟨⟨Z354,Z4033,Z354,Z354⟩,⟨Z1348,Z5189,Z1348,Z1348⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6034 u74 74),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z7176 u21 21) u74 74) u85 85),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z590,Z4762,Z590,Z590⟩,⟨(R u32 Z1521 32),Z5311,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2302,(R (R Z6301 u21 21) u85 85),Z2302,Z2302⟩,⟨Z3372,Z7345,Z3372,Z3372⟩⟩,⟨⟨Z761,Z4915,Z761,Z761⟩,⟨(R u96 Z1657 96),Z5549,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6486 u21 21) u85 85) u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3559,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R (R Z1195 u83 83) u85 85),Z5108,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u35 Z1990 35),Z5831,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R Z2812 u51 51),(R (R Z6972 u21 21) u85 85),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R u65 Z446 65),Z4229,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z5221,Z1389,Z1389⟩,⟨Z2170,(R Z6094 u123 123),Z2170,Z2170⟩,⟨Z3189,(R (R Z7217 u74 74) u83 83),Z3189,Z3189⟩⟩,⟨⟨Z645,Z4789,Z645,Z645⟩,⟨(R u96 Z1559 96),Z5376,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2329,(R (R Z6354 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3420,(R (R Z7424 u21 21) u85 85),Z3420,Z3420⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4946,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5582,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2462 48),Z6618,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3616,(R (R Z7647 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z289,Z3857,Z289,Z289⟩,⟨(R u96 Z1235 96),Z5138,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z5872,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2988,Z7054,Z2988,Z2988⟩⟩,⟨⟨Z519,Z4645,Z519,Z519⟩,⟨(R u32 Z1431 32),Z5254,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,Z6142,Z2205,Z2205⟩,⟨(R (R Z3262 u119 119) u123 123),(R (R Z7268 u74 74) u119 119),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z668,Z4824,Z668,Z668⟩,⟨(R u96 Z1600 96),Z5413,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2346,(R Z6432 u83 83),Z2346,Z2346⟩,⟨Z3455,(R Z7490 u83 83),Z3455,Z3455⟩⟩,⟨⟨Z941,Z5019,Z941,Z941⟩,⟨Z1874,Z5679,Z1874,Z1874⟩,⟨(R u112 Z2482 112),(R (R Z6719 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3651,(R (R (R Z7678 u21 21) u85 85) u119 119),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3707,(R Z7759 u119 119),Z141⟩,⟨(R Z1036 u83 83),Z5064,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1937,Z5731,Z1937,Z1937⟩,⟨(R u49 Z2687 49),(R (R Z6814 u83 83) u119 119),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z335,Z3881,Z335,Z335⟩,⟨Z1307,Z5172,Z1307,Z1307⟩,⟨(R (R Z2105 u9 9) u33 33),Z6004,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3107,(R (R Z7113 u21 21) u85 85),Z3107,Z3107⟩⟩,⟨⟨Z558,Z4744,Z558,Z558⟩,⟨Z1502,Z5287,Z1502,Z1502⟩,⟨(R u48 Z2261 48),(R (R Z6226 u74 74) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3327,(R (R Z7328 u83 83) u119 119),Z3327,Z3327⟩⟩,⟨⟨Z724,Z4888,Z724,Z724⟩,⟨(R u96 Z1645 96),Z5522,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3510,(R Z7529 u123 123),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3764,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1145 u85 85),Z5086,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1963,Z5788,Z1963,Z1963⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6903 u74 74),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z374,Z4077,Z374,Z374⟩,⟨(R Z1357 u74 74),Z5197,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2144,Z6046,Z2144,Z2144⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7186 u74 74) u123 123),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z614 u74 74),Z4767,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),Z5332,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2308,Z6320,Z2308,Z2308⟩,⟨Z3384,Z7355,Z3384,Z3384⟩⟩,⟨⟨Z770,Z4920,Z770,Z770⟩,⟨(R (R Z1734 u2 2) u33 33),Z5560,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2431 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3566,(R Z7615 u83 83),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z267,Z3828,Z267,Z267⟩,⟨(R (R Z1199 u83 83) u119 119),Z5114,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z1997,Z5837,Z1997,Z1997⟩,⟨(R Z2865 u52 52),(R (R (R Z6978 u21 21) u85 85) u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u65 Z452 65),Z4389,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1409 u123 123),Z5227,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R Z2185 u74 74),Z6106,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3206,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z651,Z4795,Z651,Z651⟩,⟨(R u32 Z1573 32),Z5390,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,(R Z6388 u119 119),Z2334,Z2334⟩,⟨Z3428,(R (R (R Z7430 u21 21) u85 85) u119 119),Z3428,Z3428⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4971,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u35 Z1819 35),Z5587,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u48 Z2469 48),(R Z6648 u123 123),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3620,(R (R Z7651 u21 21) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3861,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1244 96),Z5143,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z5934,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7061,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4669,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5261,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,(R Z6156 u119 119),Z2228,Z2228⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7283 u74 74) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z676,Z4848,Z676,Z676⟩,⟨(R u96 Z1604 96),Z5427,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),(R Z6446 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3463,(R (R Z7497 u83 83) u119 119),Z3463,Z3463⟩⟩,⟨⟨Z989,Z5032,Z989,Z989⟩,⟨(R (R Z1894 u5 5) u33 33),Z5686,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2487 112),(R (R Z6736 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3656,(R (R (R Z7682 u21 21) u85 85) u119 119),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3713,Z161,Z161⟩,⟨(R Z1119 u21 21),Z5068,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1948,Z5745,Z1948,Z1948⟩,⟨Z2734,(R (R Z6821 u21 21) u85 85),Z2734,Z2734⟩⟩,⟨⟨Z344,Z3886,Z344,Z344⟩,⟨Z1317,Z5179,Z1317,Z1317⟩,⟨Z2110,Z6018,Z2110,Z2110⟩,⟨Z3120,(R (R Z7117 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨Z562,Z4749,Z562,Z562⟩,⟨Z1511,Z5297,Z1511,Z1511⟩,⟨(R u112 Z2275 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3335,(R (R Z7335 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z738,Z4902,Z738,Z738⟩,⟨(R u96 Z1649 96),Z5529,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),(R (R Z6476 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3527,(R (R (R Z7567 u21 21) u83 83) u85 85),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3771,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1154,Z5094,Z1154,Z1154⟩,⟨Z1969,Z5806,Z1969,Z1969⟩,⟨Z2789,(R (R Z6934 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨Z380,Z4109,Z380,Z380⟩,⟨Z1371,Z5202,Z1371,Z1371⟩,⟨Z2154,(R (R Z6054 u21 21) u85 85),Z2154,Z2154⟩,⟨Z3175,(R Z7201 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z621,Z4774,Z621,Z621⟩,⟨(R u32 Z1535 32),Z5353,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,(R Z6334 u119 119),Z2314,Z2314⟩,⟨Z3394,(R (R Z7393 u119 119) u123 123),Z3394,Z3394⟩⟩,⟨⟨Z775,Z4924,Z775,Z775⟩,⟨Z1749,Z5565,Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R Z6528 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3593,(R (R Z7636 u21 21) u85 85),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3832,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z5127,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2024 u99 99) u119 119),Z5858,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2946,Z6989,Z2946,Z2946⟩⟩,⟨⟨Z475,Z4445,Z475,Z475⟩,⟨(R u32 Z1414 32),Z5234,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,(R Z6118 u83 83),Z2189,Z2189⟩,⟨Z3211,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z657,Z4805,Z657,Z657⟩,⟨(R u32 Z1577 32),Z5396,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,Z6400,Z2338,Z2338⟩,⟨Z3437,Z7434,Z3437,Z3437⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4994,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1857,Z5624,Z1857,Z1857⟩,⟨(R u112 Z2474 112),Z6686,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3637,(R (R Z7664 u21 21) u85 85),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z308,Z3866,Z308,Z308⟩,⟨Z1255,Z5147,Z1255,Z1255⟩,⟨(R u112 Z2058 112),Z5956,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3006,Z7075,Z3006,Z3006⟩⟩,⟨⟨Z539,Z4689,Z539,Z539⟩,⟨(R u96 Z1452 96),Z5266,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z6172 u74 74),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7296,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z680,Z4862,Z680,Z680⟩,⟨(R u96 Z1608 96),Z5453,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),(R (R Z6452 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3489,(R (R Z7501 u21 21) u85 85),Z3489,Z3489⟩⟩,⟨⟨Z995,Z5045,Z995,Z995⟩,⟨Z1901,Z5692,Z1901,Z1901⟩,⟨(R u116 (R u115 Z2660 115) 116),(R Z6761 u74 74),(R u116 (R u115 Z2660 115) 116),(R u116 (R u115 Z2660 115) 116)⟩,⟨Z3668,(R (R Z7686 u21 21) u85 85),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3680,Z7705,(R u65 Z25 65)⟩,⟨Z1027,Z5057,Z1027,Z1027⟩,⟨(R (R Z1922 u97 97) u117 117),Z5706,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u116 Z2671 116),(R (R Z6781 u21 21) u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3874,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1281,Z5153,Z1281,Z1281⟩,⟨(R u112 Z2071 112),(R Z5978 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3052,(R Z7091 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z547,Z4735,Z547,Z547⟩,⟨Z1472,Z5273,Z1472,Z1472⟩,⟨(R u48 Z2248 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3320,Z7309,Z3320,Z3320⟩⟩,⟨⟨Z705,Z4870,Z705,Z705⟩,⟨(R u32 Z1636 32),Z5487,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2376 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3500,(R (R (R Z7508 u21 21) u85 85) u119 119),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z172,Z3756,Z172,Z172⟩,⟨Z1138,Z5076,Z1138,Z1138⟩,⟨Z1955,Z5764,Z1955,Z1955⟩,⟨Z2754,(R (R (R Z6827 u21 21) u85 85) u123 123),Z2754,Z2754⟩⟩,⟨⟨Z351,Z4009,Z351,Z351⟩,⟨Z1337,Z5185,Z1337,Z1337⟩,⟨(R Z2131 u97 97),Z6028,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3134,(R Z7173 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z568,Z4758,Z568,Z568⟩,⟨(R Z1517 u85 85),Z5306,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2287 112),Z6290,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,(R (R (R Z7341 u21 21) u85 85) u123 123),Z3352,Z3352⟩⟩,⟨⟨Z747,Z4910,Z747,Z747⟩,⟨(R u96 Z1654 96),Z5541,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),(R (R Z6482 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3540,(R (R (R (R Z7574 u21 21) u83 83) u85 85) u119 119),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3820,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,Z5104,Z1168,Z1168⟩,⟨Z1976,Z5817,Z1976,Z1976⟩,⟨Z2803,(R (R (R Z6959 u21 21) u83 83) u85 85),Z2803,Z2803⟩⟩,⟨⟨Z404,Z4197,Z404,Z404⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨Z2165,Z6076,Z2165,Z2165⟩,⟨Z3181,(R (R Z7211 u74 74) u119 119),Z3181,Z3181⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4783,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z5362,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,(R Z6350 u83 83),Z2326,Z2326⟩,⟨Z3413,(R (R Z7419 u83 83) u119 119),Z3413,Z3413⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4935,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u35 Z1770 35),Z5575,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u48 Z2458 48),Z6610,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3613,(R (R Z7642 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z283,Z3854,Z283,Z283⟩,⟨(R u32 Z1219 32),Z5134,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2029 u99 99) u119 119),Z5868,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7049 u74 74) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4529,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5248,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u35 Z2200 35),(R (R Z6124 u21 21) u85 85),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3236,(R (R Z7246 u74 74) u123 123),Z3236,Z3236⟩⟩,⟨⟨Z665,Z4818,Z665,Z665⟩,⟨(R u32 Z1582 32),Z5404,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,(R Z6412 u83 83),Z2343,Z2343⟩,⟨Z3451,(R Z7466 u123 123),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5014,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1866 u99 99),Z5666,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2479 112),(R Z6710 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3645,(R (R Z7670 u21 21) u85 85),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3703,(R Z7714 u119 119),(R u65 Z116 65)⟩,⟨(R u116 Z1031 116),Z5061,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1930,Z5724,Z1930,Z1930⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6799,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z332,Z3878,Z332,Z332⟩,⟨(R (R Z1304 u81 81) u121 121),Z5164,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2083,Z5988,Z2083,Z2083⟩,⟨(R u116 Z3092 116),(R (R Z7108 u21 21) u85 85),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z555,Z4741,Z555,Z555⟩,⟨(R Z1490 u21 21),Z5280,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2255 48),(R Z6214 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3324,(R (R (R Z7320 u21 21) u83 83) u85 85),Z3324,Z3324⟩⟩,⟨⟨(R Z720 u74 74),Z4883,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1642 32),Z5508,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3506,Z7512,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z185,Z3761,Z185,Z185⟩,⟨(R Z1142 u85 85),Z5081,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1959,Z5775,Z1959,Z1959⟩,⟨Z2776,(R Z6876 u123 123),Z2776,Z2776⟩⟩,⟨⟨Z356,Z4057,Z356,Z356⟩,⟨Z1351,Z5192,Z1351,Z1351⟩,⟨Z2136,(R Z6036 u74 74),Z2136,Z2136⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7177 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z591,Z4763,Z591,Z591⟩,⟨(R u32 Z1522 32),Z5312,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2304,(R (R Z6302 u21 21) u85 85),Z2304,Z2304⟩,⟨Z3375,Z7346,Z3375,Z3375⟩⟩,⟨⟨Z762,Z4916,Z762,Z762⟩,⟨(R u96 Z1658 96),Z5551,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z6488 u21 21) u85 85) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3560,(R Z7580 u83 83),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z261,Z3825,Z261,Z261⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5110,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1993,Z5833,Z1993,Z1993⟩,⟨(R Z2813 u51 51),(R (R Z6974 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u65 Z447 65),Z4241,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,Z5223,Z1398,Z1398⟩,⟨Z2176,Z6098,Z2176,Z2176⟩,⟨Z3191,(R (R Z7220 u74 74) u83 83),Z3191,Z3191⟩⟩,⟨⟨Z647,Z4791,Z647,Z647⟩,⟨(R u96 Z1560 96),Z5378,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2330,(R (R Z6355 u21 21) u85 85),Z2330,Z2330⟩,⟨Z3422,(R (R Z7426 u21 21) u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4948,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5583,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2465 48),(R Z6622 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3617,(R (R (R Z7648 u21 21) u85 85) u119 119),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z293,Z3858,Z293,Z293⟩,⟨(R u96 Z1238 96),Z5139,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z5879,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,(R Z7055 u83 83),Z2991,Z2991⟩⟩,⟨⟨Z522,Z4649,Z522,Z522⟩,⟨(R u32 Z1432 32),Z5257,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,Z6150,Z2208,Z2208⟩,⟨Z3264,(R Z7269 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z669,Z4837,Z669,Z669⟩,⟨(R u96 Z1601 96),Z5414,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2347,(R (R Z6436 u83 83) u119 119),Z2347,Z2347⟩,⟨Z3456,(R Z7491 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5023,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1879,Z5681,Z1879,Z1879⟩,⟨(R u112 Z2483 112),(R Z6729 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3652,(R (R Z7679 u21 21) u85 85),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3708,(R (R Z7764 u119 119) u123 123),Z158⟩,⟨Z1095,Z5065,Z1095,Z1095⟩,⟨Z1942,Z5733,Z1942,Z1942⟩,⟨(R u49 Z2692 49),(R (R Z6816 u83 83) u123 123),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z340,Z3882,Z340,Z340⟩,⟨Z1312,Z5173,Z1312,Z1312⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6012,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3108,(R (R (R Z7114 u21 21) u85 85) u119 119),Z3108,Z3108⟩⟩,⟨⟨Z559,Z4745,Z559,Z559⟩,⟨Z1504,Z5292,Z1504,Z1504⟩,⟨(R u112 Z2269 112),(R Z6230 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3328,(R (R Z7330 u83 83) u123 123),Z3328,Z3328⟩⟩,⟨⟨Z735,Z4892,Z735,Z735⟩,⟨(R u96 Z1646 96),Z5524,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),(R (R Z6473 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3512,(R Z7550 u123 123),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3765,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1146 u85 85),Z5087,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1966,Z5792,Z1966,Z1966⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R Z6905 u21 21) u74 74) u85 85),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z377,Z4081,Z377,Z377⟩,⟨(R Z1358 u74 74),Z5198,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2145,Z6048,Z2145,Z2145⟩,⟨Z3158,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z616,Z4768,Z616,Z616⟩,⟨(R u32 Z1532 32),Z5333,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2310,Z6324,Z2310,Z2310⟩,⟨Z3385,Z7370,Z3385,Z3385⟩⟩,⟨⟨Z771,Z4921,Z771,Z771⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5561,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z6516,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3572,(R (R Z7627 u83 83) u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3829,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5116,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2001,Z5848,Z2001,Z2001⟩,⟨(R Z2866 u52 52),(R (R Z6979 u21 21) u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z455 u74 74),Z4397,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1410 u83 83) u123 123),Z5228,(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨(R Z2186 u74 74),Z6108,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3207,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z652,Z4797,Z652,Z652⟩,⟨(R u32 Z1574 32),Z5391,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,(R Z6394 u123 123),Z2335,Z2335⟩,⟨Z3430,(R (R Z7431 u21 21) u85 85),Z3430,Z3430⟩⟩,⟨⟨Z883,Z4975,Z883,Z883⟩,⟨(R u35 Z1822 35),Z5593,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u48 Z2471 48),Z6680,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3632,(R (R Z7660 u21 21) u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3862,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1245 96),Z5144,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z5943,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7070 u21 21) u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z535 u9 9),Z4673,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1446 96),Z5263,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z6162 u123 123),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7287 u74 74) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z677,Z4854,Z677,Z677⟩,⟨(R u96 Z1605 96),Z5429,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),(R Z6448 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3465,(R Z7498 u83 83),Z3465,Z3465⟩⟩,⟨⟨Z990,Z5034,Z990,Z990⟩,⟨(R (R Z1896 u5 5) u33 33),Z5687,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2501 49),(R Z6748 u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3660,(R (R (R (R Z7683 u21 21) u85 85) u119 119) u123 123),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3715,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1121,Z5069,Z1121,Z1121⟩,⟨Z1950,Z5746,Z1950,Z1950⟩,⟨Z2736,(R (R Z6822 u21 21) u85 85),Z2736,Z2736⟩⟩,⟨⟨Z347,Z3973,Z347,Z347⟩,⟨Z1327,Z5181,Z1327,Z1327⟩,⟨Z2113,Z6020,Z2113,Z2113⟩,⟨Z3121,Z7118,Z3121,Z3121⟩⟩,⟨⟨Z563,Z4751,Z563,Z563⟩,⟨(R Z1513 u85 85),Z5302,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2279 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3337,(R (R Z7336 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z739,Z4903,Z739,Z739⟩,⟨(R u96 Z1650 96),Z5531,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z6477 u21 21) u85 85) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3528,(R (R (R Z7568 u21 21) u83 83) u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z5095,Z1155,Z1155⟩,⟨Z1970,Z5810,Z1970,Z1970⟩,⟨Z2795,Z6939,Z2795,Z2795⟩⟩,⟨⟨Z383,Z4113,Z383,Z383⟩,⟨Z1374,Z5203,Z1374,Z1374⟩,⟨Z2156,(R (R Z6055 u21 21) u85 85),Z2156,Z2156⟩,⟨Z3176,(R (R Z7202 u74 74) u83 83),Z3176,Z3176⟩⟩,⟨⟨Z622,Z4775,Z622,Z622⟩,⟨(R u96 Z1546 96),Z5356,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,(R Z6336 u119 119),Z2315,Z2315⟩,⟨Z3395,(R Z7398 u83 83),Z3395,Z3395⟩⟩,⟨⟨Z777,Z4926,Z777,Z777⟩,⟨(R (R Z1759 u97 97) u114 114),Z5568,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2436 112),Z6538,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3594,(R (R Z7638 u21 21) u85 85),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z276,Z3842,Z276,Z276⟩,⟨(R u32 Z1210 32),Z5130,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2025 u99 99),Z5859,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2958,(R (R Z7032 u119 119) u123 123),Z2958,Z2958⟩⟩,⟨⟨Z478,Z4485,Z478,Z478⟩,⟨(R u32 Z1418 32),Z5236,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u35 Z2191 35),(R Z6120 u83 83),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3222,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3222,Z3222⟩⟩,⟨⟨Z658,Z4807,Z658,Z658⟩,⟨(R u32 Z1578 32),Z5397,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,(R (R (R Z6401 u21 21) u83 83) u85 85),Z2339,Z2339⟩,⟨Z3439,Z7437,Z3439,Z3439⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4998,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u116 Z1858 116),Z5637,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2475 112),Z6688,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3639,(R (R (R Z7665 u21 21) u85 85) u123 123),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z309,Z3867,Z309,Z309⟩,⟨(R Z1275 u9 9),Z5149,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2061 112),Z5958,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3009,Z7077,Z3009,Z3009⟩⟩,⟨⟨Z541,Z4717,Z541,Z541⟩,⟨(R u96 Z1456 96),Z5267,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z6176 u74 74),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7300,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z688,Z4863,Z688,Z688⟩,⟨Z1624,Z5459,Z1624,Z1624⟩,⟨(R u48 Z2362 48),(R (R Z6453 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3493,(R (R Z7502 u21 21) u85 85),Z3493,Z3493⟩⟩,⟨⟨Z997,Z5049,Z997,Z997⟩,⟨Z1906,Z5697,Z1906,Z1906⟩,⟨(R u116 (R u115 Z2661 115) 116),(R (R Z6762 u74 74) u123 123),(R u116 (R u115 Z2661 115) 116),(R u116 (R u115 Z2661 115) 116)⟩,⟨Z3670,(R (R (R Z7687 u21 21) u85 85) u123 123),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3697,(R Z7708 u119 119),(R u65 Z28 65)⟩,⟨(R u116 Z1028 116),Z5058,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5707,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u116 Z2672 116),Z6782,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3875,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1283,Z5155,Z1283,Z1283⟩,⟨(R u112 Z2073 112),(R Z5980 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3075,(R Z7093 u123 123),Z3075,Z3075⟩⟩,⟨⟨Z548,Z4736,Z548,Z548⟩,⟨Z1479,Z5275,Z1479,Z1479⟩,⟨(R u48 Z2249 48),(R Z6196 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3321,Z7313,Z3321,Z3321⟩⟩,⟨⟨Z706,Z4875,Z706,Z706⟩,⟨(R u32 Z1638 32),Z5501,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2377 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3501,(R (R Z7509 u21 21) u85 85),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z173,Z3758,Z173,Z173⟩,⟨Z1139,Z5077,Z1139,Z1139⟩,⟨Z1956,Z5766,Z1956,Z1956⟩,⟨(R Z2759 u50 50),(R (R Z6828 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z352,Z4017,Z352,Z352⟩,⟨Z1338,Z5186,Z1338,Z1338⟩,⟨(R (R Z2133 u97 97) u121 121),Z6030,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3141,(R Z7174 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z579,Z4760,Z579,Z579⟩,⟨(R Z1518 u85 85),Z5308,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2292,(R Z6298 u83 83),Z2292,Z2292⟩,⟨Z3357,(R (R Z7342 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z748,Z4912,Z748,Z748⟩,⟨(R u96 Z1655 96),Z5543,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2409 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3553,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3821,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1169 u21 21),Z5106,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1977,Z5819,Z1977,Z1977⟩,⟨Z2807,(R (R Z6969 u83 83) u123 123),Z2807,Z2807⟩⟩,⟨⟨Z405,Z4205,Z405,Z405⟩,⟨Z1381,Z5213,Z1381,Z1381⟩,⟨Z2167,Z6082,Z2167,Z2167⟩,⟨Z3182,(R (R Z7213 u74 74) u123 123),Z3182,Z3182⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4784,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z5368,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,(R Z6352 u83 83),Z2327,Z2327⟩,⟨Z3415,(R (R Z7421 u83 83) u123 123),Z3415,Z3415⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4938,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5576,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u48 Z2460 48),(R Z6614 u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3614,(R (R Z7644 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z287,Z3855,Z287,Z287⟩,⟨(R u32 Z1221 32),Z5136,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,Z5870,Z2030,Z2030⟩,⟨Z2984,(R (R Z7051 u74 74) u123 123),Z2984,Z2984⟩⟩,⟨⟨Z512,Z4617,Z512,Z512⟩,⟨(R u32 Z1426 32),Z5251,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u35 Z2203 35),Z6130,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3253,(R Z7247 u74 74),Z3253,Z3253⟩⟩,⟨⟨Z666,Z4819,Z666,Z666⟩,⟨Z1598,Z5406,Z1598,Z1598⟩,⟨Z2344,(R Z6418 u83 83),Z2344,Z2344⟩,⟨Z3452,Z7469,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5015,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨(R u112 Z2480 112),(R Z6712 u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3647,(R (R (R Z7671 u21 21) u85 85) u123 123),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3704,(R Z7723 u119 119),(R u65 Z125 65)⟩,⟨(R u116 Z1034 116),Z5062,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1931,Z5727,Z1931,Z1931⟩,⟨(R u49 Z2682 49),(R Z6804 u123 123),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z333,Z3879,Z333,Z333⟩,⟨(R (R Z1305 u81 81) u121 121),Z5165,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2084,Z5998,Z2084,Z2084⟩,⟨(R Z3101 u123 123),(R (R Z7110 u21 21) u85 85),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z556,Z4742,Z556,Z556⟩,⟨Z1498,Z5284,Z1498,Z1498⟩,⟨(R u48 Z2259 48),(R Z6216 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3325,(R Z7324 u83 83),Z3325,Z3325⟩⟩,⟨⟨Z721,Z4885,Z721,Z721⟩,⟨(R u96 Z1643 96),Z5513,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3508,Z7515,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z186,Z3762,Z186,Z186⟩,⟨(R Z1143 u85 85),Z5082,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1960,Z5784,Z1960,Z1960⟩,⟨Z2780,(R (R Z6889 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨Z359,Z4065,Z359,Z359⟩,⟨(R Z1354 u74 74),Z5194,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2138,Z6040,Z2138,Z2138⟩,⟨(R Z3155 u117 117),(R Z7180 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z600,Z4764,Z600,Z600⟩,⟨(R u32 Z1523 32),Z5328,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2305,(R (R Z6304 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3378,(R Z7351 u123 123),Z3378,Z3378⟩⟩,⟨⟨Z763,Z4917,Z763,Z763⟩,⟨Z1712,Z5558,Z1712,Z1712⟩,⟨(R u112 Z2429 112),(R (R Z6489 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3561,(R Z7590 u83 83),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z262,Z3826,Z262,Z262⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5111,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u35 Z1994 35),Z5834,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨Z2840,(R (R Z6975 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z449 65),Z4249,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1407 u83 83),Z5224,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2179,Z6100,Z2179,Z2179⟩,⟨Z3192,(R (R Z7224 u74 74) u83 83),Z3192,Z3192⟩⟩,⟨⟨Z648,Z4793,Z648,Z648⟩,⟨(R u96 Z1561 96),Z5380,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2332,(R (R Z6356 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3424,(R (R Z7427 u21 21) u85 85),Z3424,Z3424⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4950,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5585,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2466 48),(R Z6640 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3618,(R (R Z7649 u21 21) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3859,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1241 96),Z5141,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),(R (R Z5907 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7056 u21 21) u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z531,Z4653,Z531,Z531⟩,⟨(R u96 Z1440 96),Z5258,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u35 Z2209 35),Z6152,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7270 u74 74) u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z670,Z4839,Z670,Z670⟩,⟨(R u96 Z1602 96),Z5417,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),(R Z6440 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3460,(R Z7494 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5028,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1885,Z5683,Z1885,Z1885⟩,⟨(R u112 Z2484 112),(R Z6731 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3653,(R (R (R Z7680 u21 21) u85 85) u123 123),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3710,(R Z7799 u119 119),Z159⟩,⟨Z1114,Z5066,Z1114,Z1114⟩,⟨Z1943,Z5743,Z1943,Z1943⟩,⟨(R u49 Z2693 49),(R (R Z6818 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z341,Z3884,Z341,Z341⟩,⟨Z1315,Z5174,Z1315,Z1315⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6014 u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3109,(R (R Z7115 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z560,Z4746,Z560,Z560⟩,⟨Z1505,Z5293,Z1505,Z1505⟩,⟨(R u112 Z2273 112),Z6240,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3331,(R (R Z7332 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z736,Z4899,Z736,Z736⟩,⟨(R u96 Z1647 96),Z5526,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2401,(R (R Z6474 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3514,(R (R Z7562 u119 119) u123 123),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3767,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1147,Z5091,Z1147,Z1147⟩,⟨Z1967,Z5794,Z1967,Z1967⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z6914 u74 74),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z378,Z4097,Z378,Z378⟩,⟨(R Z1359 u74 74),Z5200,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2146,(R Z6052 u83 83),Z2146,Z2146⟩,⟨Z3163,(R Z7191 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R Z617 u74 74),Z4769,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z5338,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,Z6330,Z2312,Z2312⟩,⟨Z3392,(R Z7375 u123 123),Z3392,Z3392⟩⟩,⟨⟨Z773,Z4922,Z773,Z773⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5563,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z6524,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3579,(R (R Z7633 u21 21) u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3830,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1201,Z5122,Z1201,Z1201⟩,⟨Z2007,Z5849,Z2007,Z2007⟩,⟨(R u116 Z2878 116),(R (R (R Z6980 u21 21) u85 85) u123 123),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z471,Z4405,Z471,Z471⟩,⟨(R (R Z1411 u83 83) u123 123),Z5229,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R Z2187 u74 74),Z6110,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3208,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z653,Z4798,Z653,Z653⟩,⟨(R u32 Z1575 32),Z5393,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,(R Z6396 u123 123),Z2336,Z2336⟩,⟨Z3433,(R (R (R Z7432 u21 21) u85 85) u123 123),Z3433,Z3433⟩⟩,⟨⟨Z894,Z4977,Z894,Z894⟩,⟨(R Z1844 u52 52),Z5597,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2472 112),(R Z6682 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3633,(R (R Z7662 u21 21) u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3863,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1247 96),Z5145,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z5951,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2998 u114 114),Z7071,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4681,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5264,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2237 u99 99),Z6166,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7288 u74 74) u119 119) u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z678,Z4860,Z678,Z678⟩,⟨(R u96 Z1606 96),Z5430,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R (R Z6449 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3467,(R (R Z7499 u83 83) u123 123),Z3467,Z3467⟩⟩,⟨⟨Z991,Z5035,Z991,Z991⟩,⟨(R (R Z1897 u5 5) u33 33),Z5689,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R Z6752 u21 21) u74 74) u85 85),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3663,(R (R (R Z7684 u21 21) u85 85) u119 119),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3733,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1133,Z5070,Z1133,Z1133⟩,⟨Z1951,Z5749,Z1951,Z1951⟩,⟨Z2748,(R (R Z6824 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨Z348,Z3981,Z348,Z348⟩,⟨Z1329,Z5182,Z1329,Z1329⟩,⟨Z2116,(R Z6022 u123 123),Z2116,Z2116⟩,⟨Z3125,Z7121,Z3125,Z3125⟩⟩,⟨⟨Z564,Z4752,Z564,Z564⟩,⟨(R Z1514 u85 85),Z5303,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2280 112),Z6276,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3339,(R (R Z7338 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z740,Z4904,Z740,Z740⟩,⟨(R u96 Z1651 96),Z5534,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z6478 u21 21) u85 85) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3531,(R (R (R Z7570 u21 21) u83 83) u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3774,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1165,Z5097,Z1165,Z1165⟩,⟨Z1971,Z5813,Z1971,Z1971⟩,⟨Z2796,(R (R Z6947 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z386,Z4117,Z386,Z386⟩,⟨Z1375,Z5204,Z1375,Z1375⟩,⟨Z2159,(R (R Z6056 u21 21) u85 85),Z2159,Z2159⟩,⟨Z3177,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3177,Z3177⟩⟩,⟨⟨Z628,Z4777,Z628,Z628⟩,⟨(R u96 Z1547 96),Z5357,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2316,(R Z6342 u123 123),Z2316,Z2316⟩,⟨Z3397,(R (R Z7399 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4927,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5570,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2437 112),Z6552,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3595,(R (R (R Z7639 u21 21) u85 85) u119 119),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z277,Z3847,Z277,Z277⟩,⟨(R u32 Z1215 32),Z5131,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2026 u99 99) u119 119),Z5861,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨Z2959,(R Z7037 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4489,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5242,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2192,(R (R Z6121 u21 21) u85 85),Z2192,Z2192⟩,⟨Z3228,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3228,Z3228⟩⟩,⟨⟨Z659,Z4812,Z659,Z659⟩,⟨(R u32 Z1579 32),Z5399,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,(R (R (R Z6402 u21 21) u83 83) u85 85),Z2340,Z2340⟩,⟨Z3441,(R Z7440 u119 119),Z3441,Z3441⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5000,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1859,Z5649,Z1859,Z1859⟩,⟨(R u112 Z2476 112),(R Z6692 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3641,(R (R Z7666 u21 21) u85 85),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z310,Z3868,Z310,Z310⟩,⟨(R (R Z1278 u9 9) u57 57),Z5150,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2064 112),Z5960,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3018,(R Z7078 u119 119),Z3018,Z3018⟩⟩,⟨⟨Z542,Z4725,Z542,Z542⟩,⟨(R u96 Z1457 96),Z5269,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2241 u99 99) u123 123),(R (R Z6182 u74 74) u83 83),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3317,(R Z7305 u123 123),Z3317,Z3317⟩⟩,⟨⟨Z694,Z4864,Z694,Z694⟩,⟨(R u32 Z1629 32),Z5473,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),(R (R Z6454 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3495,(R (R Z7504 u21 21) u85 85),Z3495,Z3495⟩⟩,⟨⟨(R Z1011 u52 52),Z5052,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5701,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u116 (R u115 Z2662 115) 116),Z6764,(R u116 (R u115 Z2662 115) 116),(R u116 (R u115 Z2662 115) 116)⟩,⟨Z3672,Z7689,Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32625 ok32625)
