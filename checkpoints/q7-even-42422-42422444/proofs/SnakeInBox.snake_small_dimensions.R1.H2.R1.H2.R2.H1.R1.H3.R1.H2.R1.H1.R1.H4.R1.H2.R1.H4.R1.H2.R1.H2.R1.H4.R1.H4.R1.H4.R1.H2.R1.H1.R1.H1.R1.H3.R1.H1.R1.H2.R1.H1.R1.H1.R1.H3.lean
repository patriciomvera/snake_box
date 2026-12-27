import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s11929 : Store4 := (node (node (node (node (node (lf 188431) (lf 16242262244) (lf 1125984577425457174) (lf 188431)) (node (lf 26941189349415) (lf 2105597) (lf 945840589646381082) (lf 26941189349415)) (node (lf 57729259987013) (lf 3277175) (lf 945864778902454310) (lf 57729259987013)) (node (lf 119311307415701) (lf 738668406630432782) (lf 16375513138) (lf 119311307415701))) (node (node (lf 42333143965709) (lf 8255266891) (lf 134148203528214) (lf 42333143965709)) (node (lf 134702322458773) (lf 3326245) (lf 7453367395972985421850) (lf 134702322458773)) (node (lf 1679437) (lf 639588114377064460) (lf 1108016358136594470) (lf 1679437)) (node (lf 1108004270019068102) (lf 90169483231246) (lf 7748542346939895201862) (lf 1108004270019068102))) (node (node (lf 85837127663781805736230924) (lf 16577896691) (lf 127550328553494) (lf 85837127663781805736230924)) (node (lf 8389107757) (lf 3326259) (lf 891802890870865956) (lf 8389107757)) (node (lf 113813078204559) (lf 1098955282677153804) (lf 945864778902454314) (lf 113813078204559)) (node (lf 138003542139083) (lf 108861181181966) (lf 130855440597066) (lf 138003542139083))) (node (node (lf 12416524453) (lf 9445854497302006923448) (lf 1044946171204288534) (lf 12416524453)) (node (lf 117111747322053) (lf 3227987) (lf 111055640805414) (lf 117111747322053)) (node (lf 120410953392339) (lf 1125976880844193804) (lf 1126035154961088554) (lf 120410953392339)) (node (lf 14832738461) (lf 9932423188) (lf 137455329034356) (lf 14832738461)))) (node (node (node (lf 581655) (lf 16443547845) (lf 891802890870751254) (lf 581655)) (node (lf 11879686313) (lf 3350935) (lf 1107970178647638042) (lf 11879686313)) (node (lf 13490512069) (lf 3277179) (lf 1098989367538040870) (lf 13490512069)) (node (lf 9003002018649834406036) (lf 909805195020648462) (lf 7748524331441874059332) (lf 9003002018649834406036))) (node (node (lf 117110136316053) (lf 16040943819) (lf 108856349114390) (lf 117110136316053)) (node (lf 65424633258023) (lf 3260711) (lf 9224263834251578359834) (lf 65424633258023)) (node (lf 121509793849541) (lf 78074720927756) (lf 107756703334442) (lf 121509793849541)) (node (lf 14564384969) (lf 9529769998) (lf 9076707920249398837318) (lf 14564384969))) (node (node (lf 29140078370853) (lf 16577880275) (lf 135247849472022) (lf 29140078370853)) (node (lf 12684992669) (lf 3195205) (lf 9002902910864219226148) (lf 12684992669)) (node (lf 131405532684431) (lf 693631311784656908) (lf 1098987168514752554) (lf 131405532684431)) (node (lf 138003676356811) (lf 9224317870850037137422) (lf 9224471026222716846154) (lf 138003676356811))) (node (node (lf 58827831894059) (lf 9298289549712696230074) (lf 1107996566926999574) (lf 58827831894059)) (node (lf 125358017413317) (lf 3514795) (lf 134148203560998) (lf 125358017413317)) (node (lf 133055538430163) (lf 1125976880844259340) (lf 1126007667169984562) (lf 133055538430163)) (node (lf 17114587351) (lf 891794094777843732) (lf 17114587351) (lf 17114587351)))) (node (node (node (lf 13423149208) (lf 1621357445551554600) (lf 1107975676205760534) (lf 13423149208)) (node (lf 168229171789875) (lf 3277077) (lf 10335109146) (lf 168229171789875)) (node (lf 128107132035269) (lf 6862963500321660567580) (lf 14093533222) (lf 128107132035269)) (node (lf 65426781003799) (lf 1098956382188781582) (lf 9224263857341322543172) (lf 65426781003799))) (node (node (lf 3691241495) (lf 1144046262788374734) (lf 344086) (lf 3691241495)) (node (lf 16711622837) (lf 3260715) (lf 9224443978236673507354) (lf 16711622837)) (node (lf 1695823) (lf 76968632696844) (lf 134148203626538) (lf 1695823)) (node (lf 1794139) (lf 9529802766) (lf 9224317901636362715206) (lf 1794139))) (node (node (lf 125356406538405) (lf 9298276040563618513108) (lf 13153894422) (lf 125356406538405)) (node (lf 1564861) (lf 3342661) (lf 115459727441956) (lf 1564861)) (node (lf 16174948559) (lf 76968632827916) (lf 1044946171204288554) (lf 16174948559)) (node (lf 8389369933) (lf 81366679207956) (lf 137453047332946) (lf 8389369933))) (node (node (lf 1342130966965370923) (lf 69827243729007) (lf 1126015363751493654) (lf 1342130966965370923)) (node (lf 5839069255) (lf 3260771) (lf 115454224252966) (lf 5839069255)) (node (lf 46734814781461) (lf 8560199054298754662412) (lf 1098987168514752562) (lf 46734814781461)) (node (lf 1827025) (lf 84665750994966) (lf 1827025) (lf 1827025)))) (node (node (node (lf 1269903) (lf 1925227) (lf 115454224154646) (lf 1269903)) (node (lf 64324987412517) (lf 3178789) (lf 891797393312727066) (lf 64324987412517)) (node (lf 1486246157188956235) (lf 1318934) (lf 15972810790) (lf 1486246157188956235)) (node (lf 135804653068499) (lf 7231817309306648477710) (lf 115461874925636) (lf 135804653068499))) (node (node (lf 1270064576834273307) (lf 132507192074417) (lf 137447141097494) (lf 1270064576834273307)) (node (lf 67623924949019) (lf 3195187) (lf 90163309264932) (lf 67623924949019)) (node (lf 131405666967751) (lf 909804095509020684) (lf 13153894442) (lf 131405666967751)) (node (lf 67626072629275) (lf 7305793436785970806798) (lf 9224471024023693590598) (lf 67626072629275))) (node (node (lf 3691372583) (lf 1684412239320891446) (lf 1044943972181000214) (lf 3691372583)) (node (lf 1613893) (lf 3293515) (lf 137449960325156) (lf 1613893)) (node (lf 1728595) (lf 76969169731596) (lf 1126015363751493674) (lf 1728595)) (node (lf 14832853149) (lf 693635709025861652) (lf 137454523727976) (lf 14832853149))) (node (node (lf 96768634421388) (lf 9445881521099733975230) (lf 16778215446) (lf 96768634421388)) (node (lf 13826064583) (lf 3285391) (lf 137447141163046) (lf 13826064583)) (node (lf 121510330785941) (lf 9224470992137856385036) (lf 1098989367538040882) (lf 121510330785941)) (node (lf 9445732885817342951584) (lf 10334978070) (lf 9445732885817342951584) (lf 9445732885817342951584))))) (node (node (node (node (lf 319503) (lf 16443580645) (lf 90162503909398) (lf 319503)) (node (lf 25841409253391) (lf 2105593) (lf 10335076378) (lf 25841409253391)) (node (lf 114912455614661) (lf 3187075) (lf 13288128550) (lf 114912455614661)) (node (lf 121510330671253) (lf 78067875889166) (lf 16778215474) (lf 121510330671253))) (node (node (lf 1207006484530167821) (lf 8255266859) (lf 135247849373718) (lf 1207006484530167821)) (node (lf 31339772796967) (lf 3162407) (lf 7748515301152875118618) (lf 31339772796967)) (node (lf 42336231399437) (lf 639588115719241740) (lf 1126030756914511910) (lf 42336231399437)) (node (lf 1108007568621101254) (lf 78068144455694) (lf 8560199086184591867974) (lf 1108007568621101254))) (node (node (lf 270365) (lf 16846332147) (lf 409622) (lf 270365)) (node (lf 8389107741) (lf 3350935) (lf 11006263332) (lf 8389107741)) (node (lf 131406606491851) (lf 1107962482066112524) (lf 1044943972181000234) (lf 131406606491851)) (node (lf 122610245066955) (lf 111060204470286) (lf 134153975529546) (lf 122610245066955))) (node (node (lf 128105521160357) (lf 13946297033705294348346) (lf 13556596758) (lf 128105521160357)) (node (lf 125908377247941) (lf 3277139) (lf 127550328487974) (lf 125908377247941)) (node (lf 1089990970954121427) (lf 891789696731332620) (lf 891820483057057842) (lf 1089990970954121427)) (node (lf 14967070935) (lf 1107966880112754708) (lf 9224480053213180903534) (lf 14967070935)))) (node (node (node (lf 581671) (lf 16443547813) (lf 909817289648668694) (lf 581671)) (node (lf 16174686377) (lf 3178765) (lf 1125984577425555482) (lf 16174686377)) (node (lf 14027399367) (lf 3342715) (lf 1107996566926999590) (lf 14027399367)) (node (lf 1761367) (lf 945833992576483342) (lf 108864805060676) (lf 1761367))) (node (node (lf 116558702772373) (lf 16846250187) (lf 111055640805398) (lf 116558702772373)) (node (lf 65424633258007) (lf 3326247) (lf 111061009776666) (lf 65424633258007)) (node (lf 121509793800333) (lf 81373255860236) (lf 108856349179946) (lf 121509793800333)) (node (lf 16711885015) (lf 1125977980355788814) (lf 9224281872839343685702) (lf 16711885015))) (node (node (lf 160531650773029) (lf 16846315731) (lf 137447141163030) (lf 160531650773029)) (node (lf 17114325179) (lf 3227973) (lf 7748542328248197529636) (lf 17114325179)) (node (lf 5436465229) (lf 7305604284502109274124) (lf 1107994367903711274) (lf 5436465229)) (node (lf 138003407855819) (lf 130851414065166) (lf 127557442535506) (lf 138003407855819))) (node (node (lf 1342104577880981547) (lf 9372076526007534436538) (lf 1126010965704917014) (lf 1342104577880981547)) (node (lf 125358554284229) (lf 3162467) (lf 135247849406502) (lf 125358554284229)) (node (lf 133055538446547) (lf 108861046964236) (lf 909835981346619442) (lf 133055538446547)) (node (lf 17114587343) (lf 9002902902068126203924) (lf 17114587343) (lf 17114587343)))) (node (node (node (lf 1171597) (lf 1117024664621449416) (lf 2818883606) (lf 1171597)) (node (lf 168229171806259) (lf 3244315) (lf 1107970178647670810) (lf 168229171806259)) (node (lf 15638012101) (lf 7527109346167288709164) (lf 1071972167417741350) (lf 15638012101)) (node (lf 119311441748167) (lf 1107963581577740302) (lf 7748542345840383574084) (lf 119311441748167))) (node (node (lf 5838725143) (lf 1080995317913600174) (lf 130849266024470) (lf 5838725143)) (node (lf 16711622825) (lf 3309867) (lf 945846087204519972) (lf 16711622825)) (node (lf 61028197556295) (lf 76969169567756) (lf 137447141163050) (lf 61028197556295)) (node (lf 67626072694859) (lf 909805195020877838) (lf 130855172161606) (lf 67626072694859))) (node (node (lf 125356406571173) (lf 9298262528114529304756) (lf 1126007667169984534) (lf 125356406571173)) (node (lf 1564857) (lf 3162443) (lf 9224317882944665042980) (lf 1564857)) (node (lf 14027432137) (lf 945832893064986636) (lf 13556596778) (lf 14027432137)) (node (lf 8389369885) (lf 1044916484389912596) (lf 9224471030620763357266) (lf 8389369885))) (node (node (lf 1417261) (lf 140204578889967) (lf 1099005860212703254) (lf 1417261)) (node (lf 5839118407) (lf 3309923) (lf 409638) (lf 5839118407)) (node (lf 119311307530437) (lf 8781559983183671934988) (lf 1126008766681628722) (lf 119311307530437)) (node (lf 1810649) (lf 882790193923571734) (lf 1810649) (lf 1810649)))) (node (node (node (lf 1663119) (lf 8255299691) (lf 127550328455190) (lf 1663119)) (node (lf 64324987412501) (lf 3227941) (lf 945840589646479386) (lf 64324987412501)) (node (lf 1486246157188972619) (lf 2105366) (lf 16375513126) (lf 1486246157188972619)) (node (lf 135804116164807) (lf 7748326143371455447054) (lf 9224317900536851087428) (lf 135804116164807))) (node (node (lf 1270064576834289691) (lf 132506789224625) (lf 108856349179926) (lf 1270064576834289691)) (node (lf 67623924883483) (lf 3227955) (lf 909817289648717860) (lf 67623924883483)) (node (lf 114912858267791) (lf 945832893064855564) (lf 1071964470836232234) (lf 114912858267791)) (node (lf 121510733439179) (lf 107761669537806) (lf 115462277578826) (lf 121510733439179))) (node (node (lf 1324087980348211239) (lf 66528440393833) (lf 13288128534) (lf 1324087980348211239)) (node (lf 178125984563269) (lf 3342667) (lf 9076870031144286797860) (lf 178125984563269)) (node (lf 185823237144659) (lf 891789696731267084) (lf 15972810794) (lf 185823237144659)) (node (lf 14832804045) (lf 7305649324896429572116) (lf 134156391448686) (lf 14832804045))) (node (node (lf 103365905588364) (lf 9445881518900173848766) (lf 1108016358136594454) (lf 103365905588364)) (node (lf 14362935495) (lf 3178869) (lf 945863679390810150) (lf 14362935495)) (node (lf 134704470319301) (lf 7305577264003856629774) (lf 1126010965704917042) (lf 134704470319301)) (node (lf 2900074) (lf 1071941381091704854) (lf 2900074) (lf 2900074))))) (node (node (node (node (lf 581647) (lf 15638241477) (lf 90162772344854) (lf 581647)) (node (lf 61026049810471) (lf 2105585) (lf 1071941381091803162) (lf 61026049810471)) (node (lf 119310502125765) (lf 3219847) (lf 13556596774) (lf 119310502125765)) (node (lf 134704470204565) (lf 78068144324622) (lf 1126035154961088562) (lf 134704470204565))) (node (node (lf 1220629) (lf 7181262891) (lf 3355787286) (lf 1220629)) (node (lf 34638307680295) (lf 3211559) (lf 9224254827052323602458) (lf 34638307680295)) (node (lf 12249052440094493409292) (lf 7305550241306580729868) (lf 1108019656671526950) (lf 12249052440094493409292)) (node (lf 1108007568553951430) (lf 891790796242862094) (lf 111063962566726) (lf 1108007568553951430))) (node (node (lf 1319065) (lf 16443662547) (lf 130849266090006) (lf 1319065)) (node (lf 16980091067) (lf 3408193) (lf 107763145932836) (lf 16980091067)) (node (lf 131406606491847) (lf 1125976880844029964) (lf 13288128554) (lf 131406606491847)) (node (lf 138003676356819) (lf 8560235084195285319694) (lf 137452510462026) (lf 138003676356819))) (node (node (lf 15637749925) (lf 13946306040904549089338) (lf 1071967769371164694) (lf 15637749925)) (node (lf 1026937276964864197) (lf 3293523) (lf 344102) (lf 1026937276964864197)) (node (lf 119861130461395) (lf 945832893065084940) (lf 945863679390810162) (lf 119861130461395)) (node (lf 14967070927) (lf 891794094777778196) (lf 14967070927) (lf 14967070927)))) (node (node (node (lf 13490135185) (lf 15369543845) (lf 945846087204503574) (lf 13490135185)) (node (lf 32439284441139) (lf 3244301) (lf 882790193923702810) (lf 32439284441139)) (node (lf 14564270279) (lf 3416479) (lf 1126010965704917030) (lf 14564270279)) (node (lf 65426781003847) (lf 9529638926) (lf 8781541999571487998020) (lf 65426781003847))) (node (node (lf 116560313385109) (lf 1957999) (lf 115454224187414) (lf 116560313385109)) (node (lf 16510288055) (lf 3162411) (lf 137449289236506) (lf 16510288055)) (node (lf 990906280989769868) (lf 693631310174011404) (lf 111055640870954) (lf 990906280989769868)) (node (lf 14564368585) (lf 78068681359374) (lf 115462009143366) (lf 14564368585))) (node (node (lf 160532187643941) (lf 68727329169461) (lf 891820483057057814) (lf 160532187643941)) (node (lf 17114325167) (lf 3260741) (lf 111061680865316) (lf 17114325167)) (node (lf 14027448525) (lf 7748326142271943819276) (lf 1126008766681628714) (lf 14027448525)) (node (lf 138003407855771) (lf 134149948997646) (lf 130855977467986) (lf 138003407855771))) (node (node (lf 1342130966160048171) (lf 1153060609204125884) (lf 1044950569250865174) (lf 1342130966160048171)) (node (lf 125358554316997) (lf 3195235) (lf 137447141097510) (lf 125358554316997)) (node (lf 1744981) (lf 9002902897670079692812) (lf 945864778902454322) (lf 1744981)) (node (lf 1827037) (lf 84664945688598) (lf 1827037) (lf 1827037)))) (node (node (node (lf 1269901) (lf 1080992018976014504) (lf 108856349081622) (lf 1269901)) (node (lf 1482805) (lf 3277083) (lf 1125984577425588250) (lf 1482805)) (node (lf 1663051) (lf 9371783759039157452854) (lf 15570108454) (lf 1663051)) (node (lf 135804250415303) (lf 1125977980355657742) (lf 111063828348996) (lf 135804250415303))) (node (node (lf 5838921751) (lf 1144045712696787118) (lf 134148203560982) (lf 5838921751)) (node (lf 32439015923739) (lf 3326251) (lf 11006165028) (lf 32439015923739)) (node (lf 43435743043599) (lf 882782497342144524) (lf 891820483057057834) (lf 43435743043599)) (node (lf 50033349713947) (lf 945833992576712718) (lf 134153707094086) (lf 50033349713947))) (node (node (lf 3154452519) (lf 1684415537923154006) (lf 909835981346619414) (lf 3154452519)) (node (lf 1548465) (lf 3244363) (lf 130852890460196) (lf 1548465)) (node (lf 16174948557) (lf 9395552268) (lf 14093533226) (lf 16174948557)) (node (lf 14832853205) (lf 9932292116) (lf 9224480037820018114642) (lf 14832853205))) (node (node (lf 24741897609229) (lf 140204578824415) (lf 15972810774) (lf 24741897609229)) (node (lf 118211393167559) (lf 3342691) (lf 130849266090022) (lf 118211393167559)) (node (lf 121510330785989) (lf 115458116829196) (lf 945866977925742642) (lf 121510330785989)) (node (lf 1810641) (lf 891797393312530454) (lf 1810641) (lf 1810641)))) (node (node (node (lf 1663131) (lf 7449960523) (lf 311318) (lf 1663131)) (node (lf 64324987297813) (lf 3260709) (lf 10335174682) (lf 64324987297813)) (node (lf 13893214411) (lf 1318950) (lf 16509747238) (lf 13893214411)) (node (lf 135804653068487) (lf 84671925010446) (lf 134153572876356) (lf 135804653068487))) (node (node (lf 1286173) (lf 1153054011731607728) (lf 111055640870934) (lf 1286173)) (node (lf 137451571470490) (lf 3277107) (lf 11006197796) (lf 137451571470490)) (node (lf 122609439695047) (lf 1044912086343401484) (lf 1126007667169984554) (lf 122609439695047)) (node (lf 138003542139091) (lf 9224254820455253835790) (lf 9224317903835385970762) (lf 138003542139091))) (node (node (lf 1384489) (lf 9445854497302812360888) (lf 1126008766681628694) (lf 1384489)) (node (lf 178126521434181) (lf 3490125) (lf 3355787302) (lf 178126521434181)) (node (lf 185823505580115) (lf 945832893065019404) (lf 16778215466) (lf 185823505580115)) (node (lf 16980353237) (lf 90169885884436) (lf 137454926381166) (lf 16980353237))) (node (node (lf 103365704188044) (lf 1056893) (lf 1108019656671526934) (lf 103365704188044)) (node (lf 14362984647) (lf 3211639) (lf 13153894438) (lf 14362984647)) (node (lf 117112149942421) (lf 81373390077966) (lf 14093533234) (lf 117112149942421)) (node (lf 1925349) (lf 1098962979258581014) (lf 1925349) (lf 1925349))))) (node (node (node (node (lf 319511) (lf 15638241445) (lf 90163309215766) (lf 319511)) (node (lf 16174686383) (lf 3252619) (lf 1098962979258679322) (lf 16174686383)) (node (lf 128106595147973) (lf 3244411) (lf 1071967769371164710) (lf 128106595147973)) (node (lf 8117540287063797563540) (lf 891790796242731022) (lf 7453376426261984362564) (lf 8117540287063797563540))) (node (node (lf 1243039680132513813) (lf 16846282987) (lf 107756703268886) (lf 1243039680132513813)) (node (lf 30239992635415) (lf 3227943) (lf 108861986488346) (lf 30239992635415)) (node (lf 114912724082885) (lf 7748272099076415275020) (lf 1126035154961088550) (lf 114912724082885)) (node (lf 14564384981) (lf 945833992576614414) (lf 9002920943954426413126) (lf 14564384981))) (node (node (lf 1351717) (lf 16846348531) (lf 134148203626518) (lf 1351717)) (node (lf 12685058221) (lf 3178821) (lf 108862657576996) (lf 12685058221)) (node (lf 122609439662223) (lf 693631311247785996) (lf 1071965570347876394) (lf 122609439662223)) (node (lf 122610245066907) (lf 115458251046926) (lf 9076870052035007725642) (lf 122610245066907))) (node (node (lf 32438747504683) (lf 9372081034555501134042) (lf 1098989367538040854) (lf 32438747504683)) (node (lf 116561924391109) (lf 3318163) (lf 130849266024486) (lf 116561924391109)) (node (lf 133055269994707) (lf 9395650572) (lf 13153894450) (lf 133055269994707)) (node (lf 14967038159) (lf 1098959680723828756) (lf 14967038159) (lf 14967038159)))) (node (node (node (lf 13490266265) (lf 1621361844068098120) (lf 11006148630) (lf 13490266265)) (node (lf 168228903354419) (lf 3227925) (lf 891797393312661530) (lf 168228903354419)) (node (lf 15638012103) (lf 6862963493724590800912) (lf 1044950569250865190) (lf 15638012103)) (node (lf 47834326425623) (lf 1071934784021905422) (lf 9002902928456405270596) (lf 47834326425623))) (node (node (lf 116560313417877) (lf 69826438094895) (lf 127550328487958) (lf 116560313417877)) (node (lf 16510337207) (lf 3244331) (lf 9076870025646728658970) (lf 16510337207)) (node (lf 990906280989720716) (lf 738667307118805004) (lf 409642) (lf 990906280989720716)) (node (lf 14564368537) (lf 891790796242894862) (lf 9002956972751445442630) (lf 14564368537))) (node (node (lf 125355869667493) (lf 1675405039931916340) (lf 1044942872669356054) (lf 125355869667493)) (node (lf 96718788214909369626001440) (lf 3293509) (lf 9224281854147646013476) (lf 96718788214909369626001440)) (node (lf 14027448521) (lf 9224065668171392303116) (lf 945866977925742634) (lf 14027448521)) (node (lf 9224371956933029609626) (lf 137448483930126) (lf 134154512400466) (lf 9224371956933029609626))) (node (node (lf 1342130966965354539) (lf 2089087) (lf 14093533206) (lf 1342130966965354539)) (node (lf 1630279) (lf 3228003) (lf 111055640870950) (lf 1630279)) (node (lf 64327135158341) (lf 9224263826554996965388) (lf 13288128562) (lf 64327135158341)) (node (lf 1827033) (lf 84665214124054) (lf 1827033) (lf 1827033)))) (node (node (node (lf 1663117) (lf 1117020815994978472) (lf 111055640772630) (lf 1663117)) (node (lf 29140480991253) (lf 3391773) (lf 882790193923768346) (lf 29140480991253)) (node (lf 1486246156383649867) (lf 9150548930943806783542) (lf 1071984262045827110) (lf 1486246156383649867)) (node (lf 122609976631495) (lf 693632410490978318) (lf 9224281871739832057924) (lf 122609976631495))) (node (node (lf 972878685320454292) (lf 1974385) (lf 135247849406486) (lf 972878685320454292)) (node (lf 67623924949035) (lf 3506477) (lf 1107975676205776932) (lf 67623924949035)) (node (lf 114912858300615) (lf 891789696731103244) (lf 945863679390810154) (lf 114912858300615)) (node (lf 67626072694811) (lf 9529868302) (lf 137452242026566) (lf 67626072694811))) (node (node (lf 3691323431) (lf 1684415537923153974) (lf 945864778902454294) (lf 3691323431)) (node (lf 1515697) (lf 3260747) (lf 134151425392676) (lf 1515697)) (node (lf 16174948553) (lf 1107962482066243596) (lf 1071972167417741354) (lf 16174948553)) (node (lf 14832853197) (lf 1107966880112623636) (lf 134155988795496) (lf 14832853197))) (node (node (lf 11068316686594672459788) (lf 9445881521099734106334) (lf 16509747222) (lf 11068316686594672459788)) (node (lf 117661570236615) (lf 3211625) (lf 135247849472038) (lf 117661570236615)) (node (lf 134705007206611) (lf 137448349712396) (lf 13556596786) (lf 134705007206611)) (node (lf 1777873) (lf 1044919782924828694) (lf 1777873) (lf 1777873)))) (node (node (node (lf 1155085) (lf 7449960491) (lf 130849265991702) (lf 1155085)) (node (lf 101716973625493) (lf 3309861) (lf 1107970178647736346) (lf 101716973625493)) (node (lf 1053962173398221003) (lf 2105382) (lf 1099009158747635750) (lf 1053962173398221003)) (node (lf 1108007568621101266) (lf 738668406764765198) (lf 137452107808836) (lf 1108007568621101266))) (node (node (lf 15944730714125) (lf 1153054011328954544) (lf 115454224252950) (lf 15944730714125)) (node (lf 137451705688218) (lf 3309875) (lf 1125990074983727140) (lf 137451705688218)) (node (lf 131405532717255) (lf 9395421196) (lf 909835981346619434) (lf 131405532717255)) (node (lf 121510733439131) (lf 7453376396575170412558) (lf 8781695125257353756746) (lf 121510733439131))) (node (node (lf 57727112241189) (lf 9445854497302812229816) (lf 945866977925742614) (lf 57727112241189)) (node (lf 178126521466949) (lf 3162451) (lf 107756703268902) (lf 178126521466949)) (node (lf 185823505596499) (lf 1071933684510441484) (lf 1099009158747635754) (lf 185823505596499)) (node (lf 16980353229) (lf 81366679339028) (lf 135256305746036) (lf 16980353229))) (node (node (lf 1433647) (lf 2105599) (lf 84665751093274) (lf 1433647)) (node (lf 1646665) (lf 3252619) (lf 1107993268392067110) (lf 1646665)) (node (lf 134704470319253) (lf 693632409685639182) (lf 15570108466) (lf 134704470319253)) (node (lf 1990885) (lf 1107970178647539734) (lf 1990885) (lf 1990885))))))
set_option maxRecDepth 524288 in
private def p11929 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x91a355c209030a03aa0d2c2270349045e1128116831307d40fb814f01d2039c10481888d5305ec0754125843e0492353c249033605aa352c0b704461812027c065009d1a8e0d98600857b021415e46a180ea012a34fc0fb029e03f234ec1d702591a6e106817d01d907be0b6802e83a7041c1028214834b09cc118415f808a08940e940d5836e057a03ec10f01f101e603c80d500f906860d281ef03411a660db815c8d2f06b40d380fa81a303d406880e903b60c7a34ac20d00a10906105824083db07b409741d1846208d4043c08703a1034606881e7063e069c05f41f983c607e2349c12301b5018603080508c6b076c05f40c7809e031c028462b8396197a0fcc1a903f10c060948105017d09861118300835706ac13042e983ae076c0b4426b85d209aa0e2c2e9038907e6174863481a30ba431540bf85d207e205ec0bd01a202fa31cc0b70c711a4604d868085ab062c16a80fc8d1f02ec038468d814e023a345c1b502b91a26303808e84b302ac12c4687851201c2140c28105cd1a1610f806c856b0ad4038468382460b72143c28700dd0c0605b803e85e306cc178425784b609c412b83010c251a06306808e824b0214092429980ea0a6233fc1d5039d0326064807a857b02d415e467d82da06c40b44445800e111233dc445000e13d2323c64700a507360e6865e8cf3002c2b146778156024a33ac0f90352067a339c0a900b519c6054808e8cdf0144027809500e6023c14b806c889b001c2264643836a0bbc0fd82af05ca190a17cc2f905811946328866d85660afc2f6466b82b603fc0c580fa84db1404004841884d7092c0b4816703260712069c1390cb103161358267018a09b2057c10901f502b605780d3015919a605a86148ccf06c40b4816d01bd1996055803e8c3702ac30d417982f205a2330c2090cc1083e12d820e85ef03fc17b41c5837a07140fc466384d209b4068827a8cc305ec076465f849605aa11ec2270cb904ce09982dc82a3054411e40c38186057232ec24304050ac608982b08813001c204465b821203aa32cc10301f1195e08380f8857b02a415e4655820e03ea109c215042602cc12fc1ab04bd080610282008ca70264047465185ca0b640da804502ba04840b682fa849f096c12742f385e607ea327c20d0c9b0bbc30985f10c0e17b2325c1b50c011926106805284eb09d4118412b825603b2323c09501211916137823485ef0bdc07c46438582046c17cc18b05f119060da80f901f604c40c5811b01860b0231fc10901cd18f60a480f88c5b03fc09880f88bdb02d4182c09100de025403980528607096c12cc2ed05fa096217fc5030012107212ac0ff01f1083e12a820f04de08dc11842fb841a03b217cc13101f90bde098811685e70b940ad42c3848618b2160c1b502bd010e0c2820901d901060218040852b0b0c160429185f20a52146c2f905210a1617f828c85070c1417b428186060bea0fdc2f303f509fe10d85ec847b0a1411e4045844a046201bc045006d09b6140826c84f709fc13d42618506098212fc28304bd0976141825c84f309fc13c427784fe09da15ec09300e20a5e14b82bc881b001c206463b829203f2317c06d00aa012a314c2210446154a2f6c21f0ab90a6614c804a86030be4180430985f20c2215bc5ed0c510a660fd82b7053117be10d8271060f09942f7830686170994317815e856b0ad413282c3061506360c682f185e2057a31cc2230be50c4e053803e862304c408d42f585ea07ea187c22505b909f6112827c80430c4c1888021061d020e04181248c6f06e411086008c6b054c0eb81f885d70814175463383da07c4096462b8352079c0a781f8813b026404e83e882ff09140bf81688c0704b40734203840608022f5c20b0c5517a608480e88483090410044d3817601ba18fc20d01d50bf618282fc81e303c406e431b84160142175c11301d10ba618d831e858f0b1c06f42e785d607ea16ec1fb0bd2045a167c2e7059d0b1e0fd82c7056f0c0c175423f840e01420e8c285047d04960fd85eb00d903060b281670496073a03bc0c103a201dc09282b705d20b72186c4d3036a133a149c2ff05250b1605c8528856308140754247848e080214bc2f9056109f608b81d38c0601ba061c2af05c101060618040819f089c100404184fa074c0678041058a0c3414b463182fa05a2317c2e105fe0c1a316c20b040118ae050805285db0bb40fd4629810601c2151c61105450b5609885fc85130a2415a42ab85120aaa157c2ff05a90a1e157804b050e0a6a313c16f0c3d0a8614482a08c4b087c2f942ad8c220ab2311c16f02ba037c2fb82de8c43024430b815c85cb0b9c17242f185e207ea30fc1fb02ba0bc617882e385f20b8a30ec1070425186e05a803e8c33057c049861785ca0b9c15f4609815200fe0fd86090125009e01f80268c2b02a4049461385e207ea308c3030531183e305860d8c1207ea305c09901210a2e181828a8bd317a416a460985e2181e17c82bc8c0b17b403745fd8bfa046a301c2b305b30b9c16c46018bfa04622ffc21f0bc917f62f782d48637001c18d45fb823217e606f82d30bef0c0c16345f5807e008a2f9c1fb0bd601c22f8c2ff055d17be14382ef85de07ea2f2c5e50bdb07ec2f5c2af0bd30bfc17742a5860a0a922f3c085043e01c22f2c08500e1) (ReplayFast.packedGroup 6 0x65c0ba80be849f0a04127403185ae0a44018468583fe059c0cb81690d9604740dd8103017d17a612581ae81d703ac1d7c1ff02cd051611083ae8273051409c40c7815e1a1407c407b818e01ea0f3c24b019d0476073811d01f107960cd81d582d6059c07e869f03ca075434b80be834f07940a680be8223081435c82b10bd201f40d381db03ce044405f46ff820e1bfa34ac00b0a8906260c486588cab195432b81070d0b079c0744273844619b2014c0850d09004634a801100520c7a043c273044e021a074c0e901d605340c046bd80321af2316c1230c590e7e234819b08a90d3e0ff839f02d50d260e5816884f3042407c40cd819a09e21a3c34706920d3a39fc00b094d1bee0ba86fb01ce03d4369873d8a061cee003845a8dfb07fc0b446fb82c61bc60ff80ec8c3b047c0fe80ec83a704fc32c817502e602fc0cb86ba8167081430e81d30166097c32a468983b6054c05f464b898e151403a836a849b181c1718309012205741268262842707f41094139827202fa31ac007086d130e04d84c28c3301d41aa460d844a18322fdc0070809170e27280070861159e2b381230aed0da61a48369016a0d3a1a4c0bb016e0d2219fc355000e0cfa0d7c17d035d0ad613880bb010a0ad2088c14d022203a22cdc1e701d205342c942f782ce0bdc0b543af836617f20fcc003075d06be0d78166829f053c0ab81a4835f06bc0fc4593835e18620c0c1af0301051e0d7814681a306bc0684301835e0c02135c1af04d507160d781c4817f06bc05f439f835e03f40f2869f02ce1b2c1cf4187835e07540c3819b0d3e18d407e44cb843a192a251c0950c910c660cd80ae835f06bc18c431d82460112147c0750b850a16091816d0bf506be003831c8307025c344406d844a01b20c0c181030602fa014c1af0051013e103804e82ef089c0a840c9850a0a3a044c089019100de0bb868e805300a401b44a18942128c0da81b70b2d128e2cd81b90b25128625284a303661282186c30d037206dc26546a98a4612140dc85068ceb19d40d0468f848a05a213ac14504e907e60fc80ea8233048c08c4133843a04ca0fcc0ed03f205a231ac1e5017d186607580e9034e18d218dc0a10635134e37a86fc872f088c26942bb84461a3a149c2090d5100ee0038396806b08942d240338df61bc401980b50dcd00ce0da803300760a4c15d82e1012600d41604033806618620aac21f0795021e0d2823502aa021a39bc03d0e6d1ce6003851c8df7006c37d4737812a00ba1d1c00707450eae000800707551cd611286868e67029c130445d800e1172398c007087500c6303803081e30b9c17985f701e11cbe39785ab044a1532397c223044214fa396c429044611721dbc003076d0e3637d838c8e5713cc394c00708851c9e0f48276875b000c1d64557816a087c33242a3843a08942ab404b80960a8c3394725844a087421942d584420b52391c21f0d0d1c8600183b0857b087c15e471f827a03f237ec6fd0aa5156609183548a9f1c7c2a782210ab11c7e11182250b791b6600083c6855b01d435082ad0db11776111821f0bb918a638f86290ab917062e2821b0b811c7e11182250b891bee00386fa8e3b02e42ae4031812600c401d471b824601d40af40dd82de037238cc5550d0e144216ac1b305aa0bc238bc2210366189a38ac475043611e2389c21f044a1192344c6890db517be05d85ee8e23066c238470f800e10aa123c22b048d0e2600183888bcb02d42f2470d8372046213dc14900f9094e05b848a8283050403e40cb819609ea128c003071506ae00183b48163094c12880b10355106635883a7874e000420c46b180061ac2385c00709cd1c2600385208e0f02e41894705800e13aa264c09b09911c0e2188701844a190a37fc19b01f5135626a820b0bb50f361d0820b07990e361c6800308391a1e05a803f05ea016434346fd843e170237dc00107511be609183748def001c2794147828e04ec05f439780020e5a17cc1b5043a0be237ac21d044a156a379c22509c918b606d862d05b90be637982e505f217f2379c21d03f51bc600385048ddf001c26e46ed816e024a2f3c10f0c81065605a85e6821b065408646eb81721532374c595041a133236ec6dd05e91b9e00384e48d93089436445c3816a1b6414b860a88cf133410585c28817119c105840a81e706d40fd85fd05ca03cc16046e582de1a2a262c4c50412135a371c05f0d411b86261820d0acd0f9e04c809707cd1b7e04d86c68dbb0a8436dc097009914f629e84a5016a15a236cc0b500dd1b5e23a821f0861186601886188dab002423146d38012002c20e467f898e002420742f783ca19fa14fc29f059e0b6417b80da8cd70b3c17280dd8cd60372061c1b501851af635e83c28da3087c17a46cf83e6068a365c1ff0d951b3612d8258821b043407d46cb83261a5c0b346c9816a183a363c0b501211a26344829c8d8b06d405a86208d8706d408c46c1821603e235fc19301f5046e112811a8d7b08941d846bb827e03f2338c0990ce10e7e0ea80be87030e041cf46b9821e03ea1c0c00707011a3604c868c8d6f001c1c640c38186046235ac3cf04420f0a359c1b30442187a1c1c00907050e1e00383868d63001c1c546af8762088c1e742b584460ad2068c20d01a10c060818300831305340c446ad844e)) (q (ReplayFast.packedGroup 6 0x15e04b86dd00ae1a0202ac075044a0bd414c828900aa01b2026c2a100ae0132083c0070849040e2fc81168167092c10082050dfe041c113814d02f605cc05981030476054432b410d86320432067c24b019d061e003845482af05f40ab40cf819e1b2c12581e9019d0436353819b021a061c0b341e9869e04e60cb813882f3092c0bc415d836a1b140ae861703d106162a381110a75030e0b680c2818f031c0c241e98a561524338854a83c7001c19041e180061ada066c00b0811031611580cd0cba03120efc2bd0821072e00581ca83a70f1437183268397005c094873b003600ec0018329024a0f2a094c01b0e4103161a4862b0496072c11586a7032e03140ee82690252099a0e4c0070851071e0018386838705c40e0418f831e0e6a0abc15704d5063e009834c82c3063c17840af821202bc07c818b0262058209fc13f016105de1ff83f706060ff2045c08b02ed05e60de817882c30bcc16e812102da039a095c09902de188207ac1c3056102fe07a817d02c602bc0ab81610d96065c0f1812b017d07160b6824e82c702bc084859b01f105360a6826a816302c40b141c382da1aca0e0c123058d069e003837f00260cb20cec1230313180433e82c6828f051c07d405b80ce016a016c483000e0fe2007c0a10d56003c0164185821203ec0c4819d0b2500b60c2802c82c7058c33084c9034e03f2058c19b032e064c104817b0162053405f4147828e03e20ddc24903c9018604f8060836f06f401b4139817e04e4360411d821204720d6c24b02cd060605b8180828f064c0a3419f83d609da0c0c223056d05d60058428826f02d4129411f823e04dc38e8490826f02dc05a84ac823f14bc2c180bb0939042e1268612820b042c05f40ed84f202bc09e80ec81eb05f431f40ed826e03d40c080e681d305f41d780ec81cb0394074410382ea0a040e281c705ee03da072c173020a1b2c07240e98206085c08f81ad027a03a2081c12703fa03b40b9817501f6040c38f80be81d705f40754183830614ac375848e8307067c0c180bb0ae5067e24c80b7095105960be816482c705ec1228162830702e405a854c824f060c0cb8193024e04dc07a828101cd060e32c81970326049c14081ad0c39047e10b81ad023d05a61ba807509a102c610482450162077c33041618212055c32d80e70c0607fc174412b82ea1bf40ba812a829b040c0a680e482af040c073814d829a1962062c0c50196198a09fc107052504a6066813e824f04a4093414f80be060a09fc19b019503a637d80be81ab09240d7408782121aaa01dc03b0036021c00083a2810f10c401dc0cd010e04fc114801b0076035400e86bb031603a40b0816902ae053a0b4c00107790586229815707e503a609f86bb01f208a4074811e81ab06c401d80cd010e04fc114801b003a1aec0c5827901aa053e1f980010731035606a83bd0002114a01dc01d029e006c0b0803b06fd0586000800307d9055e0db80d4829f0334043813f0036055c35d8229023e06c40c5814f01ab088c05d80d506160b8413785f1046a01fc15d4157819a021c09f801b024203e435d80ff0316036c16682e301aa053e1d58478825f050c17640e1876a000421f40cd8036053c20c80e1027e03f407c8193019a06b2070c01b010e08a409f80e1023e048407c80ff01b6000416786af03f503860b0813f04520074043801701fa03e40cb819301fe03340d680bf023e05a434781e1024207fc1fc80db05960b4416785f1052a110c0ab84790172024404a802f01c210d404d83d081c3088c3368397025e03820abc34506820d1c19882730c160cba0a7c14f033e070422840cd83e2021c09f822902ae08cc11880fd033603320d6c1c30375067e0a7846e82c304fc11480f90d76065c0b081ad023d053e0a7819f0383074c09f80f90d761a1407480ec833f006c0cf41a98a7a06a405d80b7092d06a6162848c833f00041dd40e98caa0c040f480e8829f006c36c414385fa0a0c107412f851601d426140e180ea135a043c13f010e08a407c811f0382072435d81a9017e050c0a7819e810f04fc03e801701f21aec0d48153021203841a481ed010e067a070c0f901c204ba0adc15b0aa9076e00183ba825f03e40a981db025d195609f86568b3b041c31e459789a61902078c16f01e10a7e1128123053e1a8209ac3cf0b6e04d42e244c9820a1afa262c1090c791306000840e8713001c1c44461800e11820c1c0a903050f0e1e1800108c5115e11182250b2d0be617c853a86d31314105859c852f001c2284195832a0a5c36f40c38242030a0ddc1bb017d075e0eb8633039d0d1e1b4834706b202e41b043dd84421a8a063c109018d0f6e00e86bc8693092c1a443a1840a195213ac22704e9069e0eb81a6835b06b43444329874201d4194438b80ea0492195c0070865097e05480ab083d027612f8571013a1302145c3dd00ea0caa12fc25f012e02641f5425f89920f6a0e2c1c50cbd032e0f480ca83c7075c0f180be83e7115c002838a83df001c22b41c78d2e071c05f41d183c6068c0f981ce828708ac0e5811e81bb0b3c17280dc81d307c41148142807b04f409b818101d20c040764023851617dc01180df007a07ba0a1c14303a1049e09380be842f04dc32c40d7840a06ba045c0d704be07f4109808b042d1a5e0b581690503) (ReplayFast.packedGroup 6 0x10c415e802c816702cc385810502761c2412f80070a3e145c12d82610a460734093818b0a0e089412c4105820a04ee38481270e16097c003813a827b098430480b5096104ee2428507016a0436112803e816702e409d813d021a001c0a0838d003602ca0a0c007027302ac10f861b04c2122a086c0070272092c29284890da20a5436f810d07c504f609d813d028213ac249856104361c1a0a0c13b027a02ac0038107820e13b209ec705000e049c27484e309be1384125838d043a1b340c5801302d606b41a881b1050904ee3738105027502e600c838c8167087c29384890a1602e431c81b9016617f209dc7390273001c2ab8482824f006c1c64117844a1702088c141071904161228037806e07540cb8193020a0e32087c10f0856109421b8439017209c40dc8306806300c408c410f845a08742e04105820a051a086c38d02f207540a38193032e0412083c21b09c613ac12b84e8820702ec2ff40e589c2098428640db824e039407d80fd027a0c02067c0b50c49032e2608380811306e415a4051844a14e2017c02f00a20224029409f813e08fa062c225044212fa059c22f060d0266112852e812f079c1a786cb036e04e2049c225044214ca043c20d02c501d615f82b3016e01bc048806b80e6128a034c179019d019e0b9828080bf0564062400f801e0c6a02bc2210e19009e023802680ab06e42f74037837e00da025c40d004f001c013804b022d009e01381cb0096118400581e10032015c025872900aa009c0f0802d016a1b24003846d08b211cc0ab801302fe113c19e81b10e35015e0258729004e001c05983d28097002c0258057010d012e033824b00ae001c39481e10396017c22a801303ca0ce423480750dc6012c14e829900d2181c30a406780aa001c0e5845f00af002c033806b0496015c00381e108520f540bc8157019e109c0a887250339019e035800700be1ca40f082250016019c125809303ca025a033c05f00cd025e009801906860ab40164093820601d400c8287016a00b2033c60905da0bd4152812b00ce19ca035c00700be1ca402a81e100260cec00c842d005a08941564057800e01ac02b808783961c3a02bc72900be1b6c14e8607029e025c02a81cb08be002c1cf81cd00ad01ae394814f000e01ac043800b0496009421b810d0851021e059872880d7001c02a846e80af1b1c01640558016015406581e1003200b439a81e10126032c00380550852042431e806b03c2024c065805707a101ae04384350e4a026202bc1090c7a1c9402b4055819601540f081cb00260064003802d085602d419f86e300ea0a6c14e85f10c0e01aa02ac1e1004e024c0e580db000e004c21780550679036e2a881070b45024e08880070016043c02a842703c2043c09d805500be05640918093039218f431d814901fe036c1648283042208dc13a81a50ce9024e08780550866048c0f084cb012504ee02a8117804e10ba087c007021e032c0e5842b00ea1b8c14d829d0be2181c03580b503c2024e00c802c80d7024c02c806a821f009c0e584608197001c00580ca8207004c19b40cb8196040c087805502230784009833e821f07842148109003218f401687250c85041e0098371071613142df41038396118a065c1030196109c0f0801300aa0cd2081c0cb03c21094013843b0026110402f829f0665036602f82988197072c21e408b84f601f4087808a8193002c29a402783c2006401340c380161cea059c097044a013204ec01306b101b60038330804f002c06580d9039602cc01681e10b4a040c0e5802d0196081412581af0166030c0f082eb0562004c090816d02f60274036810700ea009c06485f4820f0d8c364836c80db0fa4364806c820708140f3824b035e151c29583e5043a025c158801302da0d6c013828d0c25036600580c3019604440f740cb8016030c0f080d9020609ec03e810f0d72022c2cc409981320132045c13b0496051c0cd826b037a00dc0ee80cb0116084a065c267019609a2081c44d01b307840e5802d01b2030c081873b04f601f408786b9002604c408381470336134c0de803702f2045c05a86c90c12177a08bc3e70099041e0ae80b502d21be413e410381b2072c0f0856f00fa004c098813b022e09ac0b681070206159c1b3411780fa04c40f0801304f6030c151815d02d204ac16d86f9022d0576151868306b904ae15082890c5d03660e581e8818707b4016812b03d60614061800b040a078406c86ad0b3a1524158809902da05720c2c02d03d604ac0c280c3844a030a0c2c00b025608f401681eb01b303640c2821d018507ae095800b039604442d2412b801607ac0f6802d03c2080c100823d02561b2413d858e8257089405a81b50256190c2da4201844a02d40da8201041e179c2ff858c841f04ac2ff85da8403090c05a85ff040216ca101c1eb005a0784101827b0a89080e101820f05f214d2107c1b5041e087431385e70a91083e2af80130c46048c1af420384861514100c5e70432080a0f5c00b039600b40f68201000e02d40f081eb0bfe004c1b98075024a1192100c1ed039600b4019842a83db041c0e5802d03d2089400385e70016116a0f5c27b08a907a6003846281870ac406182ea82a3004c198414d80161cc206bc1230c45012e02f804a80db16bc1f5824b01ad013617a804d0d01))) (q (q (ReplayFast.packedGroup 6 0x1741d080330076025c00b801b021203b408e816d01c600f407b818b05e602c417380830c22074a07cc3dd0d8612b2072c0870185038600581c681bb169425380c50add036e36a85a4808b06cc022405d8196006c02e84d909a21334207816105aa131a008c06502260042069c00b08b903460038470819f002c2a640c7801616aa062c20d0ca1027e01480c680c7018c04f40b982da02e205fc1b3021502e605a80390e6e0242049c09309790176062805d0446133a059c155076102c60b48554815f008c16940ab82fa1bc4318409d8052116a04cc0b70c15025e13f8096812708942664037812600dc29640978bba156a045c67f0066006c0654075803600ca034c16f0381012e08a804a8067022c2bb80290116025c03a8033005a00640d580690759025e279808b809600cc25580190785021602386e880ab12ac00c8388809701d4043804b00ea0154034c225015d0156025806900ea02bc02a8628809701a40428033005a0064014804b04a2029c0018261079101a603484e5044a02bc03a40858052155203ac085011601f403a408f80e6181c323402f814200ba03ac0750006023c00c801503c5023e01980750006069a045c08500ea022c00a8019011e000c1ed408f83f60b3c001862d0645022e0198075000e0fba042c29700eb13f42728075002a0d5403ec123044a07ec18782cf0262095434940758066120a02fc0b70c0901460b883e0806701442bb805f0066014423140678626117a02fc051005216ea028c05f00a20424033807501a603e407d864101a2089411084bd004e157203ac1090b2d019e08486f30c81017e01480510212019c02f863d01c1017e028806702c6082408480f901a603ec0688131005214440258075010a00a42fe805f037201f2042c04b010901d61108074810b17f402f81b901521752033c08500cd01f6053871080bf184c2fe860703720c3432985d280a3017c028807d036a023c04586430432089404982c3013a035c298408b8c860894045408f8e0214a2045c4b909ba0274013812307ba14ca03ec0290afa014602f807d011618f431d80ff03160b0416f85f700a2004c349833e80a30144321408b80fa1bd432140898c720164130407d805201f438c408580520a8c28885cd0bca155203ec2250aa901d6288804b0ba1017e03a805f0132190a03ac05f00cd01ae06e839080bf017c019870280d300a42884067805215f202fc419005306ec0144031800e11aa014c02908861bdc014c029071a09ec0184057816e02d420040318062015c23b40318062015c02f838d003211d415e83f880bf10c402bc0070063147420e80b90052139402b8031015604440568137017a0c54033822500bd019e28382710a19017e09b8677057e0b6409c81150d520c4403e4057871a017c26980570116073202bc61b090500c6393819f01f900a60148031088500de11282230af500c637b802980520e342e18069006e00c402b8019071a18ec0c5803b08ee02a4033826108d5019e112809680af001c018c38d003201a401b85c30052107409b803b071a18ec03584890a4a149c285808f044606e425b803101a601d403382d900ae0bea018c03b0a16122401884fe80d704dc01d80ab0cee18340724037848a00dc01485c300d200ec314806b000e184c3038477015219a4376840080d7091409f838d006e107409b803b00d6122427f85270a1606e4018c031011101ae09b866480d3170c1c6802900d60064042838d0c76062c00380b10c26025c30383ff08fa1b7c03483d6816300ec04dc22508c5025e0548609016a05da042c38d044e18ec0c5863d01fe052404b80190109025e01d84230836105c2108225025d02161c680850a39023e01d850b044a1224147808980260d5a042c2270c76062c31e80ff02921454055803b010a089428484ab028602d415c8676810b00fc18180b5090d01ae04b802880bb031425d4055804e17ea014c38d0032017401480b301b601ac02a84450206001c1f8843d0112112a02ac4f509ee11fc277805509f101ae014867b00520174059821f016213cc013806b089211042238407041a04940398649012a071432d406b80521bda02ec0290dde1092014c38d0032026c05980db00520cac02e811700d611ec39985e280d7097c09e405d8166026c014832b01b6009c02e84af0b8e136c112864e80bb001c09340298166026c05f8085005202c402e8007019e0ffa02ec21f01520af400383fd0802095c1fb4029804e041410685e9016200a400383ff07ae065423e4029841a021410f80a90cde017433982a7055217c4303802900d6023a082c02d000e077a05fc0b301b6026c05f8007021e0fba05fc09b016604fc31a8027071a006c0548007085610d4202821d041a1a442f483d081370e3400c809b0a42139c242825f016a0e3400d810d0a0d026e059809b07da104c10f80bf0162108202bc12100ad02fe05a860f0c9e100a04dc0b3020a04fc10f838d0036026c24485250a161b2432784b6813704fc1c6801b017e02ac10f861b0d02121c04d83d8820b0e3427580ab027e13a4083801b09c20874348815707bd02ce05981050885040e24f81030b09041600384f301670e3405981050866107c23d8019024f0fec05a8609024e1c4a082c38d003202cc08283ff08461c8c21b4105883a) (ReplayFast.packedGroup 6 0xc0448394804304a400fc04b003e17ac010862900e6008c17a828900de005408f40238042001c03c817480430094010801f0bd601cc006802b0046000c01883650aca0ed409180370032126a018c01f009600942a785eb00e6008c02f802a8047012c012854f0042007c2f58073014200341ae80230a6d00ae02580d1004b0084018801f0bd601cc01c81b300820094019802b00160d8a015c2250bd601cc050802a808300e400f8021006217ac039800d004a00cc33c4039803e0084018804b007200cc02182250bd601cc05080228073002c06040318042007c0188221036617ac03980a1007200ac0364039801a00cc0644031809600cc067402b8232048c0574025844a017a010c70f003e17ac03980310446000c35283b305ea0a241cb8020803f0154025802b0c520114029801f004a00542e8857d0c260c2414880b70302098431c818f014a028c04081b90072010413140538aea16f405b8066808b015402580530c5200ac022805703fa012c0238613002a0c2402e81b3028a04c408f85f30bfe0994313807f0c8a135202ec61305c6178437284ac80af0154022804b0c5200ac00f8047001a184c17a82ef06120a241578015094206a4037811b0c0201c40a5808100ee098c2b486130c0e0a4425084a50172187a022c0550096014c31480470c26181c02285c90af21bb4053840a808b012c314861305c600ac022816f00ba1a6400a84aa80a7014c02b857c80a7015402980b70446184c17a860705120c1202bc06300aa014c0f4871701121602029c055005600c4112804b05de0bd42f8829500ae01bc0398053012a02442c140578096160c0258007002a015a02ec079018d00c6025803080ab018c02e8555009618a438781b300a90176025855c80ab001c3138434808b00342ca402b809600340158629008a017402a806b067e081c03481fb059e1a4c2e5810100fa16b2034c3dd009607ec167800b01be01f40b785b880ab16ec02381fb05ca119c02585c502de1a6402a405d801a012c01580450c5202142cc804b001a167c0d98047001a184c1b486e1016e0932022c5390aaa154c03583dd0ab900de05d81b902bd008e091802280570114005802b006615c2015c00b008a018c04c802b006e00cc1b14037809600dc034404580c6012c00580cd00ba011404485d2808b012c06a80bf0246035c05b81b3008a057c04782d681af012c01985b881ab00cc2d3405d80c6002c066805d0096022401985b080bb012c0b7805d044a01a4359803306dd034e0018033077d033606680330a91033606680330a810336025816f019a034c359836081a705bc02580d7036606d424a800300321ad40e040cd806614fa05fc08906f1018e006800b00c600cc2b140638016003403180330b1d018e031800d017e00cc2c440bf801a012c22b80c1016e02fc00680330b0d0306006804b00661642031c00d006614d2025c04b0182006c0314035801600d2060c00b009600a400680bd0006004c1e040bd805200d4055858b00d6092c0c440ab800e02aa059c1230cce0c72056c64d094e00a400c81c6815700a422a40a980521a5204cc0330ad9008e01182e680c3000c0aa404b80c2012c03a83b680c30534025c0c30096018203cc0170065018603086b1003616ea035c123067d0186061803d00c200ec003801b00d600740018393071e0e1415e837e80d7001c00d803b0456090436b81fb000601aa030c03d003600340ed403d8066030a007c01b03f100360068027001e17a410680290199003e007803d039600ca01ec00f0016003401384c6801f021c005800f0e6100ae019856a801f021c0074011800602ca007c0e100360044015800f041a018412e800b007a01e405480ab044a16842d385a304b60684056809908a902ae106806104ba15042a4854304b6068405684290133064418b403d81c20064106800b007a072203cc54b044a16a201ec0070c9a0fd201ac0350a8900ae006802b041a091a015c02b001600cc2d6402b801a0834356800b09a600ac01e80330032037201ec00b000e00cc214402b801600cc0e34021803212aa006c00d00260262006c03d001a0264106817d063e1a6c0a980d5003600a406c80eb01d2054c069400d813200f40098019003600340be8029015607d40f881f703460302006c03d02fa026400d8013003200a412481670c6206640eb81cf01ce0764015800d001601e405e81830c9600841b540ab81a600a40e880ab01b318cc367812c81a703a434e8164813300f4031c02901c100460318010812f001c0f9405d8066061a021c00b06dd00f6072805d008600f400d80da8107006c07040438086017601e8694808718a401e805d0086048404c81fb05b2034c04480450aed017602e803d0c52020c17a8295012e02662be80890ba1025e314809701b2000c04c8089088615bc0b0857681330f3c0098376812f17642bf80990bad020e041803d0aaa002c04b408382261aac314805d05ea0a5404185cf0afa1a3423740838c5207ec16c861305c60ac40b682eb0242020c00c802d01f21a642e240838c5200f404140db801615bc058c3c1030216da04bc54d01ea14fa041c08305d6048406d81fb05b2011409a82dc81070f1c00285ac807b00cc041803b012e184c171810901da04740b680e3007a03dc0c5815a8107)) (q (ReplayFast.packedGroup 5 0x22c001801b0001002e005801f0021002e0058022802312d4005873d010e0032005c00d0016000c00885c30026000c077802f0032006c02b80530905004e2e18009041a000c278800507520064009400b80160024065801b003200b425984b7009e1412009c04309010036006808b000613f2006c08b0026170c01e8607007617c40018057001a005400e801700710076001801d0905005e105851b02de00ac00b4015800613ca009c08b001a000c009801500420b94028868b0905005600183e102e2017401f4013811600340018013002a017402a803f0a3605b401440138116003400180130a36082c2e18003007600f42f88607090600e427940138116000c0208482801b00d4001850500660024001873d00420b3c009835302461a4c09980ff004a003428940138e7a000c00940358012000c00d83a6804700cc39e401780461cf2003c2ff006600740048511008a141427284f3090602d4003801700690116016804505fd00be0a684f28053082c017400f809a00c2004c009001e00a2004c0090da6027202ec0150ab101060da804080af000c282400d80ca081c10a8239001900a60148502809f06d4027405582de00fa003c0070c09014e00380c4809f001c0c6404d800e04aa025c0070099011e00385f2808b001c3214043800e1932020c0070c4d00fe00382c6807b001c309403b800e0bba01cc0070bd900de003803e806b18642724031800e0bd2015c00701e1004e00280130751009e00380f2804b13ec28081010a1d008e3358021800e07ea00fc0030395001e00f8003000e072c0138092800f18a400f80070e2a00ec005872c803f13941128505003e00ec17f401f89ca087c28c4011800a0ea2000c00107060e92000c00500021052007c0290185000e01e8729002e000a006c06500f6013a001c003001a01d4390400d800e05d4001c011001e00cc01d801b00c2007400d800d008e0bd414a8003073a0df436f83cc801f020c00780350041003e003809b00220834006801f001d0086343873e803f022410681ff03f6002c16782d9015602f41b780b30b21003e19f80030016006400783b88023030c019801d003600ec00880030c9a006c1ce400f8006025c06981c306f50036007800b001a007c014844c801f003c010801e801f007c014804b0046003c009800b0161003e025800f004a18a40ff8023003e00a400580ab03f601ac16782d901660dbc0c08637064a00641a540258046003c00f80290096002c397801f005202b2011c0a9003d003e025801f003600a406d801f0052002c00740218052053200fc01f0042006c1db4021803e006c010804b000e) (ReplayFast.packedGroup 2 0x439580030b8600c415580050096001c024805b006d001e00080030e56170c0258059011a011a002c0030002003c2e14003800e0006045800d041a002c04f873d0116000c00283a900320024045800100ae009c045800309050026004808b000609b4006808b0016083404f4001801a002c045820d013e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11929 : (runProg 5 (evenMask 217) (s11929,get4 s11929 0) p11929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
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
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h66 h68 h69 h75 h83 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s11929 := ⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7306 u75 75),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1149,(R u112 (R u96 Z3306 96) 112),(R Z7416 u83 83),Z1149⟩,⟨Z1821,Z3855,(R Z7598 u83 83),Z1821⟩,⟨Z2177,(R Z7054 u75 75),(R (R (R Z7724 u54 54) u89 89) u118 118),Z2177⟩⟩,⟨⟨Z262,(R u49 Z2698 49),(R (R Z7329 u75 75) u83 83),Z262⟩,⟨Z1353,Z3496,Z7445,Z1353⟩,⟨Z1924,(R Z6885 u75 75),(R Z7628 u83 83),Z1924⟩,⟨(R Z2239 u75 75),(R (R Z7090 u54 54) u118 118),Z7769,(R Z2239 u75 75)⟩⟩,⟨⟨Z697,(R u113 Z2921 113),(R (R Z7347 u75 75) u89 89),Z697⟩,⟨(R u32 Z1534 32),Z3561,(R Z7513 u89 89),(R u32 Z1534 32)⟩,⟨Z2016,(R Z6929 u75 75),(R Z7653 u85 85),Z2016⟩,⟨Z2329,(R (R Z7140 u54 54) u118 118),(R (R Z7808 u54 54) u118 118),Z2329⟩⟩,⟨⟨(R u68 Z1029 68),Z3103,(R Z7371 u75 75),(R u68 Z1029 68)⟩,⟨Z1749,Z3701,(R (R Z7570 u83 83) u85 85),Z1749⟩,⟨Z2110,(R Z6981 u85 85),(R Z7687 u85 85),Z2110⟩,⟨(R u112 Z2389 112),(R (R (R Z7222 u54 54) u83 83) u118 118),(R (R Z7847 u54 54) u118 118),(R u112 Z2389 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R u113 Z2556 113),(R Z7311 u75 75),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1238 96),Z3328,(R Z7421 u83 83),(R u96 Z1238 96)⟩,⟨(R u68 Z1848 68),Z3870,(R Z7609 u83 83),(R u68 Z1848 68)⟩,⟨Z2185,(R Z7060 u75 75),Z7734,Z2185⟩⟩,⟨⟨Z501,(R u113 Z2719 113),(R (R Z7334 u75 75) u85 85),Z501⟩,⟨Z1375,Z3503,Z7460,Z1375⟩,⟨Z1955,(R (R Z6896 u54 54) u118 118),(R (R Z7633 u85 85) u89 89),Z1955⟩,⟨(R u112 Z2273 112),(R (R (R Z7102 u54 54) u83 83) u118 118),Z7774,(R u112 Z2273 112)⟩⟩,⟨⟨Z894,(R u113 Z2933 113),(R (R Z7351 u75 75) u89 89),Z894⟩,⟨(R u96 Z1559 96),Z3633,Z7536,(R u96 Z1559 96)⟩,⟨Z2022,(R Z6935 u89 89),(R Z7657 u85 85),Z2022⟩,⟨Z2335,Z7157,Z7816,Z2335⟩⟩,⟨⟨Z1057,Z3156,(R Z7375 u75 75),Z1057⟩,⟨(R (R Z1761 u66 66) u97 97),Z3763,(R (R Z7575 u83 83) u85 85),(R (R Z1761 u66 66) u97 97)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6991 u89 89),(R Z7696 u89 89),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u112 Z2433 112),(R Z7239 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),(R (R Z2651 u50 50) u51 51),(R Z7318 u75 75),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z3417,(R (R (R Z7429 u54 54) u85 85) u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1856,Z5091,(R (R (R Z7613 u54 54) u83 83) u118 118),Z1856⟩,⟨Z2205,(R Z7065 u75 75),Z7740,Z2205⟩⟩,⟨⟨(R u3 Z529 3),(R Z2834 u115 115),(R (R (R (R Z7338 u54 54) u75 75) u85 85) u118 118),(R u3 Z529 3)⟩,⟨(R u96 Z1452 96),Z3522,Z7485,(R u96 Z1452 96)⟩,⟨Z1977,(R (R Z6920 u75 75) u85 85),(R (R Z7640 u85 85) u89 89),Z1977⟩,⟨Z2295,(R (R (R Z7113 u54 54) u85 85) u118 118),Z7781,Z2295⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z2993,(R (R (R Z7357 u54 54) u75 75) u118 118),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z3641,(R (R Z7547 u54 54) u118 118),(R u96 Z1643 96)⟩,⟨(R u112 Z2064 112),(R (R Z6959 u83 83) u85 85),(R Z7661 u85 85),(R u112 Z2064 112)⟩,⟨(R u48 Z2362 48),(R (R Z7176 u75 75) u85 85),(R (R Z7826 u54 54) u118 118),(R u48 Z2362 48)⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z3222,(R Z7382 u75 75),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u3 Z1774 3),Z3771,(R (R Z7581 u83 83) u89 89),(R u3 Z1774 3)⟩,⟨Z2145,Z7010,(R Z7702 u89 89),Z2145⟩,⟨(R u112 Z2474 112),(R (R Z7296 u75 75) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z2681,(R (R Z7325 u75 75) u83 83),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1316,Z3488,(R Z7435 u89 89),Z1316⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z6274 u54 54) u75 75) u118 118),(R (R (R Z7623 u54 54) u83 83) u118 118),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2227,Z7072,(R (R Z7749 u54 54) u118 118),Z2227⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z2873,(R (R Z7342 u75 75) u85 85),(R (R Z643 u5 5) u9 9)⟩,⟨Z1485,Z3555,(R (R Z7501 u85 85) u89 89),Z1485⟩,⟨Z2009,(R Z6924 u75 75),(R (R (R Z7647 u54 54) u85 85) u118 118),Z2009⟩,⟨Z2315,Z7128,Z7795,Z2315⟩⟩,⟨⟨(R u3 Z953 3),(R (R Z3023 u51 51) u57 57),(R Z7364 u75 75),(R u3 Z953 3)⟩,⟨Z1712,Z3668,(R (R Z7560 u54 54) u118 118),Z1712⟩,⟨Z2083,(R (R Z6971 u85 85) u89 89),(R Z7672 u85 85),Z2083⟩,⟨(R u112 Z2378 112),(R Z7189 u83 83),(R (R Z7836 u54 54) u118 118),(R u112 Z2378 112)⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z3260,(R (R (R Z7391 u54 54) u75 75) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3823,(R (R Z7587 u83 83) u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2169,Z7035,(R Z7709 u89 89),Z2169⟩,⟨(R u112 Z2487 112),(R (R (R Z7302 u54 54) u75 75) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R u113 Z2550 113),(R (R Z7307 u75 75) u83 83),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1160,(R u112 (R u96 Z3309 96) 112),(R (R (R Z7418 u54 54) u83 83) u118 118),Z1160⟩,⟨Z1845,Z3866,(R (R (R Z7600 u54 54) u83 83) u118 118),Z1845⟩,⟨Z2180,(R (R Z7055 u75 75) u83 83),(R (R (R Z7726 u54 54) u89 89) u118 118),Z2180⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R u49 Z2699 49),(R (R Z7330 u75 75) u83 83),(R (R Z272 u2 2) u5 5)⟩,⟨Z1362,Z3498,Z7446,Z1362⟩,⟨Z1931,(R Z6889 u85 85),(R Z7629 u83 83),Z1931⟩,⟨(R Z2240 u75 75),(R (R Z7095 u83 83) u85 85),Z7770,(R Z2240 u75 75)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R u113 Z2924 113),(R (R (R (R Z7348 u54 54) u75 75) u89 89) u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1535 32),Z3613,(R (R (R Z7517 u54 54) u89 89) u118 118),(R u32 Z1535 32)⟩,⟨Z2017,(R Z6930 u75 75),(R Z7654 u85 85),Z2017⟩,⟨Z2332,(R (R Z7147 u54 54) u118 118),(R (R Z7809 u54 54) u118 118),Z2332⟩⟩,⟨⟨Z1030,(R Z3130 u57 57),(R (R (R Z7372 u54 54) u75 75) u118 118),Z1030⟩,⟨Z1755,Z3703,(R (R Z7572 u83 83) u85 85),Z1755⟩,⟨(R Z2130 u97 97),(R Z6983 u89 89),(R Z7688 u89 89),(R Z2130 u97 97)⟩,⟨(R u112 Z2428 112),(R Z7225 u83 83),Z7851,(R u112 Z2428 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R u113 Z2557 113),(R Z7312 u75 75),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1245 96),Z3372,(R Z7422 u83 83),(R u96 Z1245 96)⟩,⟨(R u68 Z1851 68),Z3872,(R Z7610 u83 83),(R u68 Z1851 68)⟩,⟨Z2189,(R Z7061 u75 75),(R (R Z7736 u54 54) u118 118),Z2189⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u113 Z2724 113),(R (R Z7335 u75 75) u85 85),(R (R Z507 u66 66) u73 73)⟩,⟨Z1376,Z3506,(R (R Z7463 u54 54) u118 118),Z1376⟩,⟨Z1968,(R (R Z6912 u54 54) u118 118),(R (R Z7634 u85 85) u89 89),Z1968⟩,⟨(R u112 Z2274 112),(R Z7106 u83 83),Z7775,(R u112 Z2274 112)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u113 Z2936 113),(R (R Z7352 u75 75) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1602 96),Z3635,Z7539,(R u96 Z1602 96)⟩,⟨(R u48 Z2032 48),Z6937,(R Z7658 u85 85),(R u48 Z2032 48)⟩,⟨Z2338,(R (R Z7163 u54 54) u118 118),(R (R Z7818 u54 54) u118 118),Z2338⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z3157,(R Z7376 u75 75),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3765,(R (R Z7576 u83 83) u85 85),(R (R Z1762 u66 66) u97 97)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7004 u54 54) u118 118),(R Z7697 u89 89),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u112 Z2435 112),Z7262,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z2675 u115 115),(R (R (R Z7320 u75 75) u83 83) u85 85),(R u69 (R u65 Z221 65) 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z3445,(R Z7432 u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u68 Z1860 68),Z5455,(R Z7614 u83 83),(R u68 Z1860 68)⟩,⟨Z2217,(R Z7066 u75 75),Z7741,Z2217⟩⟩,⟨⟨(R u3 Z530 3),(R Z2836 u115 115),(R (R Z7339 u75 75) u85 85),(R u3 Z530 3)⟩,⟨(R u96 Z1457 96),Z3524,(R Z7494 u83 83),(R u96 Z1457 96)⟩,⟨Z1989,(R (R Z6921 u75 75) u89 89),(R (R Z7642 u85 85) u89 89),Z1989⟩,⟨Z2312,(R Z7120 u89 89),(R (R Z7787 u54 54) u118 118),Z2312⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z2997,(R Z7361 u75 75),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1644 96),Z3661,Z7551,(R u96 Z1644 96)⟩,⟨(R u112 Z2067 112),(R Z6964 u83 83),(R (R (R Z7662 u54 54) u85 85) u118 118),(R u112 Z2067 112)⟩,⟨(R u48 Z2364 48),(R Z7182 u75 75),Z7831,(R u48 Z2364 48)⟩⟩,⟨⟨Z1095,Z3248,(R Z7385 u75 75),Z1095⟩,⟨(R u3 Z1783 3),Z3773,(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),(R u3 Z1783 3)⟩,⟨Z2164,Z7012,(R Z7704 u89 89),Z2164⟩,⟨(R u112 Z2477 112),(R Z7297 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u49 Z2692 49),(R (R Z7326 u75 75) u83 83),(R u69 (R u65 Z233 65) 69)⟩,⟨Z1317,Z3491,(R Z7437 u89 89),Z1317⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z6276 u54 54) u75 75) u118 118),(R (R (R Z7624 u54 54) u83 83) u118 118),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2229,Z7075,Z7753,Z2229⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z2885,(R (R Z7344 u75 75) u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨Z1486,Z3557,(R Z7504 u85 85),Z1486⟩,⟨Z2010,(R Z6925 u75 75),(R Z7648 u85 85),Z2010⟩,⟨Z2326,(R (R Z7132 u54 54) u118 118),(R (R Z7798 u54 54) u118 118),Z2326⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z3054,(R (R (R Z7365 u54 54) u75 75) u118 118),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3670,Z7562,(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6973 u85 85),(R (R (R Z7678 u54 54) u85 85) u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u112 Z2385 112),Z7206,(R (R Z7843 u54 54) u118 118),(R u112 Z2385 112)⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z3262,(R Z7393 u75 75),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3842,(R Z7590 u83 83),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2170,Z7044,(R Z7711 u89 89),Z2170⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7303 u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R u113 Z2551 113),(R (R Z7308 u75 75) u85 85),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1161,(R u112 (R u96 Z3310 96) 112),(R Z7419 u83 83),Z1161⟩,⟨Z1846,Z3868,(R (R (R Z7607 u54 54) u83 83) u118 118),Z1846⟩,⟨Z2182,(R (R Z7056 u75 75) u85 85),(R Z7732 u89 89),Z2182⟩⟩,⟨⟨Z459,(R u49 Z2700 49),(R (R (R Z7332 u75 75) u85 85) u89 89),Z459⟩,⟨Z1371,Z3500,Z7452,Z1371⟩,⟨(R Z1950 u54 54),Z6892,(R Z7630 u83 83),(R Z1950 u54 54)⟩,⟨(R Z2241 u75 75),(R Z7098 u83 83),(R (R Z7771 u54 54) u118 118),(R Z2241 u75 75)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R u113 Z2927 113),(R (R Z7349 u75 75) u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1549 96),Z3615,(R (R Z7526 u54 54) u118 118),(R u96 Z1549 96)⟩,⟨Z2020,(R Z6931 u75 75),(R (R (R Z7655 u54 54) u85 85) u118 118),Z2020⟩,⟨Z2333,Z7152,(R (R Z7811 u54 54) u118 118),Z2333⟩⟩,⟨⟨(R u68 Z1031 68),(R Z3131 u57 57),(R Z7373 u75 75),(R u68 Z1031 68)⟩,⟨(R Z1759 u97 97),Z3704,(R (R (R (R Z7573 u54 54) u83 83) u85 85) u118 118),(R Z1759 u97 97)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6985 u89 89),(R Z7690 u89 89),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u112 Z2429 112),(R Z7229 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),(R u113 Z2558 113),(R Z7313 u75 75),(R u68 Z185 68)⟩,⟨Z1255,Z3375,(R Z7424 u85 85),Z1255⟩,⟨(R u68 Z1853 68),Z3875,(R Z7611 u83 83),(R u68 Z1853 68)⟩,⟨Z2203,(R (R (R Z7063 u54 54) u75 75) u118 118),Z7737,Z2203⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z2787,(R (R Z7336 u75 75) u85 85),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z3517,(R (R Z7482 u54 54) u118 118),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R Z1974 u118 118),(R Z6917 u75 75),(R (R Z7635 u85 85) u89 89),(R Z1974 u118 118)⟩,⟨(R u112 Z2279 112),(R (R Z7107 u85 85) u89 89),(R (R Z7777 u54 54) u118 118),(R u112 Z2279 112)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2965,(R Z7353 u75 75),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1607 96),Z3637,(R (R Z7541 u54 54) u118 118),(R u96 Z1607 96)⟩,⟨(R u112 Z2058 112),Z6939,(R Z7659 u85 85),(R u112 Z2058 112)⟩,⟨Z2340,(R (R Z7164 u54 54) u118 118),(R (R Z7823 u54 54) u118 118),Z2340⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z3210 u118 118),(R Z7377 u75 75),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1763 u66 66) u97 97),Z3767,(R (R Z7577 u83 83) u85 85),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2136,Z7006,(R Z7698 u89 89),Z2136⟩,⟨(R u112 Z2472 112),(R (R Z7294 u75 75) u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z2677 u115 115),(R (R Z7323 u75 75) u83 83),(R u69 (R u65 Z225 65) 69)⟩,⟨Z1307,Z3446,(R Z7433 u85 85),Z1307⟩,⟨Z1871,Z5662,(R (R (R Z7618 u54 54) u83 83) u118 118),Z1871⟩,⟨Z2223,(R Z7067 u75 75),(R (R Z7743 u54 54) u118 118),Z2223⟩⟩,⟨⟨(R u3 Z532 3),(R Z2839 u115 115),(R (R Z7340 u75 75) u85 85),(R u3 Z532 3)⟩,⟨Z1483,Z3525,(R (R (R Z7496 u54 54) u83 83) u118 118),Z1483⟩,⟨Z1990,(R Z6922 u75 75),(R Z7643 u85 85),Z1990⟩,⟨Z2313,(R Z7121 u89 89),(R (R Z7788 u54 54) u118 118),Z2313⟩⟩,⟨⟨(R u3 Z942 3),(R (R Z3020 u51 51) u57 57),(R Z7362 u75 75),(R u3 Z942 3)⟩,⟨(R u96 Z1649 96),Z3665,(R (R Z7557 u54 54) u118 118),(R u96 Z1649 96)⟩,⟨(R u112 Z2070 112),(R (R (R Z6966 u54 54) u83 83) u118 118),(R (R (R Z7668 u54 54) u85 85) u118 118),(R u112 Z2070 112)⟩,⟨(R u112 Z2375 112),(R (R (R Z7183 u54 54) u75 75) u118 118),Z7832,(R u112 Z2375 112)⟩⟩,⟨⟨Z1101,Z3251,(R (R (R Z7388 u54 54) u75 75) u118 118),Z1101⟩,⟨Z1796,Z3774,(R (R Z7584 u83 83) u89 89),Z1796⟩,⟨Z2167,(R (R Z7017 u54 54) u118 118),(R Z7705 u89 89),Z2167⟩,⟨(R u112 Z2478 112),(R Z7298 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u49 Z2693 49),(R (R (R (R Z7327 u54 54) u75 75) u83 83) u118 118),(R u69 (R u65 Z238 65) 69)⟩,⟨Z1327,Z3493,(R (R (R Z7439 u54 54) u89 89) u118 118),Z1327⟩,⟨(R u69 Z1901 69),(R (R (R Z6430 u54 54) u83 83) u118 118),(R (R (R Z7625 u54 54) u83 83) u118 118),(R u69 Z1901 69)⟩,⟨Z2232,(R (R Z7077 u54 54) u118 118),(R (R Z7760 u54 54) u118 118),Z2232⟩⟩,⟨⟨Z671,(R Z2890 u118 118),(R (R Z7345 u75 75) u89 89),Z671⟩,⟨(R (R Z1517 u85 85) u89 89),Z3559,(R (R (R Z7507 u54 54) u85 85) u118 118),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2014,(R Z6926 u75 75),(R Z7651 u85 85),Z2014⟩,⟨Z2327,Z7136,Z7802,Z2327⟩⟩,⟨⟨Z989,Z3100,(R Z7369 u75 75),Z989⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3677,(R (R (R Z7567 u83 83) u85 85) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6975 u85 85),(R (R (R Z7681 u54 54) u85 85) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u112 Z2386 112),(R (R Z7210 u54 54) u118 118),(R (R Z7845 u54 54) u118 118),(R u112 Z2386 112)⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R u48 (R u32 Z3280 32) 48),(R Z7395 u75 75),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3852,(R (R (R Z7592 u54 54) u83 83) u118 118),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2171,(R (R Z7048 u54 54) u118 118),(R (R (R Z7713 u54 54) u89 89) u118 118),Z2171⟩,⟨(R u113 Z2507 113),(R Z7304 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R u113 Z2552 113),(R (R Z7309 u75 75) u89 89),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1236 96),Z3322,(R Z7420 u83 83),(R u96 Z1236 96)⟩,⟨Z1847,Z3869,(R Z7608 u83 83),Z1847⟩,⟨Z2184,(R Z7059 u75 75),Z7733,Z2184⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R u113 Z2718 113),(R (R Z7333 u75 75) u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨Z1374,Z3501,(R (R Z7456 u54 54) u118 118),Z1374⟩,⟨Z1951,Z6894,(R Z7632 u83 83),Z1951⟩,⟨(R u112 Z2269 112),(R Z7100 u83 83),Z7773,(R u112 Z2269 112)⟩⟩,⟨⟨Z883,(R u113 Z2930 113),(R (R Z7350 u75 75) u89 89),Z883⟩,⟨(R u96 Z1556 96),Z3632,(R (R Z7534 u54 54) u118 118),(R u96 Z1556 96)⟩,⟨Z2021,(R Z6934 u85 85),(R Z7656 u85 85),Z2021⟩,⟨Z2334,(R (R Z7153 u54 54) u118 118),Z7813,Z2334⟩⟩,⟨⟨Z1044,Z3152,(R Z7374 u75 75),Z1044⟩,⟨(R (R Z1760 u66 66) u97 97),Z3756,(R (R Z7574 u83 83) u85 85),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R (R Z6987 u54 54) u89 89) u118 118),(R (R (R Z7692 u54 54) u89 89) u118 118),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u112 Z2432 112),(R Z7235 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),(R (R Z2649 u50 50) u51 51),(R (R (R Z7315 u54 54) u75 75) u118 118),(R u68 Z187 68)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z3415,(R Z7425 u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u68 Z1854 68),Z4802,(R Z7612 u83 83),(R u68 Z1854 68)⟩,⟨Z2204,(R Z7064 u75 75),Z7738,Z2204⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2807,(R (R Z7337 u75 75) u85 85),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z3521,Z7484,(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R Z1976 u118 118),(R Z6918 u75 75),(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),(R Z1976 u118 118)⟩,⟨(R u112 Z2281 112),(R Z7109 u85 85),Z7779,(R u112 Z2281 112)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z2970 u50 50) u57 57),(R Z7356 u75 75),(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1642 32),Z3639,Z7545,(R u32 Z1642 32)⟩,⟨(R u112 Z2061 112),Z6945,(R Z7660 u85 85),(R u112 Z2061 112)⟩,⟨Z2345,(R (R Z7166 u54 54) u118 118),(R (R Z7824 u54 54) u118 118),Z2345⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z3211,(R (R (R Z7378 u54 54) u75 75) u118 118),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1765,Z3769,(R (R Z7580 u83 83) u89 89),Z1765⟩,⟨Z2144,Z7008,(R (R (R Z7700 u54 54) u89 89) u118 118),Z2144⟩,⟨(R u112 Z2473 112),(R (R Z7295 u75 75) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z2678 u115 115),(R (R Z7324 u75 75) u83 83),(R u69 (R u65 Z227 65) 69)⟩,⟨Z1315,Z3452,(R Z7434 u89 89),Z1315⟩,⟨(R (R Z1894 u5 5) u33 33),Z5695,(R Z7619 u83 83),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2226,(R Z7069 u83 83),Z7747,Z2226⟩⟩,⟨⟨(R Z614 u75 75),Z2840,(R (R Z7341 u75 75) u85 85),(R Z614 u75 75)⟩,⟨Z1484,Z3533,(R Z7499 u83 83),Z1484⟩,⟨Z2004,(R Z6923 u75 75),(R Z7645 u85 85),Z2004⟩,⟨Z2314,(R (R (R Z7123 u54 54) u89 89) u118 118),(R (R Z7790 u54 54) u118 118),Z2314⟩⟩,⟨⟨(R u3 Z944 3),(R (R Z3021 u51 51) u57 57),(R Z7363 u75 75),(R u3 Z944 3)⟩,⟨(R u96 Z1652 96),Z3666,(R (R Z7558 u54 54) u118 118),(R u96 Z1652 96)⟩,⟨(R u112 Z2073 112),(R Z6969 u83 83),(R Z7669 u85 85),(R u112 Z2073 112)⟩,⟨(R u112 Z2376 112),(R Z7186 u75 75),(R (R Z7834 u54 54) u118 118),(R u112 Z2376 112)⟩⟩,⟨⟨(R Z1121 u54 54),Z3258,(R (R (R Z7390 u54 54) u75 75) u118 118),(R Z1121 u54 54)⟩,⟨(R (R Z1812 u97 97) u115 115),Z3794,(R (R Z7586 u83 83) u89 89),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2168,(R (R Z7030 u54 54) u118 118),(R (R (R Z7707 u54 54) u89 89) u118 118),Z2168⟩,⟨(R u112 Z2481 112),(R Z7301 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩⟩,⟨⟨⟨Z247,(R u49 Z2694 49),(R (R Z7328 u75 75) u83 83),Z247⟩,⟨Z1347,Z3495,(R Z7442 u89 89),Z1347⟩,⟨(R Z1918 u97 97),(R (R (R Z6432 u54 54) u83 83) u118 118),(R Z7627 u83 83),(R Z1918 u97 97)⟩,⟨(R Z2238 u75 75),(R Z7082 u83 83),(R (R Z7762 u54 54) u118 118),(R Z2238 u75 75)⟩⟩,⟨⟨Z676,(R Z2892 u118 118),(R (R Z7346 u75 75) u89 89),Z676⟩,⟨(R (R Z1518 u85 85) u89 89),Z3560,(R Z7511 u85 85),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2015,(R (R (R Z6927 u54 54) u75 75) u118 118),(R Z7652 u85 85),Z2015⟩,⟨Z2328,Z7137,Z7804,Z2328⟩⟩,⟨⟨Z993,Z3101,(R Z7370 u75 75),Z993⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3697,(R (R Z7568 u83 83) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6978 u85 85),(R Z7682 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u112 Z2388 112),(R (R Z7215 u83 83) u85 85),(R (R Z7846 u54 54) u118 118),(R u112 Z2388 112)⟩⟩,⟨⟨Z1148,(R u112 (R u96 Z3300 96) 112),(R (R Z7412 u83 83) u89 89),Z1148⟩,⟨Z1818,Z3854,(R Z7595 u83 83),Z1818⟩,⟨Z2172,(R Z7053 u75 75),(R (R (R Z7718 u54 54) u89 89) u118 118),Z2172⟩,⟨(R u113 Z2508 113),(R Z7305 u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11929 ok11929)
