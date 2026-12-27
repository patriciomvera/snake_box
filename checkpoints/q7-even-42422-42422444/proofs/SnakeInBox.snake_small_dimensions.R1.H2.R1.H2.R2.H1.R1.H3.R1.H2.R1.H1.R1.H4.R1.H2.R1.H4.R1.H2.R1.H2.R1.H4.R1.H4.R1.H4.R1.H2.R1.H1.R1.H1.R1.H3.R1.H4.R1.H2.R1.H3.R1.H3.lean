import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s27418 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 5829873772398985314328) (lf 1204357) (lf 1204357)) (node (lf 131403519221927) (lf 130853025095718) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948559) (lf 137452510674964) (lf 16174948559) (lf 16174948559)) (lf 9150688575524852891828)) (node (node (lf 113261375783055) (lf 9150566931048665137180) (lf 113261375783055) (lf 113261375783055)) (node (lf 65424633258023) (lf 9076437672385918910476) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577650899) (lf 7748380198661611896868) (lf 16577650899) (lf 16577650899)) (lf 9445881521099197104318)) (node (node (lf 1253401) (lf 9298276004821570879540) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 9002677718788222386190) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 137452510822438) (lf 8523604059) (lf 8523604059)) (lf 3195187)) (node (node (lf 160531650773029) (lf 141300801323022) (lf 160531650773029) (lf 160531650773029)) (node (lf 12101532535098593321028) (lf 137452510625806) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1117024664621449384) (lf 9003056051943247773766) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3309941))) (node (node (node (lf 581671) (lf 6715326497336932417564) (lf 581671) (lf 581671)) (node (lf 11879702701) (lf 1044942876494856260) (lf 11879702701) (lf 11879702701)) (node (lf 133605361377491) (lf 9076536759274302636058) (lf 133605361377491) (lf 133605361377491)) (lf 1117028513516011702)) (node (node (lf 10403094675) (lf 7379517371482252951582) (lf 10403094675) (lf 10403094675)) (node (lf 3825541145) (lf 6125057699778824273932) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 7748524313849688014884) (lf 14564384921) (lf 14564384921)) (lf 3416479)) (node (node (lf 1270064576834289691) (lf 8043735281518988918842) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 516153) (lf 6567779558648170446862) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 7748524321546269409330) (lf 17114587295) (lf 17114587295)) (lf 3522881)) (node (node (lf 100617059377319) (lf 111061480144916) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443769540) (lf 6567734525950431543316) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203907735727) (lf 135255903780982) (lf 140203907735727) (lf 140203907735727)) (lf 3219847))) (node (node (node (lf 1155085) (lf 8043555121041219354652) (lf 1155085) (lf 1155085)) (node (lf 133603213631667) (lf 115462278226002) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311307530437) (lf 1125997773712670746) (lf 119311307530437) (lf 119311307530437)) (lf 9445854497302006923448)) (node (node (lf 1243039680132481045) (lf 8043735266125826129950) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685107379) (lf 909824990659362828) (lf 12685107379) (lf 12685107379)) (node (lf 138003542139035) (lf 137454926725156) (lf 138003542139035) (lf 138003542139035)) (lf 3227925)) (node (node (lf 85837127663781805736280076) (lf 9372081028500401651824) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 9002758783581515202574) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 9076897060438632464434) (lf 1777873) (lf 1777873)) (lf 3539279)) (node (node (lf 128104984289447) (lf 945844442769276954) (lf 128104984289447) (lf 128104984289447)) (node (lf 990904631520952460) (lf 9002749779680795328532) (lf 990904631520952460) (lf 990904631520952460)) (lf 1153054011328954544) (lf 878304192388087836))) (node (node (node (lf 918820095555379332) (lf 7896044218846057807900) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702322573461) (lf 141303620681844) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 1044946174559977498) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566525)) (node (node (lf 7822230220957885309060) (lf 7527172396562072010796) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074909) (lf 1107996568403755020) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 1071964474594328614) (lf 6241869853) (lf 6241869853)) (lf 3490079)) (node (node (lf 12819095695) (lf 141303217225740) (lf 12819095695) (lf 12819095695)) (node (lf 7822338331541218279556) (lf 1071964472983715854) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099005867796758692) (lf 1099009164116394052) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3408225)) (node (node (lf 1523886) (lf 1044925284308811812) (lf 1523886) (lf 1523886)) (node (lf 122609439662223) (lf 9076599806370551054356) (lf 122609439662223) (lf 122609439662223)) (lf 1675407239156768820) (lf 7379382255796850196496)))) (node (node (node (node (lf 1155205) (lf 6862900447727854010392) (lf 1155205) (lf 1155205)) (node (lf 16040452263) (lf 141304022745126) (lf 16040452263) (lf 16040452263)) (node (lf 14027432081) (lf 1071984264595963924) (lf 14027432081) (lf 14027432081)) (lf 69827109511223)) (node (node (lf 44531361898509) (lf 6862945487022662680606) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669479) (lf 6567707499954620760076) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 9076545771971115532324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056893)) (node (node (lf 1253525) (lf 9371864823832450269238) (lf 1253525) (lf 1253525)) (node (lf 8523341855) (lf 6125012664882062114830) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 1126015366704283686) (lf 8523604047) (lf 8523604047)) (lf 3326259)) (node (node (lf 95119098552453) (lf 141303217242126) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512069) (lf 9076743918260092289038) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052578913616040) (lf 9076897071433748742214) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3252619))) (node (node (node (lf 11342651525) (lf 7600770212876601507868) (lf 11342651525) (lf 11342651525)) (node (lf 11879686313) (lf 1098986072023400516) (lf 11879686313) (lf 11879686313)) (node (lf 8929188018558074372242) (lf 7305658335394219212826) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 66528440393833)) (node (node (lf 1466515) (lf 7527109338470707314718) (lf 1466515) (lf 1466515)) (node (lf 12416639145) (lf 1071946880663191564) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 9076689887159191650340) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 837756402579759250) (lf 9150566947541339553850) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 7748371179367729233934) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 9076689894855773044786) (lf 1056857) (lf 1056857)) (lf 3227973)) (node (node (lf 12215238823) (lf 130852689444884) (lf 12215238823) (lf 12215238823)) (node (lf 119860593516738) (lf 8559982885914686996500) (lf 119860593516738) (lf 119860593516738)) (node (lf 139654084812974) (lf 137455463907446) (lf 139654084812974) (lf 139654084812974)) (lf 3473789))) (node (node (node (lf 42334217805837) (lf 8043564128240474112028) (lf 42334217805837) (lf 42334217805837)) (node (lf 1089973376486105234) (lf 15973564577) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 134704470319301) (lf 1071964473789022234) (lf 134704470319301) (lf 134704470319301)) (lf 140204713140411)) (node (node (lf 99516339626131) (lf 9298140884738121613342) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819325107) (lf 1071964472849498124) (lf 12819325107) (lf 12819325107)) (node (lf 138003676356763) (lf 7305712385186817523750) (lf 138003676356763) (lf 138003676356763)) (lf 3375385)) (node (node (lf 8117414157133615939732) (lf 725157614727577612) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 7305712371992677990414) (lf 1663171) (lf 1663171)) (node (lf 1712289) (lf 1071965576119238724) (lf 1712289) (lf 1712289)) (lf 3277139)) (node (node (lf 11879653541) (lf 141303217340442) (lf 11879653541) (lf 11879653541)) (node (lf 1504253957890424846) (lf 909818394126368788) (lf 1504253957890424846) (lf 1504253957890424846)) (lf 16443662515) (lf 981891931754414110))) (node (node (node (lf 1171471) (lf 9297996768450533867548) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 1108019659557224564) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641470535) (lf 137452510724122) (lf 52232641470535) (lf 52232641470535)) (lf 1153060609606975676)) (node (node (lf 12282224793) (lf 8043618181331607306286) (lf 12282224793) (lf 12282224793)) (node (lf 12685107373) (lf 9003056020057410568204) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 909835987520634918) (lf 14832853205) (lf 14832853205)) (lf 3309861)) (node (node (lf 1318945) (lf 725160913396727822) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 909835985910022158) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 945866985710436422) (lf 66527500509225) (lf 66527500509225)) (lf 3514795)) (node (node (lf 11879686309) (lf 1098968479837356068) (lf 11879686309) (lf 11879686309)) (node (lf 8781587041621250719886) (lf 1071964473386369044) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 139104664576181) (lf 7379400270195359711248)))) (node (node (node (node (lf 10000375941) (lf 7379517368183718068248) (lf 10000375941) (lf 10000375941)) (node (lf 131404458746023) (lf 945853789087875122) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 137454926594068) (lf 1728595) (lf 1728595)) (lf 1684415537855774774)) (node (node (lf 10035389090458612408332) (lf 8043555122140730982430) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16577388723) (lf 8559955859918876213260) (lf 16577388723) (lf 16577388723)) (node (lf 8120901717) (lf 1071954578855313444) (lf 8120901717) (lf 8120901717)) (lf 2105597)) (node (node (lf 14564139161) (lf 9371909859828724056118) (lf 14564139161) (lf 14564139161)) (node (lf 12819325087) (lf 909811796653850638) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 1108016361357885478) (lf 14967070927) (lf 14967070927)) (lf 3506491)) (node (node (lf 125906229502117) (lf 141304022548494) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 1126027459721756686) (lf 15638012103) (lf 15638012103)) (node (lf 1024077) (lf 1098993771356258386) (lf 1024077) (lf 1024077)) (lf 3375481))) (node (node (node (lf 13490135185) (lf 8855148809891132719132) (lf 13490135185) (lf 13490135185)) (node (lf 1466419) (lf 111063963279430) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 1071947981114359834) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955258445145505848)) (node (node (lf 14161436819) (lf 8043618172535514284062) (lf 14161436819) (lf 14161436819)) (node (lf 12416622745) (lf 7305658327697637818380) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 130855441039396) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 981886983952621714) (lf 8855392028460266979400) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548473) (lf 9076536752677232869390) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 130855441154098) (lf 1827033) (lf 1827033)) (lf 3211591)) (node (node (lf 57727112241189) (lf 1107974028952256532) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082829) (lf 6125057704176870785044) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 1108016364310675538) (lf 1974385) (lf 1974385)) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 8043591149838238384156) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412517) (lf 130855977885778) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307415701) (lf 909835986715328538) (lf 119311307415701) (lf 119311307415701)) (lf 138005018534075)) (node (node (lf 117110136316053) (lf 9371765736944066543656) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845856947) (lf 1071965572361142284) (lf 16845856947) (lf 16845856947)) (node (lf 138003407790235) (lf 1071954578989531174) (lf 138003407790235) (lf 138003407790235)) (lf 3490073)) (node (node (lf 34636696870927) (lf 1157515273583230988) (lf 34636696870927) (lf 34636696870927)) (node (lf 178125984563269) (lf 1071954577378918414) (lf 178125984563269) (lf 178125984563269)) (node (lf 1990851) (lf 1044946177378549828) (lf 1990851) (lf 1990851)) (lf 3359063)) (node (node (lf 15637815465) (lf 137449759260698) (lf 15637815465) (lf 15637815465)) (node (lf 114912858267791) (lf 9002758786880050085908) (lf 114912858267791) (lf 114912858267791)) (lf 16846315731) (lf 878304193998700596))) (node (node (node (lf 43432789811215) (lf 8043681221830785957916) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424759956) (lf 6567680478356856487948) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384979) (lf 9076843004048964386842) (lf 14564384979) (lf 14564384979)) (lf 1720445434923499582)) (node (node (lf 14429708435) (lf 7822320306140008218676) (lf 14429708435) (lf 14429708435)) (node (lf 12685058205) (lf 6124985643284297842702) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 9002902911963730853926) (lf 14832804045) (lf 14832804045)) (lf 3260711)) (node (node (lf 270353) (lf 801729253887852558) (lf 270353) (lf 270353)) (node (lf 963883583378350274) (lf 9002902898769591320590) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 132506789388489) (lf 1107996572296069190) (lf 132506789388489) (lf 132506789388489)) (lf 3342697)) (node (node (lf 12684992653) (lf 141304022728740) (lf 12684992653) (lf 12684992653)) (node (lf 5436465169) (lf 1071965572898013204) (lf 5436465169) (lf 5436465169)) (lf 136905641205973) (lf 7379409277394614468624)))) (node (node (node (node (lf 13221666949) (lf 6198817663272125448220) (lf 13221666949) (lf 13221666949)) (node (lf 3288702993) (lf 1157560356110778418) (lf 3288702993) (lf 3288702993)) (node (lf 185823505596499) (lf 909817295017377818) (lf 185823505596499) (lf 185823505596499)) (lf 140204310421719)) (node (node (lf 11879456909) (lf 6862999530218191224862) (lf 11879456909) (lf 11879456909)) (node (lf 3825655833) (lf 7231817308207136849932) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 8560172045895129923620) (lf 8120901657) (lf 8120901657)) (lf 3219847)) (node (node (lf 50031738724379) (lf 9372080996614564446262) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 9002704740385986658318) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 7305793456577180106802) (lf 17114587351) (lf 17114587351)) (lf 3408193)) (node (node (lf 1026919682631049348) (lf 1157516373631746068) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564270277) (lf 9076897040647423164430) (lf 14564270277) (lf 14564270277)) (node (lf 8389533741) (lf 1099005865984163944) (lf 8389533741) (lf 8389533741)) (lf 3473785))) (node (node (node (lf 109961364504708) (lf 7379454319987958022172) (lf 109961364504708) (lf 109961364504708)) (node (lf 168229171789875) (lf 1157540566243360838) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327672045589) (lf 7305712378589747757082) (lf 64327672045589) (lf 64327672045589)) (lf 136905775554745)) (node (node (lf 46732801155093) (lf 9371783745845017919518) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 1071947980174835724) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154291458074) (lf 1071972171041620004) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3457297)) (node (node (lf 51129237069845) (lf 9372081008709192351820) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515681) (lf 7305658328797149446158) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 1071972171981144114) (lf 1810649) (lf 1810649)) (lf 3457353)) (node (node (lf 101716168335525) (lf 747686059164614682) (lf 101716168335525) (lf 101716168335525)) (node (lf 990906280989769924) (lf 909817294614724628) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1153054011731804368) (lf 137454927282280) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3506559))) (node (node (node (lf 112710479093893) (lf 8043600157037493141532) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973740197) (lf 141303217979496) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 9002902905366661087258) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135045111048782010)) (node (node (lf 7822122132367603810436) (lf 7822230229749414133804) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094124085) (lf 945866981818122252) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 7305793449980110340134) (lf 1810525) (lf 1810525)) (lf 3293467)) (node (node (lf 10551960966121102983182) (lf 891801246301208588) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 125907840344261) (lf 7305793436785970806798) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 137452511068228) (lf 15638241445) (lf 15638241445)) (lf 3473755)) (node (node (lf 12483674284) (lf 882795697723179044) (lf 12483674284) (lf 12483674284)) (node (lf 131406606491851) (lf 909824991196233748) (lf 131406606491851) (lf 131406606491851)) (lf 68727597867093) (lf 981891933633462330))) (node (node (node (lf 113811198713999) (lf 8043735265026314502172) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499191) (lf 7748272099076415275020) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 6567788577942053109796) (lf 122609976631495) (lf 122609976631495)) (lf 140204578889967)) (node (node (lf 117658348617874) (lf 9298113875234985246772) (lf 117658348617874) (lf 117658348617874)) (node (lf 4228341815) (lf 909808498118918158) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 1044946175365283878) (lf 14832738461) (lf 14832738461)) (lf 3506473)) (node (node (lf 1319057) (lf 1157533965415399438) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 1044946173754671118) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 9002956972751445442630) (lf 136905372803241) (lf 136905372803241)) (lf 3506545)) (node (node (lf 11142112670088899641358) (lf 1157533967026012198) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965201) (lf 1044946174157324308) (lf 7583965201) (lf 7583965201)) (lf 139104664330421) (lf 9371765723749927010320))))) (node (node (node (node (node (lf 1597573) (lf 6862891440528599253016) (lf 1597573) (lf 1597573)) (node (lf 131403519221903) (lf 141303217438758) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448465) (lf 8560235087493820203028) (lf 14027448465) (lf 14027448465)) (lf 9298276040562678857908)) (node (node (lf 927837191354318991) (lf 9298140883638609985564) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11437512784544570728486) (lf 5682263784414951669772) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804653068487) (lf 8560036937906308562980) (lf 135804653068487) (lf 135804653068487)) (lf 9445881518900173848766)) (node (node (lf 10330573028833030774804) (lf 9372062981116543303732) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341879) (lf 9076464695083194810382) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 8560235097389424853030) (lf 6376087583) (lf 6376087583)) (lf 3227955)) (node (node (lf 160532187643941) (lf 945844441963970574) (lf 160532187643941) (lf 160532187643941)) (node (lf 114912455614661) (lf 8560235084195285319694) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992018976014504) (lf 1099009164250611782) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342709))) (node (node (node (lf 10268844165) (lf 6862900449926877265948) (lf 10268844165) (lf 10268844165)) (node (lf 11879702697) (lf 1157552660737228868) (lf 11879702697) (lf 11879702697)) (node (lf 133605092909203) (lf 1125990077131161626) (lf 133605092909203) (lf 133605092909203)) (lf 1144050661371592886)) (node (node (lf 12013707411) (lf 8043600158137004769310) (lf 12013707411) (lf 12013707411)) (node (lf 8120639529) (lf 7305649320498383061004) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 8560181053094384680996) (lf 14564368585) (lf 14564368585)) (lf 3449251)) (node (node (lf 120407060603027) (lf 9150539925943575281722) (lf 120407060603027) (lf 120407060603027)) (node (lf 516145) (lf 7231862345302922264590) (lf 516145) (lf 516145)) (node (lf 778329) (lf 8560181060790966075442) (lf 778329) (lf 778329)) (lf 3547567)) (node (node (lf 100067236446375) (lf 945844442366623764) (lf 100067236446375) (lf 100067236446375)) (node (lf 120410416455883) (lf 7231817312605183361044) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507191861423) (lf 16779165898) (lf 132507191861423) (lf 132507191861423)) (lf 3375485))) (node (node (node (lf 24740957921293) (lf 6862972507520915324956) (lf 24740957921293) (lf 24740957921293)) (node (lf 837769598330101906) (lf 127556905664545) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 134704738771155) (lf 7305793443383040573466) (lf 134704738771155) (lf 134704738771155)) (lf 9445854496202495295672)) (node (node (lf 1243039680132513813) (lf 8043744273325080887326) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 138001394393267) (lf 1071954577244700684) (lf 138001394393267) (lf 138001394393267)) (node (lf 122610245066955) (lf 9076897052742051069988) (lf 122610245066955) (lf 122610245066955)) (lf 3277077)) (node (node (lf 85837127663781805736230924) (lf 88520216551438) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9445588753034933305504) (lf 9076545759876487626766) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 909835989533900868) (lf 2105561) (lf 2105561)) (lf 3293521)) (node (node (lf 12416524455) (lf 1044923634571608090) (lf 12416524455) (lf 12416524455)) (node (lf 990906280989720716) (lf 6567788569145960087572) (lf 990906280989720716) (lf 990906280989720716)) (lf 16577896691) (lf 954870333855924252))) (node (node (node (lf 918828891648401540) (lf 8043618171436002656284) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973625493) (lf 141303754899574) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 130855440957466) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 14020102025498824769596)) (node (node (lf 10671562899) (lf 7822320301741961707564) (lf 10671562899) (lf 10671562899)) (node (lf 8389107765) (lf 137452510609420) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 9002893904764476096550) (lf 8389369941) (lf 8389369941)) (lf 3178789)) (node (node (lf 14966579343) (lf 1098966829160628236) (lf 14966579343) (lf 14966579343)) (node (lf 8412634141899923931268) (lf 9002893891570336563214) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1108016363371151428) (lf 1908841) (lf 1908841)) (lf 3440993)) (node (node (lf 1417261) (lf 1157552658589745188) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 7305793440084505690132) (lf 131405532684431) (lf 131405532684431)) (lf 1675405039931916340) (lf 5829873768000938803216)))) (node (node (node (node (lf 1220741) (lf 7379409281792660979736) (lf 1220741) (lf 1220741)) (node (lf 12819226767) (lf 882803394304573490) (lf 12819226767) (lf 12819226767)) (node (lf 16174948553) (lf 9003056024455457079316) (lf 16174948553) (lf 16174948553)) (lf 66528440148023)) (node (node (lf 10035244966473436872716) (lf 7379454321087469649950) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16577405111) (lf 7231790286609372577804) (lf 16577405111) (lf 16577405111)) (node (lf 5973401673) (lf 1125991177313894436) (lf 5973401673) (lf 5973401673)) (lf 1056889)) (node (node (lf 1515673) (lf 9150539923744552026166) (lf 1515673) (lf 1515673)) (node (lf 96114251522628260181950494) (lf 6567734522651896659982) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6375989279) (lf 1071984265803923494) (lf 6375989279) (lf 6375989279)) (lf 3391797)) (node (node (lf 125905692598437) (lf 1098966829294845966) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399367) (lf 1126015365093670926) (lf 14027399367) (lf 14027399367)) (node (lf 1024113) (lf 1126034060549718086) (lf 1024113) (lf 1024113)) (lf 3277175))) (node (node (node (lf 13490135173) (lf 7822131141761518780444) (lf 13490135173) (lf 13490135173)) (node (lf 11879686289) (lf 1157559257807093828) (lf 11879686289) (lf 11879686289)) (node (lf 8929206032956583854226) (lf 909818394529021978) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 66528440393817)) (node (node (lf 1728659) (lf 7600896314765679738910) (lf 1728659) (lf 1728659)) (node (lf 12416639129) (lf 1125990076191637516) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 1126008769500200996) (lf 14564270233) (lf 14564270233)) (lf 3178765)) (node (node (lf 981871590655615122) (lf 9298140900131284402234) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564849) (lf 8560027918612425900046) (lf 1564849) (lf 1564849)) (node (lf 729121) (lf 1126008770439725106) (lf 729121) (lf 729121)) (lf 3260741)) (node (node (lf 1384489) (lf 141303217291284) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1071941383641841684) (lf 1679437) (lf 1679437)) (node (lf 131957436039342) (lf 1071984268756713554) (lf 131957436039342) (lf 131957436039342)) (lf 3506557))) (node (node (node (lf 1206988891270283277) (lf 6862999529118679597084) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1089973376620322962) (lf 17248927946) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 117112149942421) (lf 9002893898167406329882) (lf 117112149942421) (lf 117112149942421)) (lf 140204578857179)) (node (node (lf 117110136283283) (lf 9371927861033094037534) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819325083) (lf 909835985775804428) (lf 12819325083) (lf 12819325083)) (node (lf 138003407855819) (lf 909824992404193318) (lf 138003407855819) (lf 138003407855819)) (lf 3408153)) (node (node (lf 8117414157133615939724) (lf 725160913262510092) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 909824990793580558) (lf 1728707) (lf 1728707)) (node (lf 9445732885817342951584) (lf 9002902928456405270596) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293523)) (node (node (lf 12416524453) (lf 1098966830100152346) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300615) (lf 7748380189865518874644) (lf 114912858300615) (lf 114912858300615)) (lf 16846348531) (lf 918841537642201128))) (node (node (node (lf 2080514063) (lf 9371783744745506291740) (lf 2080514063) (lf 2080514063)) (node (lf 134702322458773) (lf 5460875833932270125068) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 8560235090792355086362) (lf 65426781003847) (lf 65426781003847)) (lf 1153060609606779068)) (node (node (lf 14429708441) (lf 7822239241346715402292) (lf 14429708441) (lf 14429708441)) (node (lf 12685107357) (lf 1108016359613054988) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 7748524314949199642662) (lf 14832853197) (lf 14832853197)) (lf 3326245)) (node (node (lf 270367) (lf 738678859104550926) (lf 270367) (lf 270367)) (node (lf 5839069255) (lf 7748524301755060109326) (lf 5839069255) (lf 5839069255)) (node (lf 1621361844068098088) (lf 1044946177512767558) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3539297)) (node (node (lf 11879686285) (lf 1157559255659610148) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092566125297806) (lf 909835986312675348) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104933028069) (lf 7822122127965194256400)))) (node (node (node (node (lf 11074117765) (lf 9371765728147973521432) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 130853830402098) (lf 131403384938639) (lf 131403384938639)) (node (lf 1522266157846528083) (lf 1126034057194274836) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204444672215)) (node (node (lf 9731956877) (lf 6862972508620426952734) (lf 9731956877) (lf 9731956877)) (node (lf 12819292327) (lf 1071938084570038284) (lf 12819292327) (lf 12819292327)) (node (lf 5973385241) (lf 9076599815166644076580) (lf 5973385241) (lf 5973385241)) (lf 2105593)) (node (node (lf 1269787) (lf 9372026953419035902006) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 7748326143371455447054) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 137454926741542) (lf 17114587355) (lf 17114587355)) (lf 3244351)) (node (node (lf 810742502202318980) (lf 725164212334313492) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128107132035269) (lf 1099009160492515342) (lf 128107132035269) (lf 128107132035269)) (node (lf 1024045) (lf 1108000970611015762) (lf 1024045) (lf 1024045)) (lf 3408249))) (node (node (node (lf 13490266257) (lf 9150296715071022415900) (lf 13490266257) (lf 13490266257)) (node (lf 32439284441139) (lf 111063963017286) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 9076545766473557393434) (lf 46734814781461) (lf 46734814781461)) (lf 113643749955257345633878072)) (node (node (lf 1220629) (lf 8855274911780210950174) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 909818393589497868) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278171) (lf 1098989370759610404) (lf 51133398278171) (lf 51133398278171)) (lf 3326221)) (node (node (lf 1286173) (lf 9298113886230101524552) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 1125990076325855246) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 1098989371699134514) (lf 1827025) (lf 1827025)) (lf 3260743)) (node (node (lf 10920724719606218145828) (lf 1157560354097512468) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 121509793849541) (lf 6567779561946705330196) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161131920359472) (lf 137454927102034) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3408255))) (node (node (node (lf 112710479126669) (lf 9297969746852769595420) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412501) (lf 141303217799250) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 7748524308352129875994) (lf 134705007206597) (lf 134705007206597)) (lf 1144052860663513306)) (node (node (lf 99516339626117) (lf 8043618178033072422952) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001260109979) (lf 9002902897670079692812) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 9002812839971183280166) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522841)) (node (node (lf 52228882915343) (lf 747686058225090572) (lf 52228882915343) (lf 52228882915343)) (node (lf 178126521434181) (lf 9002812826777043746830) (lf 178126521434181) (lf 178126521434181)) (node (lf 16242213058) (lf 130855441301572) (lf 16242213058) (lf 16242213058)) (lf 3359067)) (node (node (lf 15637881001) (lf 747687708901818404) (lf 15637881001) (lf 15637881001)) (node (lf 122609439695047) (lf 9076545763175022510100) (lf 122609439695047) (lf 122609439695047)) (lf 16846315699) (lf 927848737702264884))) (node (node (node (lf 43433863553039) (lf 7822338307344378200092) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002839869819446395028) (lf 7231763265011608305676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1099009161297821722) (lf 135804250415303) (lf 135804250415303)) (lf 14093889002893308837950)) (node (node (lf 14429905043) (lf 7822338320538517733428) (lf 14429905043) (lf 14429905043)) (node (lf 16980091061) (lf 6567707501054132387854) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 9076689888258703278118) (lf 16980353237) (lf 16980353237)) (lf 3309863)) (node (node (lf 1319071) (lf 882794047180668942) (lf 1319071) (lf 1319071)) (node (lf 113263121064130) (lf 9076689875064563744782) (lf 113263121064130) (lf 113263121064130)) (node (lf 136904835899561) (lf 137452511084614) (lf 136904835899561) (lf 136904835899561)) (lf 3285391)) (node (node (lf 846773498580074636) (lf 801732003941990438) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448841) (lf 9002902902068126203924) (lf 5436448841) (lf 5436448841)) (lf 136905641074869) (lf 8043492064049366286352)))) (node (node (node (node (lf 13221798021) (lf 6346391615862070296604) (lf 13221798021) (lf 13221798021)) (node (lf 3288670225) (lf 891820489163980868) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 7748371185964799000602) (lf 120410953392339) (lf 120410953392339)) (lf 140204310192311)) (node (node (lf 14026940557) (lf 7822230222052832739358) (lf 14026940557) (lf 14026940557)) (node (lf 8120639543) (lf 7305604284502109274124) (lf 8120639543) (lf 8120639543)) (node (lf 14564384981) (lf 1071964474460110884) (lf 14564384981) (lf 14564384981)) (lf 3285391)) (node (node (lf 50031738740763) (lf 8043681238323460374586) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 9076491716680959082510) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 909834888814297138) (lf 14967038111) (lf 14967038111)) (lf 3440961)) (node (node (lf 1368103) (lf 801729254290505748) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 1126034056791621646) (lf 15638012101) (lf 15638012101)) (node (lf 7583932461) (lf 1108013065238921320) (lf 7583932461) (lf 7583932461)) (lf 3506553))) (node (node (node (lf 109962438246532) (lf 8043537106642709839900) (lf 109962438246532) (lf 109962438246532)) (node (lf 168229171806259) (lf 141303217700934) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135043605) (lf 909824991598886938) (lf 64327135043605) (lf 64327135043605)) (lf 136905775456441)) (node (node (lf 46732801187861) (lf 8043681222930297585694) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 9002758782482003574796) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 1071984265669705764) (lf 121510733439179) (lf 121510733439179)) (lf 3490065)) (node (node (lf 33537051025421) (lf 9372026969911710318676) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105529) (lf 909818393723715598) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 1071984266609229874) (lf 1810641) (lf 1810641)) (lf 3539273)) (node (node (lf 11342766245) (lf 882794047985975322) (lf 11342766245) (lf 11342766245)) (node (lf 8117504253868195217548) (lf 7748371182666264117268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153054011731804336) (lf 9076897090125446414440) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3539327))) (node (node (node (lf 112711552835717) (lf 9371765730346996776988) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996995749) (lf 1157559260223012968) (lf 103915996995749) (lf 103915996995749)) (node (lf 8117540287063797563540) (lf 9076689881661633511450) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1144052310303523002)) (node (node (lf 7822230220957885309074) (lf 9150395803058917769260) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094124077) (lf 1044946173620453388) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 909834888008990758) (lf 6241869909) (lf 6241869909)) (lf 3391773)) (node (node (lf 10551960982613844549646) (lf 945844441829752844) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 125908377215173) (lf 909834886398377998) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 1071972173189103684) (lf 16443547845) (lf 16443547845)) (lf 3539291)) (node (node (lf 12483674284) (lf 891802896977936420) (lf 12483674284) (lf 12483674284)) (node (lf 122609439694991) (lf 7748434233061047418900) (lf 122609439694991) (lf 122609439694991)) (lf 68727597867061) (lf 954875284275494988))) (node (node (node (lf 113811198828687) (lf 8855392004271011168284) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424767508531) (lf 8559928838321111941132) (lf 65424767508531) (lf 65424767508531)) (node (lf 14967038163) (lf 7231871364596804927524) (lf 14967038163) (lf 14967038163)) (lf 140204578824383)) (node (node (lf 117659959230610) (lf 9150548929844295155764) (lf 117659959230610) (lf 117659959230610)) (node (lf 4228341807) (lf 7748299121773691174926) (lf 4228341807) (lf 4228341807)) (node (lf 9298154428528259072156) (lf 130855441055782) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3522857)) (node (node (lf 1351717) (lf 111060204134414) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 130855440859150) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 9076743949046417866822) (lf 132506789159081) (lf 132506789159081)) (lf 3539313)) (node (node (lf 11879702695) (lf 111061815795750) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 130855440908308) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 9298276040563618513108) (lf 8043618164838932889616))))) (node (node (node (node (node (lf 1597587) (lf 7379400274593406222360) (lf 1597587) (lf 1597587)) (node (lf 12819226791) (lf 1098969579348983846) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 1071972169967878164) (lf 14027432137) (lf 14027432137)) (lf 2023543)) (node (node (lf 113261375897743) (lf 9371927859933582409756) (lf 113261375897743) (lf 113261375897743)) (node (lf 101717107957927) (lf 6051198665889813790732) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038151) (lf 1071947981785448484) (lf 14967038151) (lf 14967038151)) (lf 2105473)) (node (node (lf 1261056277933719577) (lf 8043618185729653817398) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4228243487) (lf 1125981280232701966) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 1071972171175837734) (lf 8523604055) (lf 8523604055)) (lf 3277107)) (node (node (lf 160532187676709) (lf 1157540562485264398) (lf 160532187676709) (lf 160532187676709)) (node (lf 119310502125765) (lf 1071972169565224974) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117020815994978472) (lf 1108016363505369158) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3162487))) (node (node (node (lf 11342585989) (lf 7379409283991684235292) (lf 11342585989) (lf 11342585989)) (node (lf 11879702673) (lf 130855038361668) (lf 11879702673) (lf 11879702673)) (node (lf 8929206034056162730178) (lf 6567788572444494970906) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1144050111280234678)) (node (node (lf 14161191059) (lf 9371765731446508404766) (lf 14161191059) (lf 14161191059)) (node (lf 8120639513) (lf 909817294077853708) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 1071965573971755044) (lf 16711885013) (lf 16711885013)) (lf 3482023)) (node (node (lf 120407194820755) (lf 9298113878533520130106) (lf 120407194820755) (lf 120407194820755)) (node (lf 96718788214909369626001440) (lf 7305649321597894688782) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 1071965574911279154) (lf 778321) (lf 778321)) (lf 3178821)) (node (node (lf 11678318759) (lf 1044923634168954900) (lf 11678318759) (lf 11678318759)) (node (lf 113263389532354) (lf 7305604288900155785236) (lf 113263389532354) (lf 113263389532354)) (node (lf 140203773255855) (lf 1108019662308687988) (lf 140203773255855) (lf 140203773255855)) (lf 3391869))) (node (node (node (lf 42333143965709) (lf 7379481341585722294300) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089973376620331187) (lf 127556905869416) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 119311307530389) (lf 909834887203684378) (lf 119311307530389) (lf 119311307530389)) (lf 140204713140467)) (node (node (lf 86321931657363) (lf 8855419026968287068190) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685107355) (lf 7305793435686459179020) (lf 12685107355) (lf 12685107355)) (node (lf 138003676356819) (lf 1126035157779660836) (lf 138003676356819) (lf 138003676356819)) (lf 3293461)) (node (node (lf 121506572230805) (lf 88520619204628) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 1125991175837499406) (lf 1614019) (lf 1614019)) (node (lf 1777825) (lf 7748524331441874059332) (lf 1777825) (lf 1777825)) (lf 3162451)) (node (node (lf 128105521160359) (lf 1157552657918656538) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 7231871355800711905300) (lf 1695823) (lf 1695823)) (lf 16846332147) (lf 981891931620196380))) (node (node (node (lf 918828892453732493) (lf 8855274910680699322396) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702591025317) (lf 16779165857) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1098989370088521754) (lf 1761367) (lf 1761367)) (lf 139105067245789)) (node (node (lf 12282175635) (lf 9372026947921477763116) (lf 12282175635) (lf 12282175635)) (node (lf 8389107741) (lf 1071972169431007244) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 9076680881059448520742) (lf 6241820701) (lf 6241820701)) (lf 3195173)) (node (node (lf 122608365592719) (lf 1157559254048997388) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412670170696942895236) (lf 9076680867865308987406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 137454926987332) (lf 66528037642313) (lf 66528037642313)) (lf 3473761)) (node (node (lf 4094009381) (lf 130852890877988) (lf 4094009381) (lf 4094009381)) (node (lf 8781650092566125297862) (lf 909834886801031188) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1675407238955171892) (lf 6641530507245635469328)))) (node (node (node (node (lf 1351813) (lf 8043492068447412797464) (lf 1351813) (lf 1351813)) (node (lf 16040583343) (lf 891810593559330866) (lf 16040583343) (lf 16040583343)) (node (lf 14027399313) (lf 1099009160895168532) (lf 14027399313) (lf 14027399313)) (lf 69826975031351)) (node (node (lf 82209907429036952849072140) (lf 8043537107742221467678) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12282388647) (lf 7305577262904345001996) (lf 12282388647) (lf 12282388647)) (node (lf 8120901719) (lf 7305712384087305895972) (lf 8120901719) (lf 8120901719)) (lf 1056881)) (node (node (lf 1777817) (lf 9371900852629469298742) (lf 1777817) (lf 1777817)) (node (lf 12819325111) (lf 7231817309306648477710) (lf 12819325111) (lf 12819325111)) (node (lf 8523603999) (lf 9003056034351061729318) (lf 8523603999) (lf 8523603999)) (lf 3522871)) (node (node (lf 99517145063557) (lf 1107974028549603342) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668906183) (lf 1071984264193310734) (lf 128107668906183) (lf 128107668906183)) (node (lf 925773) (lf 1044950575827714130) (lf 925773) (lf 925773)) (lf 3309943))) (node (node (node (lf 13490266245) (lf 7895918118056491204636) (lf 13490266245) (lf 13490266245)) (node (lf 16174686381) (lf 137452108128324) (lf 16174686381) (lf 16174686381)) (node (lf 8929206034056095482002) (lf 7748380193164053757978) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528440393785)) (node (node (lf 12013756563) (lf 7822257243650597011486) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 6567788564747913576460) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 945866983428735012) (lf 16711884953) (lf 16711884953)) (lf 3244301)) (node (node (lf 981886983952629915) (lf 9371927876426256826426) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564833) (lf 1071946880797409294) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 945866984368259122) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293509)) (node (node (lf 26940786663461) (lf 1098966829697499156) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167947789) (lf 9002704743684521541652) (lf 5167947789) (lf 5167947789)) (node (lf 1144046262788145326) (lf 9076843034835289964626) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3539325))) (node (node (node (lf 1207006483456327693) (lf 7527082315773431414812) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1482805) (lf 134153975898228) (lf 1482805) (lf 1482805)) (node (lf 134704470319253) (lf 9076680874462378754074) (lf 134704470319253) (lf 134704470319253)) (lf 140204578857147)) (node (node (lf 117108525703317) (lf 9372026940224896368670) (lf 117108525703317) (lf 117108525703317)) (node (lf 16845889723) (lf 7748524300655548481548) (lf 16845889723) (lf 16845889723)) (node (lf 120410684874907) (lf 7748434242956652068902) (lf 120410684874907) (lf 120410684874907)) (lf 3424537)) (node (node (lf 8117414157133615890572) (lf 725164211797442572) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 7748434229762512535566) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1126008771647684676) (lf 1990885) (lf 1990885)) (lf 3342675)) (node (node (lf 128105521160357) (lf 1157559254988521498) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405666967755) (lf 8560036929110215540756) (lf 131405666967755) (lf 131405666967755)) (lf 16577880275) (lf 918841537910636588))) (node (node (node (lf 3154255887) (lf 7527172387765978988572) (lf 3154255887) (lf 3154255887)) (node (lf 6936804533563976614036) (lf 6051171644292049518604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856315822150) (lf 1071972170370531354) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 1153060609204125884)) (node (node (lf 14429905049) (lf 9371765743541136310324) (lf 14429905049) (lf 14429905049)) (node (lf 16980091067) (lf 5682263785514463297550) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 8560181054193896308774) (lf 16980353243) (lf 16980353243)) (lf 3162407)) (node (node (lf 270365) (lf 747686058359308302) (lf 270365) (lf 270365)) (node (lf 1468220762757857351) (lf 8560181040999756775438) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621357445551554600) (lf 130855441317958) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178857)) (node (node (lf 12684992677) (lf 1107975679092113444) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125265038) (lf 7748524305053594992660) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104933028053) (lf 8043483056850111528976)))) (node (node (node (node (lf 13221601413) (lf 8043618169236979400728) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715618958) (lf 141303217537074) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 185823237144659) (lf 6125057707475405668378) (lf 185823237144659) (lf 185823237144659)) (lf 140204444672183)) (node (node (lf 11879456911) (lf 7379481342685233922078) (lf 11879456911) (lf 11879456911)) (node (lf 16577388711) (lf 9002677717688710758412) (lf 16577388711) (lf 16577388711)) (node (lf 8120901705) (lf 7305793448880598712356) (lf 8120901705) (lf 8120901705)) (lf 2105585)) (node (node (lf 32437673631771) (lf 9298276005921082507318) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 8559982882616152113166) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 9076897053841562697766) (lf 14967070879) (lf 14967070879)) (lf 3350935)) (node (node (lf 1026915284316102788) (lf 738678859507204116) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14027399365) (lf 1108016359747272718) (lf 14027399365) (lf 14027399365)) (node (lf 630829) (lf 137453047988306) (lf 630829) (lf 630829)) (lf 3424633))) (node (node (node (lf 13490266265) (lf 9297870667660967264284) (lf 13490266265) (lf 13490266265)) (node (lf 1378133375436881971) (lf 141300801781830) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327135158293) (lf 1125991176642805786) (lf 64327135158293) (lf 64327135158293)) (lf 136905775554793)) (node (node (lf 29139004497941) (lf 9150422816960100646942) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 7748380185467472363532) (lf 12416524441) (lf 12416524441)) (node (lf 52232909905947) (lf 1107996570014367780) (lf 52232909905947) (lf 52232909905947)) (lf 3408145)) (node (node (lf 15944730714125) (lf 9372026963314640552008) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105533) (lf 6567788565847425204238) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 1107996570953891890) (lf 2105567) (lf 2105567)) (lf 3293511)) (node (node (lf 10920940896786848227364) (lf 137449759211540) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 112713566560397) (lf 7231862348601457147924) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192074449) (lf 9076897078030818508882) (lf 132507192074449) (lf 132507192074449)) (lf 3441023))) (node (node (node (lf 112711552868493) (lf 9371756723147742019612) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987297813) (lf 1098993768604794962) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 8560181047596826542106) (lf 121510330671253) (lf 121510330671253)) (lf 1144052860663513274)) (node (node (lf 117108525670533) (lf 9371846801737359360040) (lf 117108525670533) (lf 117108525670533)) (node (lf 16845856923) (lf 9076689873965052117004) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029675162) (lf 9076599816266155704358) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244315)) (node (node (lf 52231030431771) (lf 801729253753634828) (lf 52231030431771) (lf 52231030431771)) (node (lf 178126521466949) (lf 9076599803072016171022) (lf 178126521466949) (lf 178126521466949)) (node (lf 16443580645) (lf 1098989372907094084) (lf 16443580645) (lf 16443580645)) (lf 3391835)) (node (node (lf 8560118009301034123428) (lf 1157516374705487908) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405532717255) (lf 1125991176240152596) (lf 131405532717255) (lf 131405532717255)) (lf 16309182643) (lf 954870335466537012))) (node (node (node (lf 5301985295) (lf 8043699236229295472668) (lf 5301985295) (lf 5301985295)) (node (lf 9002857884217955877012) (lf 7305550241306580729868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384967) (lf 1108016360552579098) (lf 14564384967) (lf 14564384967)) (lf 1720445434923302974)) (node (node (lf 14429905055) (lf 8855392017465150701620) (lf 14429905055) (lf 14429905055)) (node (lf 12684992669) (lf 7231790287708884205582) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1126008769634418726) (lf 14832803997) (lf 14832803997)) (lf 3424553)) (node (node (lf 1319069) (lf 1157532865903755278) (lf 1319069) (lf 1319069)) (node (lf 117661167575234) (lf 1126008768023805966) (lf 117661167575234) (lf 117661167575234)) (node (lf 128108474212521) (lf 8560235114981610897478) (lf 128108474212521) (lf 128108474212521)) (lf 3457393)) (node (node (lf 1433647) (lf 882796797234806822) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 1126008768426459156) (lf 7583965257) (lf 7583965257)) (lf 139104664461525) (lf 7379472327789397770256)))) (node (node (node (node (lf 319503) (lf 6420178592157042720796) (lf 319503) (lf 319503)) (node (lf 7583703081) (lf 111063829061700) (lf 7583703081) (lf 7583703081)) (node (lf 118211795902611) (lf 1071946881602715674) (lf 118211795902611) (lf 118211795902611)) (lf 1144050661371822294)) (node (node (lf 7674638256168252850316) (lf 8043591150937750011934) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 909811796519632908) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 9002893903664964468772) (lf 14564384969) (lf 14564384969)) (lf 3318163)) (node (node (lf 1270046982769180699) (lf 8043699252721969889338) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325167) (lf 1125984578767634446) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 1071964475399634994) (lf 17114587343) (lf 17114587343)) (lf 3473729)) (node (node (lf 3691323431) (lf 882794047583322132) (lf 3691323431) (lf 3691323431)) (node (lf 15638077641) (lf 6051225691885624573972) (lf 15638077641) (lf 15638077641)) (node (lf 8389238829) (lf 137454524383336) (lf 8389238829) (lf 8389238829)) (lf 3539321))) (node (node (node (lf 109962438312068) (lf 6641602571436743295004) (lf 109962438312068) (lf 109962438312068)) (node (lf 102816485367955) (lf 1098987171535028294) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632852) (lf 8560090975604278968346) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445854497302812360920)) (node (node (lf 1243022086335823893) (lf 8043699237328807100446) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1414164371881812018) (lf 1125991175703281676) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 138003542139091) (lf 1099009161968910372) (lf 138003542139091) (lf 138003542139091)) (lf 3522833)) (node (node (lf 33537050976269) (lf 9372026971011221946454) (lf 33537050976269) (lf 33537050976269)) (node (lf 1450145) (lf 7748380186566983991310) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 1099009162908434482) (lf 2105565) (lf 2105565)) (lf 3359055)) (node (node (lf 128104447402149) (lf 891801247240732698) (lf 128104447402149) (lf 128104447402149)) (node (lf 936861435992506508) (lf 8560027921910960783380) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153054011731607728) (lf 1108019664724607092) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 954870333587488792))) (node (node (node (lf 112711552966797) (lf 7600896313666168111132) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996995733) (lf 137454524047464) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834406036) (lf 1126008768829112346) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2072701)) (node (node (lf 7822230218758660702340) (lf 9371765739143089799212) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094124061) (lf 130855440842764) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 7748515307749944885286) (lf 6241869901) (lf 6241869901)) (lf 3359007)) (node (node (lf 10671579279) (lf 1157540562351046668) (lf 10671579279) (lf 10671579279)) (node (lf 125908377247941) (lf 7748515294555805351950) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 1126015368717549636) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 1425580) (lf 111061681578020) (lf 1425580) (lf 1425580)) (node (lf 131405532717199) (lf 1071954577781571604) (lf 131405532717199) (lf 131405532717199)) (lf 66528305913909) (lf 1144046259834699888))) (node (node (node (lf 95668115996815) (lf 9298113862040845713436) (lf 95668115996815) (lf 95668115996815)) (node (lf 34638307680295) (lf 1071934786035105804) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804116164807) (lf 7305658340891777351716) (lf 135804116164807) (lf 135804116164807)) (lf 140204310388927)) (node (node (lf 117659959279768) (lf 9150666023434607001652) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228341791) (lf 8559955861018387841038) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 1098989370893828134) (lf 6376087639) (lf 6376087639)) (lf 3359023)) (node (node (lf 29140078370853) (lf 111061480095758) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532535098123534404) (lf 1098989369283215374) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136904835670185) (lf 1126015368851767366) (lf 136904835670185) (lf 136904835670185)) (lf 3178869)) (node (node (lf 11879702671) (lf 141300801519654) (lf 11879702671) (lf 11879702671)) (node (lf 14027448525) (lf 1098989369685868564) (lf 14027448525) (lf 14027448525)) (lf 9298276040563618513076) (lf 7527172381168909221904))))) (node (node (node (node (node (lf 13020315780) (lf 8043483061248158040088) (lf 13020315780) (lf 13020315780)) (node (lf 11745419407) (lf 137450094862374) (lf 11745419407) (lf 11745419407)) (node (lf 16174948557) (lf 9002956945263654748180) (lf 16174948557) (lf 16174948557)) (lf 69827109511255)) (node (node (lf 1187857) (lf 9372026939125384740892) (lf 1187857) (lf 1187857)) (node (lf 12416639143) (lf 6124985642184786214924) (lf 12416639143) (lf 12416639143)) (node (lf 16577650887) (lf 9002758795676143108132) (lf 16577650887) (lf 16577650887)) (lf 1056895)) (node (node (lf 10330573028833030774804) (lf 9371846809433940754486) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341871) (lf 6051225688587089690638) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 9002956955159259398182) (lf 6376054815) (lf 6376054815)) (lf 3309875)) (node (node (lf 99517413531813) (lf 130852689395726) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 9002956941965119864846) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621220008) (lf 137454927003718) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3211639))) (node (node (node (lf 13490069637) (lf 7526983236581629083676) (lf 13490069637) (lf 13490069637)) (node (lf 16174686383) (lf 141303217684548) (lf 16174686383) (lf 16174686383)) (node (lf 8043744303020015894674) (lf 7231871359099246788634) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2039929)) (node (node (lf 1269907) (lf 7379535385880762466334) (lf 1269907) (lf 1269907)) (node (lf 12416639157) (lf 8560027917512914272268) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 9002902910864219226148) (lf 14564368537) (lf 14564368537)) (lf 3514795)) (node (node (lf 120409073901723) (lf 8855419042361449857082) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564861) (lf 909817294212071438) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 9002902918560800620594) (lf 761945) (lf 761945)) (lf 3195205)) (node (node (lf 12215189671) (lf 1157552657516003348) (lf 12215189671) (lf 12215189671)) (node (lf 119860459299010) (lf 909811797056503828) (lf 119860459299010) (lf 119860459299010)) (node (lf 139654084813006) (lf 137455329689716) (lf 139654084813006) (lf 139654084813006)) (lf 3416479))) (node (node (node (lf 42334217707533) (lf 7822203199355556839452) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089971177462849682) (lf 141302815080552) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 121510330785941) (lf 8560172040397571784730) (lf 121510330785941) (lf 121510330785941)) (lf 140204713140443)) (node (node (lf 99516071190675) (lf 9150566932148176764958) (lf 99516071190675) (lf 99516071190675)) (node (lf 16845873339) (lf 909834886264160268) (lf 16845873339) (lf 16845873339)) (node (lf 138003676356811) (lf 7231925408891845099558) (lf 138003676356811) (lf 138003676356811)) (lf 3326229)) (node (node (lf 6936696433977169445004) (lf 16778535041) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 7231925395697705566222) (lf 1630403) (lf 1630403)) (node (lf 2105553) (lf 8560181070686570725444) (lf 2105553) (lf 2105553)) (lf 3227987)) (node (node (lf 15637749927) (lf 130852689494042) (lf 15637749927) (lf 15637749927)) (node (lf 12322848423588720590862) (lf 7305658332095684329492) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16443662547) (lf 878304192522305566))) (node (node (node (lf 918828892453707908) (lf 9150422815860589019164) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702591025301) (lf 17249026286) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587207) (lf 1107996569343279130) (lf 48934106587207) (lf 48934106587207)) (lf 139105067245757)) (node (node (lf 14429659283) (lf 9372080991117006307372) (lf 14429659283) (lf 14429659283)) (node (lf 12685107381) (lf 1071984264059093004) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 1126007670122774566) (lf 8389369885) (lf 8389369885)) (lf 3260709)) (node (node (lf 8191210140627843104910) (lf 1107974028415385612) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670172895966150788) (lf 1126007668512161806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642281) (lf 1126035159927144516) (lf 66528037642281) (lf 66528037642281)) (lf 3490145)) (node (node (lf 3020201997) (lf 141303217422372) (lf 3020201997) (lf 3020201997)) (node (lf 8191291231262545068174) (lf 7748515297854340235284) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664576213) (lf 6862891436130552741904)))) (node (node (node (node (lf 1613957) (lf 7379481339386699038744) (lf 1613957) (lf 1613957)) (node (lf 16040452239) (lf 111062621102130) (lf 16040452239) (lf 16040452239)) (node (lf 16174948497) (lf 1108016360149925908) (lf 16174948497) (lf 16174948497)) (lf 1684412239320891446)) (node (node (lf 10035389090458612408334) (lf 6862963501421172195358) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 135801968418983) (lf 909808497984700428) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401625) (lf 909824992269975588) (lf 5973401625) (lf 5973401625)) (lf 2105599)) (node (node (lf 12416393365) (lf 9298122883533751631926) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 7305604285601620901902) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 1099009162103128102) (lf 14967070935) (lf 14967070935)) (lf 3359035)) (node (node (lf 99517413499013) (lf 137449759162382) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564270279) (lf 9003056021156922195982) (lf 14564270279) (lf 14564270279)) (node (lf 925741) (lf 130855978221650) (lf 925741) (lf 925741)) (lf 3342711))) (node (node (node (lf 11342651537) (lf 8043492070646436053020) (lf 11342651537) (lf 11342651537)) (node (lf 16174686377) (lf 111063962533921) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 8560036932408750424090) (lf 1744981) (lf 1744981)) (lf 113643749955258445950812216)) (node (node (lf 14161240211) (lf 7896044219945569435678) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 7231871351402665394188) (lf 12416622761) (lf 12416622761)) (node (lf 9150562459341049888920) (lf 1044946175231066148) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3260685)) (node (node (lf 981886983818403986) (lf 9372026955618059157562) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2105535) (lf 9002749776382260445198) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 1044946176170590258) (lf 1827037) (lf 1827037)) (lf 3342661)) (node (node (lf 31338833174565) (lf 1157559254585868308) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724082885) (lf 1125984579170287636) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017433774) (lf 1099009165055918162) (lf 139654017433774) (lf 139654017433774)) (lf 3359103))) (node (node (node (lf 1207006484530167821) (lf 7822230220953321111580) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 29140480991253) (lf 16778870945) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771141) (lf 1126007669317468186) (lf 134704738771141) (lf 134704738771141)) (lf 140204578660539)) (node (node (lf 117108257235077) (lf 7527082322370501181480) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824091) (lf 8560181039900245147660) (lf 12550824091) (lf 12550824091)) (node (lf 138003407855771) (lf 8560090982201348735014) (lf 138003407855771) (lf 138003407855771)) (lf 3473689)) (node (node (lf 1302559) (lf 738678858970333196) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 8560090969007209201678) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 945866985576218692) (lf 1876163) (lf 1876163)) (lf 3391829)) (node (node (lf 15637749925) (lf 1157560354500165658) (lf 15637749925) (lf 15637749925)) (node (lf 114912858300559) (lf 1071947980711706644) (lf 114912858300559) (lf 114912858300559)) (lf 16577880243) (lf 878300895061114926))) (node (node (node (lf 25840603766799) (lf 7822320292945868685340) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 6124958620587021942796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1071984264998617114) (lf 119311441748167) (lf 119311441748167)) (lf 2089087)) (node (node (lf 12282224787) (lf 8043618184630142189620) (lf 12282224787) (lf 12282224787)) (node (lf 12685058221) (lf 6051198666989325418510) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 1071965574105972774) (lf 14832853149) (lf 14832853149)) (lf 3211559)) (node (node (lf 270361) (lf 1157516373229092878) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 1071965572495360014) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361843598065704) (lf 1098989373041311814) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3211625)) (node (node (lf 11611185293) (lf 137449960644644) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092016033906830) (lf 8560181044298291658772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104933028021) (lf 6862900443329807499280)))) (node (node (node (node (lf 11074183301) (lf 9372026936926361485336) (lf 11074183301) (lf 11074183301)) (node (lf 3288719377) (lf 1157559256599134258) (lf 3288719377) (lf 3288719377)) (node (lf 185823505580115) (lf 7305649328194964455450) (lf 185823505580115) (lf 185823505580115)) (lf 136905775308983)) (node (node (lf 14026940559) (lf 8043564129339985739806) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 6125012663782550487052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 909834887874773028) (lf 5973286937) (lf 5973286937)) (lf 3187075)) (node (node (lf 50029859676187) (lf 9372062982216054931510) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 1071941383239188494) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 1126034058402234406) (lf 14967038159) (lf 14967038159)) (lf 3375425)) (node (node (lf 1026919682362613892) (lf 747686058761961492) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128107668906181) (lf 137454926544910) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389533773) (lf 130857454616680) (lf 8389533773) (lf 8389533773)) (lf 3449251))) (node (node (node (lf 92369178460292) (lf 9371657643955939688476) (lf 92369178460292) (lf 92369178460292)) (node (lf 168228903354419) (lf 945864784204152902) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327403610133) (lf 7231925402294775332890) (lf 64327403610133) (lf 64327403610133)) (lf 136905775554777)) (node (node (lf 46731190542357) (lf 9297996769550045495326) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622825) (lf 8560036924712169029644) (lf 16711622825) (lf 16711622825)) (node (lf 1558297154291458130) (lf 137452510806052) (lf 1558297154291458130) (lf 1558297154291458130)) (lf 3440913)) (node (node (lf 33537051025429) (lf 9372026965513663807564) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515697) (lf 7231871352502177021966) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 137452510920754) (lf 1826977) (lf 1826977)) (lf 3424585)) (node (node (lf 97318121824421) (lf 738678859909857306) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793849485) (lf 7305649324896429572116) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192074417) (lf 1099009166532313192) (lf 132507192074417) (lf 132507192074417)) (lf 3473791))) (node (node (node (lf 95118293049477) (lf 6863008536317934354460) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593222676) (lf 1157560358258262098) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 1071965573300666394) (lf 134704470204565) (lf 134704470204565)) (lf 1144052860663316666)) (node (node (lf 6641530511650192507012) (lf 9372026945722454507560) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227824150620029082) (lf 1126008767889588236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 1125997774517977126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277083)) (node (node (lf 10551816850933027127310) (lf 882794047046451212) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 117111747322053) (lf 1125997772907364366) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1107996572161851460) (lf 15638241477) (lf 15638241477)) (lf 3440987)) (node (node (lf 12550791341) (lf 801730904430362660) (lf 12550791341) (lf 12550791341)) (node (lf 113813078204559) (lf 7305712375291212873748) (lf 113813078204559) (lf 113813078204559)) (lf 2007157) (lf 1144021519950659638))) (node (node (node (lf 96217938927759) (lf 8043708243428550230044) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 909805199449767948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577667287) (lf 1126034057596928026) (lf 16577667287) (lf 16577667287)) (lf 14093889002893308837950)) (node (node (lf 100066162573458) (lf 9150539922645040398388) (lf 100066162573458) (lf 100066162573458)) (node (lf 16980091053) (lf 7305577264003856629774) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 945866983562952742) (lf 16980353229) (lf 16980353229)) (lf 3457321)) (node (node (lf 1319065) (lf 891801246435426318) (lf 1319065) (lf 1319065)) (node (lf 117661570228418) (lf 945866981952339982) (lf 117661570228418) (lf 117661570228418)) (node (lf 136905372803273) (lf 1071972173323321414) (lf 136905372803273) (lf 136905372803273)) (lf 3482023)) (node (node (lf 1360121175547961358) (lf 891803996489564198) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436416017) (lf 945866982354993172) (lf 5436416017) (lf 5436416017)) (lf 139104664461493) (lf 7822230214356251344912)))) (node (node (node (node (lf 581647) (lf 6641539521041959993372) (lf 581647) (lf 581647)) (node (lf 7583703057) (lf 945863684692525124) (lf 7583703057) (lf 7583703057)) (node (lf 120410819158163) (lf 9002749782979330211866) (lf 120410819158163) (lf 120410819158163)) (lf 1144050661371822262)) (node (node (lf 1220755) (lf 6863008537417445982238) (lf 1220755) (lf 1220755)) (node (lf 8120639541) (lf 8559982881516640485388) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 909835987386417188) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 1270064576834273307) (lf 8043708259921224646714) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325151) (lf 6125057700878335901710) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 909835988325941298) (lf 14966972575) (lf 14966972575)) (lf 3506497)) (node (node (lf 1324087980348211239) (lf 891801246838079508) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 15638143177) (lf 6125012668180596998164) (lf 15638143177) (lf 15638143177)) (node (lf 140203907735759) (lf 134156392153204) (lf 140203907735759) (lf 140203907735759)) (lf 3187075))) (node (node (node (lf 109962438312080) (lf 7379472334386467536924) (lf 109962438312080) (lf 109962438312080)) (node (lf 102816619585683) (lf 137452242346054) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400518164) (lf 9076599809669085937690) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9445854497302812229816)) (node (node (lf 1243039678521868309) (lf 8043708244528061857822) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1414164371881811994) (lf 7305712370893166362636) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 138003542139083) (lf 1108016361223667748) (lf 138003542139083) (lf 138003542139083)) (lf 3178773)) (node (node (lf 85837127663781805736280084) (lf 9372063014101892137072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105521) (lf 1071947980309053454) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 137454926839858) (lf 1810593) (lf 1810593)) (lf 3457359)) (node (node (lf 11879653543) (lf 111061480194074) (lf 11879653543) (lf 11879653543)) (node (lf 990906280989769868) (lf 1071946881200062484) (lf 990906280989769868) (lf 990906280989769868)) (lf 9445818464106941382832) (lf 878288799225069596))) (node (node (node (lf 774704907479523460) (lf 7822257242551085383708) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134702322573477) (lf 134156391817332) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 945866982757646362) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8389566557)) (node (node (lf 7822230220957683957892) (lf 8043618180232095678508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107771) (lf 1098989369148997644) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 8560172046994641551398) (lf 8389369947) (lf 8389369947)) (lf 3408159)) (node (node (lf 12819095707) (lf 1157552656979132428) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 8560172033800502018062) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369543845) (lf 1071984267817189444) (lf 15369543845) (lf 15369543845)) (lf 3375457)) (node (node (lf 1523884) (lf 945846092506480676) (lf 1523884) (lf 1523884)) (node (lf 131406606491847) (lf 9002812830075578630164) (lf 131406606491847) (lf 131406606491847)) (lf 68727329169461) (lf 1144052856904466556))) (node (node (node (lf 113260302041231) (lf 8855419025868775440412) (lf 113260302041231) (lf 113260302041231)) (node (lf 65425170161715) (lf 9002650696090946486284) (lf 65425170161715) (lf 65425170161715)) (node (lf 14430134471) (lf 909818395200110628) (lf 14430134471) (lf 14430134471)) (lf 9445881521099733975230)) (node (node (lf 117659959279762) (lf 9372026952319524274228) (lf 117659959279762) (lf 117659959279762)) (node (lf 8523341883) (lf 1071938084704256014) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 1107996570148585510) (lf 6376087631) (lf 6376087631)) (lf 3162419)) (node (node (lf 1315079681447624741) (lf 111060204920846) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12101532535098593321030) (lf 1107996568537972750) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1117024664621449416) (lf 1071984267951407174) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3277173)) (node (node (lf 16040468655) (lf 945847192018108454) (lf 16040468655) (lf 16040468655)) (node (lf 14027448521) (lf 1107996568940625940) (lf 14027448521) (lf 14027448521)) (lf 9298276040563618382004) (lf 9372026932528314974224))))))
set_option maxRecDepth 524288 in
private def p27418 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5448983f9043e05c434989170d0a0d042ec8491006718cc3c987950d421a8c36d86b70ec60504046852d0226054c0348e43114900b6347802d12121a3c34a89130d22165c48c402d8d1e1a544898693122e1ad42b388d100661fe401a8813005a398c73087d70a8e14f472d83c306ae0d644b289cd11ba010c42d89eb000d2736347869512261a4c48b856711a21a4419f833503e627340c3860292cb1a4434789190d26245c48685d90d2a244c19f833512ca166430188dd030e07ca72dc68f0d2a244c1fc8693122e12640b780410122244635b86a30d9a041235ac68f0d26245c34a89130d2224643eb85470a8614f42cc859711ba24247338e651cbe0f0c020805500ba1fe442d8171043e139c1728e590d6a1a8436d8141028602cc72d845b091a244420e8e069ccf1a3c3498e63122d39963478693122e243424886911232176434286330f321a9437b87950d461adc34a89130b2e24242cc88dd0a8e14f419f83351cc239641e181f306b20e6c0bd8a5b036a180c0c388d09cb3010402a87f902e23962731c2a3054a234401a88129cc3087410f88d100661fe272fc68f0d2a244c348891906ae39762cb89089cb7044c3478693122e1a54489869112321a142a385430a7a0d0419a80b308c605242eb885b0c6604d43ca85990b2e1a8c46e89090d6e0f0c02a87f9043e39661fc80909caf05bc08347678f4e1e9221ec43d0ece1e4a70ec35514471cbc51a818493c7008470e472d8dd21bae3ae872c8d3f278c511817f0dd61a7c1aa49cd8d221a3c48c8693122e24342ec89cc8da71aa43694e55805a001a4d9c9b30c52269a728c00b000d285e08480f693d714f41a08335142d27364b2868f0a7a0d0419a89eb139a216c50bc14d0142052a4e6c0a7139a04d404f89ae93d71a3c3eb800713d627344b2868f0a7a0cd41a0814b10b604d472849eb8d1e1f5c19d83351caa26bc003800d13d609dc476824f142e0b3c1214e558d1e1a54489869112321f5c19f83350b3223746fe81f29ca70cd419785dd05ad394600589ae9c9f174c16980ad0495393623f8e449c9709540c24e498d1e14742a54e47864a18c4714871a9c8b0d1c1bb4e43865e14d40b346738a5a19cc3d7875e9c7b05d42778e3c9c831c2c12b4e339c66134a71fc5c50aa538f6288854a9c5f0d141ff85111c7238bc2a583a309460d9a2e0c6950816170271dc6950b8138e627484eb06cd38de05080d69c6b1c641924e2f87fe38bc2a54e33884e10a42e884d69c630d141b24e279c4e0c92717c38507cd38b61a380069c571aa43b54e298d461e523b3c7a70e9d1a9e35387670a59389e38b87af8f621eba712c3a309a51b563c486d493e3155c1b249518afa190a4a7c951129e0d0a4f7c9ef13e20d0a711c5cb0aa538860c382ef04dd387e1778229068538764cb89990685386e27b866c9c3319ec2d44e178ba6154a70ac3490751384e33c86248e1f1ec43874e1185a207821b8c34706e119de34386769c1f1a24273832502861c64706c7a70db5382e34685b3064a1dd43bb871c9c1307bc02f47518aba154a3a5c7b10ea11cf63d8873c8d3b1d2c2f2869d0f0109ae13581989c0f151c29e8007001e381600483c29c070cfc19a801b002a07ca39ac75d0e6938066ec86ec829f053c090469f8d3e1cba6fdc6910d1e37ea4bcc47f01fd17762ee86950d1e169c2ee86950d1e16a41078021003a25e41ea89809bff003c0034dfd802e001a487c34b121717442a946078156001a2eec6910d1e177432b8653057615342a885c50b9617442e986068e4b1c943cf86fe8d33166446e460783360cbc19d8297142a294c5308a63050208ec38087070d321a743c3874b0c0e242c5298a630d2a1a4c34885430a6a183c20a86290bb22964487857f070e1222485c46508d628ec1c483748c0f294c53086930d1e150c29e8459144e10c420a890b0c0e243251ac69f0dd5177629e8535146a134c6fe83490bba154c2e98a149bfb1774348868f0a9a19541688a149bf7174c16886549bf30d2400a83b506cd37de34b86e3030937d62188df3882e37c61aa8def9b9e1d1235fc79f0d7d37b609a811e9bd711ac6f34de9802e24926e4c5db0bb21d2611c8dd3082d1c163ae874a8d371dcc3a445dd946a37242e285cb0ca2294c530853d0a6a134c6f4819b04620cbc19d82970962177434d872b0692066c19f832f03c208540108a3b07ae0dcc1d2837907120eac1a88a268bbb1a4c34887050e9208dc2ee84169bd30a045314925813e001a491c6930d22248c2ed89249b9328d429e853509a612c434986910d1e195415d8dc904f20a0430f8a629bcf106411d8dd38e961d743834dc98d261a3c11d87070d3a1d2c52984191b92119430e4dcb8362060a6e4c23b0e0e1a743a5834908321194531846b14760ddc1eb8dd2946b066c348868f06760cbc1a585d1099619541688dc9052e372c48ac021146917762ee85df1229379609a80c29bc7007401089789bc30a0411d4ddf84a237766eb8ddb830a1bfc6ecc79f0dc5375e12882388d571e7c3554dd58ee61c126e9c01d1311374600a80069b9f1e7c3924dcd812602026e5c0ab08fe0dd407d802b000d3726349868f090218726e3c0a9000d371609a804e9b87002400347318f421cc26e0c47f08591bbe3d086ee9b7f1a5434782090b51) (q (ReplayFast.packedGroup 6 0x26640548e5303bd00b62ed829f04ad00a6347869502da1a4c49f86cb0052205c24c82a5020900a63c981410d1e1a4c34a893f0d0a00b449e848d00521ffc0748109005e00c446b85870546257c4d38631026a0222014c68f0d261a5449f802d127a03ac151802911ad03ae3478695020623fc016893d02121a3c34a86850f261a4c49f848d06760cd4075800d125e09dc2eb863281d70cec34786930d2a24fc24687dd0d0a0cd40038dc7126e09c42eb862e80531a3c3498695127e12343b086911282139c0b687dd0d0a00d4014893507ee14b428388cd01c6001a016c68f0d2a1c64348894105ca05b4349893f0d0a03ac07380ed119a00b414d8301064a042434786950dbe05b40a08693127e151c1a0833f02b224e43ff802f013a03a42c38069134e257c09a815692731a5434787dd0436235c014800682b31a543478031006a1ffc10d88d682071b7c365868f0d2a05b40a08693127e151c1a0833f0206205c49c8523091a24f407580ed119a00b4180815b00d202743ff868f0d2a1a4c49f8939092a24d4246893d0d96040c40b829f0e321a444a082e502da1a1407580ed119a00b41808325043600d446b40e9805e00c42b440898ec21b7c348868f0d2a2504273816d02821a4c49f86850a8e0d0419f860b005a03a446685070a5a05640348089013a1ffa49bc68f0d261a5449b893e92731a3c3498695127e0a7c34889410bb61a143c9862f0c661b2c0818817125e243449bc0e701ca24f4305802c925f00ac014856882070a7c0b68499016a040a48cc16f09ce02d446e4917936626ba37bc7770ded244e00481ef03291b363cb86cc8e3702a46e142838e360c920a0c68f0d2a0a0c40b8693127e0a9424c816f02821a84365810482831a44347869512820cd400487dd000e029c29e8341013e052444382e509ce0a0c40b81410bae1a143d2866282831a44347869512821a4c49f85430a7a0d0419d8335013e02a405580a704e211740a488ff127605042ed89ae92230f8c2d6470d82de041c04886a98d9a1e5c35b42839222031634a868f0d222504349893f0d0a038c06280e701ca02a405580a7119a221c49e802d0c461234305829b0602273c52b8a19022e04546e4892f0c5e394c3ce82830d521c32488c009121b1a5434789098fba001a062c53d06820cd406280a70291241e2a3853d0db6237402083c28da31da436848ed8d2a1a3c10985a891cf028400348dd85ca050a3cac0a5085115a634a868f0f2a15942b447958d2a1a3c3ca89348d731b743af46a58d4a1ae236ec7b10db9235600c836691a31c043efc7a10f0d1b8e34c86950d221a3c40987dd0b2e1f7a34bc6970dc6060242dc4151ba608da42ac6930d1e121c30e4813801624923fcc36b06a51dd600889248e771a54348868f0e761dd44a045698ad2235a3ebc55d032d1e562b388d48eeb166c473473b8d2a1a3c2cb859d11c91ce619a832f0342029c16b81e08e5b0e6c1b146fb86aa1af639681828d471aa435e469f8162001a34cc68f0d2a24dc348858b1271180e1a885ff8e5a06022c4c6a50ee9063e19f8335000e063c22bc00903e50fd63bb8738843b180c2a685fe828302e405b885481a30cfc19d81d5019b0034003402d8d2a1a44347891912261a64347869512261a4448c802d1cb9031e34a86930322061c2c440338166118a016c68f0d26245c0198813054a05bc0168907092a1a5448980c700aa1fe410f89111cb1031e3478693122e1a4448c80c70bb623b40198813054a1a54489802d120e159424a83f50a8e14f419f8335078607cc1a6817b030e0e04468873b043a06d435486fa818f1a3c34989170066204c1528695122600b44838565092a0fd434889190d0a151c29e86330b2e1e6448486a50e720e0422b834d078500ce063868f0d2a244c3498917005a241c2b284950d222464342833f066a1a7c35181410166034406688ed10b60b8c14f863300661e4c0f986a102f639020a0c68f02821a7c06387d70a8614f4231845d1c06181a351c69f0282031c3478693122e1a4448c87d70a8614f419d83350bb623b4068846304e2380c6e3469f8d1e1a5448986910d3224620a0c6950d2600b44b2814088af0104347869512261a4c48b802d120e159424a83f50d0a0a9431987950d4600cc0b786b710b601443fc821f012100ce020868f0d2a244c3498917005a241c2b284950d22246401985970ff2015448441418bae031c217868f0d2a244c3498917005a241c2b284950d2224642a3853d0b32165c46e890902820f0c020805500ba1fe442d803305460a7c46888ed030e1a7a0a0c68f0d2a244c34889190d26245c01689070aca165c48480c708ae05041da8a4682831a3c34a89130d26245c01689070aca269c34889190b2e24243eb853d06820cd44af814d10b604d44e280a71c0d031e347869512261a4c48b802d120e159434889190fae24342ec80c70282380c34c414186ca27c42ad8a5a818f1a3c486853d0a8e1a3c34889190d2a244c01689070b2e24241e180410d26245c2b287d706760cd42cc88dd00aa016c02e87f910b6050415182a5053e234440988ed030e001c06380a904d925962aa857e914b029400880068d6b029c00340338d221a3c48c82e509ce1a5448983f9043e05c434989170d0a0d0401941418d221a3c48c82e509ce) (ReplayFast.packedGroup 6 0x1dcc3bf46d78ee61b5a361c7730d8505ae3c4816a8d5b1e2435647638f421dba3b0c79f0ef91d7e3cf876c8a5b1dac29647438eca14b238fc7630a591c763b0852c8e271d7c29643fb8e860fea192c71f06490c2e38e832482d71c4c185415b868a3742047c171011d03560b5815a80af015c06a46b982f21ae234cc1790d310d9600a83648c470d2c3114089803602220abc01702ad0a6e0b8829a91ab0d1446a479586961e52472c3451c71235e0098e0891970d144f848858d22386a40bc2af1c4105260ba814886c70d141b1409d82f202720a3c175028d052e0ba814a874b0d241d245bf8d2a16fa2dec6950b7916ee34a85ba8b731a542dc4361868a0d821b3c34506cd10a61a58428884f0d2c2134425869610921bac34706e90dce1a3837288570d2c215442d869610b21d3c349074d19b6348866c8c871a4c32146838d1e1a0a320c6930c8118fe349863e8c7b1a4c31e416782e6059a340c68f0d0119fe347867e8cd71a4433546698d2219a2070c34501c11bd63cb86f48e430c942968e2b0e411c5e38b83248e470c94391872087df024c0314377868e0f8c1bb43e987de14cc1f446fd8252135a1a0c7b10df900961a0802514751ffe1da81f2804b0094465834111ae1e961038787838e069239dc1c7034d00961a08a3b0682009446b43a986921cec1d44025804a232c39cc29511990096348868f11ca1ce401285d11109009639c890711ca205c19a832f1412009416b81e1040e23fa39cc34111ae23941a487390f4a232a39cc34111ca241c29a854707da232c4668279040e078415d83490a8612243c387388fbb024c0f947878d221a3c52c8a63142a1ffc3ee84b10476194c38085c50f4229843c3860e8e73081c0f08335065e1ce416b48cb902e232a483cdfb0682299a47fc01f1321239e00783a091cb0d0452548cb8682280a3d2c207119a021407787a4804b0d2c1a085470a6a02bc46583ed040e233439c81a5000e03d4012807c8f4b081c04081a5004a001a39cc207119a069439c815d0f4a001a46bc01f1311233610381a8902f0d040108a3a8e3312c415d8de682ff09440bf43419b7e1a3c34a85a9041e1c6400e8816867f0d042a3833f00120272307c6290c1d232e26683a8917307bc1e148878d221a3c442c4cb0ca51e2e3b9878a819f001c06780f88bbb13442ee486b81ce00e23ffc7ff14c520de2688652902f007c4fc47ff947611ac52947dd94c628ec50a8deb14a51e9607c802300f91e4e00584628e9f27244d58ded12c11cee09380848e5b029c0ae80fe8e33378c4b7470b82ba0212371c91513f91b7e1bd83508db700744fe46bb80e201cc44b410782da02dc15081068bcf179c2fa855281ab035417a814c8d7308ac04e46a1821e037234fc40509d6152a2d9c68d0b651a66206809c8d0b1a4415985ef0c7d05360ba814c8c47173c058842c81c3003c2ab872c81b7038400080da8bff127428b83ff0a9515a629686b902b5141e128825517ad125600d8006891b081c0f0443f8bfe0d4a151c2a303690d961da8060869f1da435d429b843e0fe4046426b80121ad212bc8e709a9063e2e181598aaa154a0abc55d04d5050e23f80f881d70d1c00780ea82830284728413f8b86154a081c389007903b62ad8552818f031c442886b023620da063c0c71172045c49640eb87120d8a074c3470aa503461ab83c281970d1c05585c71b81031e08c8115119503161a3838906c900be1c4803880530cd40a0853d06821a3c34a8029110e053400589eb121100b620d845a805300bc34a868f0fba031c703816d0d221a3c34a894105ca139c01486a10db6050c059802d06760cd406280a9102e09b448c88fe818f1a3c34a8141066a0cfc01681f311ca151c01787dd0682010c0f387ff013a381c0ee81df014e02a41038e5313a900be0168141067e0cd434c81f30e7500b601680290d421d3c348868f0d2a250427381410fba1a4c49f85470a7a00bc1e1834d06ae24ec2ec8491087e02dc40b80c51c0d00be00680290d42150c29e80c7005e243405586e308b500be01486a1018e003434a868f0d2225043ee8693127e150c29e833b066a03442eb85db11fe00bc059845d0d3e09c2017c68f0d2a1a444a08693127e03442ed88ff0bae00b41cd80290d42031c00687dd005e032c00340d180521a843d286910d1e1a544a082e509ce1a1433140c78d320034348868f0d2a2504349893f1276176424880c70e9e1b6c273816d11ba0eb421f40c78d2a1a3c3ee80b701a100b600680290d421d3c348868f0d2a250427381410fba1a4c49f85470a7a24d424a802d1276176404483c30d320d3c39d8a2b087e08740c380c68113157c1b2402d801a1a3c34a87dd005a031c04488ff016a034640b80c5000d031e00681410d2a1a3c3ee8693127e15a42c3895f026a1ad44e24089805a02cc01486a10f4a1a44347869512820b9427386850376073c04485d70cc5022634a868f0fba150c29e833b066a09c422e80b101a100be349868f0a8614f419d833504e2117448b84810522188a016c68f0d2a1a444a080290d421a4c49f82e50e1605ec01688ff0fba00bc0638187031e15a406589a6805f1a44347869512820b9401486a109ce1a4c49f870b02f600b447f816d0db604fc089800d0fba1cec34c89070abe065400381bb0196))) (q (q (ReplayFast.packedGroup 6 0x1714012888f14c20094014891d111e2852014c025111e0194014842f086210d451389ab00320312014c69110ea1a3c02d82bb0cae12c449184170e9a1c243a28761046e236c2f1858b0c1200a202dc87500ca0cbc1a4855300b619441d38025111e0cbc43a80650692154c2e2891d110e1a5434885430a7a0cec19a89230a8e11744d58271086a23d42c588f88a8f0cbc1a485470a7a027c003801100320f0a02dc875065e009444786910d1e195c258805b0746248c3a4843511da26aa491c025111e0cbc1a4825104a6279c6f489aa80b70094447869110ea1a3c32b84b100ca0cbc1a4855303be171444385430a7a39141d2846500b61064003874d013e1c2422e89ab047210d4491491d865e21d41a480651c2d245625883c51c2924461a48dc69203045c434405b9c06151c29e805b078523f6375878091db0194217843111aa289a46dc5e5082e22f63828780912324dc20b46bd8d7a0d4a447ceb9065d21d619780251d72299a42ac00d03e519ce28683090ce520de13c84651219206e43a88bd022a24723a7c81b112204644474747812600e2371c2d503bd1a4e34988f48db723cc2cb88f4865f292c6df8a4b065e083c4fe8915065e292c34a868f12211b5624382968d2f24ac08a8882865f1b6c4c0406580ca1a54347832f0b4e1a5c4c083e311da1b8a34bc32f00ca36fc36d46938b3223622eec28d01ed0fbe00483ee867f375411b432f949601960128eb914ce009475c806503c61534348868f0ca619542ee8dfb0576075c5018a15035209e40d2823b0356062c37f869713cd01960328eb9004901965338693144e077c15d81dd065e1534348868f0a7a0cd432985dd106e12c4501820700ca26140a489ab0866105c3a387450daa373c3a783550756019a032c53d066a0cfc0058149135610cc20b87470e8a1b546e7874f06aa0eac03246938d2a1a4c348833b066a157c2ad89e714c221545338dfb142a09bc128890111fa166446d48558ab629842ab8a590c5221545314a39802226162a78924865f0cbc5298eb914721a3c34a89850b4d3b2e0fa81dc90ab153442a8024906f1534348868f106d0cbe1978e4d004914d61da83a4865f0cbc23f8024865f02ac2a7854d085a001c2668535065e00941eb837502ce00ac07c4ec9806e15d401c4ec78cc21c82762c6eb06a53b0e00c83629d8300340dd803c932300344c8486b90d6001a75fc0e300fd3af612a8182930b0f7400f8984910f17444434ebb88fe10b2511ca2306a13ae634a868f07aa169a75bc3791d59399638286eb08620d4c73284129d6b02c42164eb38ece1c72758c2d503c13abe2438e449d5b121c1ba4eab8da20412754c5a50d053a9e27484d69d4b07841d2807b1d3d3a8e00d83629d43089c2de4e9f8636059a4bac97312ea152a74ec5d1099e02bc215456b8c5215aa74dc16101093a661bc83749d2f198c3b38e349d2b10bc258842a9d2709e40d34e91899e02bc72e4e8f80422b12746c2ef04420d0a745c0211af125764ae895b068538661088e188adf18a42b74e898502067a743c4310bc93a1614082369d0718a42f04e81880e38ea73fc53f0a9205d40bc83b900c139f624480f89cf710c45e84e79804235da73bc22d0b7939d608480dc9ce710041b94e71837a0692713ce270ce139be0548d1c9cdb097c12341cd839a39ae13287d69cd3102435c4e67882a39961bc846506e9398e058824a94330e6c50c4e5f88fe39341ba83ff1cbd398623f84289cbf0dd46f5838d1c11397623f8dea9cb71744215842908de3822176c65b0ca60bb43364e59855a18fa729c0b10491390e0108ca09c830e2471cc47f06e938ae0108d489c4302d472b4e1f8042351270dc00f06cd383e00783609c1312f4262854a9c0f156c1b14deb8ba210b26f1c1c51ba70a1c0d34201840207060e081a49ba318fc2c34dc9886a10526e0c5c502b12c661cd88ca94b71acc3974a57885e291e00780c494770e0c1b94a2b803a2cb250cc00f119528261c883728dc31b8419249f9803a2c924f8c39106e91dae15d876a93d70d142ab855293ab0424005803c939f094411b49cd925a19524e4c465138b0e241ba49b3803e2c624d7c6290bc5269e0dd81a69333057403e4991837606524c4c253046d1dde2af877692df09a40cc4965836e06924b0c5e312bf1d8437f49518376064a4a0c1bb034924fe200822f1c7524f613c81a8927706940d58180927306ac0d249378e0a1ba249ac213034924be1f18372925b0bdc3364917849e23fa486c43504a6216a484c4330ee5241e12888ff9bb608da46ec28d03511ec61a280068f4f0d14076c5c501d91e8612681e303311e7e1a387508f2f1a9c3dc47898abe0d9a3bfc5d305a61df605682488eef006c0cc47739be210523a8c5c50ea11dbe1a386b48edb184420c866f0ed712c432d425789d6095a067c09f019d1da60b68e0e820f124c08346a180161a82081c00f02051d760b688dc8e2b0abc70f46758d262542319c68b0c6518c634586308ce31a1c33a41718d0e19c2045c171011518be345862e812305c4048408d82e20232082c16f0209198e34486628dc31da437047098e2a1c22363c7150d8d1ace38a86b287f71d741fd46d98eba1b62362c75d0d891ac63ae86b08e7f1ddc39f47378f2e1cda3aac7a70ea91d4e3d887528ecb) (ReplayFast.packedGroup 6 0x1d8c3724f53823208e27a8c5210cfd3d3e21889ae9e9b082c0fe80c49e97093c7a4c1850472396e0f182bb03bd1f5e18681991cb61f5a7a3c3851c6127f61fe85d10bfe17446f589fd08553b1621984169bb711f47224089868a0222533c6c30dcd25d619382cd1e223c224abc1e703011b5619c8173065a05dc07b86d501f1255633c85a6929f097c3eb494b807e00e400681d492930aec11c48e7841216aa450c17902ee22560048038911710c44d6484582e605dc053829501ed20e60d585849023152429f89eb0785203e0bc817300fd1bce3798a36900b15140bc854902ee00dc473803e8fe305e40b983d700fd1fa60568a668fc3155452a46f3899a26f2376cddb0471050e0b981770156050a0c6c5450a6e152429f89750866260a016c0090059062672b86cd0505055e17286628177155431a858480db1724123402d82f205cc01687f102ea209405d815711421f8444581a1112a01f40368948805b00b4005894a805b0004379817502f206243f480bb0bba25540bb817301ee09e4016823b0e0e1bac0078957016e0d4a0c4c00102ee05cc37980f704f2003c4ab833902f20ccc19e832d03121f84035894900fa003401f800b129e06844a5880512a61bb40cf402d800205dc0b980f701f2003c4ab8175057606340948845129a1f8408d8839001621c40d0894b005a254c43780210866256423f895a90173b1438348059b9e37641a980b903051f860bc8177035600fa379c17902e605d40bb87e1100a202c05d81570312204440781a1007d0636000817302ea0aec08a81291299055e000817302ee055a05dc17902ee02ec01f418982f205cc0c4402d8a8a14fc01640bb92a600040b981770016252c05d815784f203da05dc1ab02f205cc0bb81570fc2202c05d818983ea01bc03e89488177003c4ab833906660cf4196800d129e067c37986ed0dd637641a980bb0305055e0d5800f12ae00042a2833902e60ccc29f833d065a05dc05b80b50d7a253c0c4818d11e2055c07c847f004225627a2c0b7082921160ba8173104a05e43f4807d108a01bc4a44f1588063c527a1c2af054e069a0a6c12909de05327a0c037007a103435c4f3f807a00dc24e840d04e53cf610f83f90b651aa61528499020a1aa40474f3b86960d1c24e84889e7301bc18280d486230a9431740f58162175407a824b0622059c23d8f3881eb1754058831701ea059c79cc51508593cde251849b06e93cd6297853b07d539ce20a8def06a528561eb83a48b8317047398e3a8b7f089c50a85bf06e53cce1ee83a49e630a4c0d44f2f8d8e1cba2dcc4010b713cb60dd800d0ab239c4795c1971322069c18a82a700493ca60068f211d813c9e0f781de9d8300dc34c8ec08cd319a4336852f09da1a0c32d4f25863e14840b34f2392a20a9c4d34f218556069a78fc1df03c207b40f48f1d840a031278dc1d71ce1244e0f789129e33100450a81dd03d238ea78bc2ad0189244e0ee81df0c12244a78ac22500f20272789c52f07853c4618e831303c13c3e25484a501113c3618a830d03c13c2e18e8eda9e13195c783c65b0b8a19b2782c01b0abe3bb40cc819503be0b9c77b4f03966a0f7466847898f120e92780c5a71dff16bc751c2271c751e2600d855f0f120e9c75184a30a2213a41ff82729dfb029c6124efb874a385477ac3731c8a3b362878ecc8a37146c74f4913802607bc4898ee91dea0662759ceb30cc53bd61738ef49df30b540974ef783be07741878ef584460312779c4f902993bc639786c701853bbe0068eed83960652775c00d0396065a774c1ef0026244c15781988b7f102c2df4ee1801a06ec7704ee7842606a2772c4eb07853b8e27882729dc3065417781969dbf121c07d43c187fa0faa1dec3c10a760ef24a8c00d12a13b7600989509db714747544ed9856a03da76bc37b06a53b561038e5f9cbe1232769c1e105d20772768c1fb045e0692767c20903b93b3624e83429d730b1c0ef4e9787660e141394e8d83c2397e0d281dd061a396e1548e029c7b078470181dc9c5f0a1c0624e098412382418881dd035206941438e029c1308240f04e0384520ba40624dfb88760d4a6f4c4170d8e1d32531c17902ee298a6dfc9b9026a265a531c00d14c517760b981770bb9299e0b98175059e04a2531c1bb006d29860bc817314b3081c03e415788b2055c22d4a538e9a1052525cdef082d289e2ea8428942b10042d182270b7d280e10481a893fb126c4f3c51704e526ae33c861c927f16a42d7893f03492606080827901f524ae26583a69247174c124491d84be0912476c09300120fbc030888f85ea0522443c6171cb114ae29385290a560bfc74b4875815612042e684288ceb0adc33a429f853e176c31743198a320c6430d867e907f07840ee82e9045607ca3fac2f70cd51c5638a804500921fd238ac83f008e1fa234fce3b0d2b19ac348cdc10cd917a62f485528d1f153c2c0460983ba0c3c0ef45ff89d613c4215454b876e0e92012c0251d19151e0128e5e8a87009472d453d804a38221a1c0250d3d0cee01285fe866b0094717432f804a38f213ac0250e2909ce012854a818b00941a1406584ea0cc4139405b801204343a3402988d60db2012c025065e21d44438029111e294a014c87500ca0cbc1a485530b9600944478a6310ea019419783490aa6)) (q (ReplayFast.packedGroup 6 0x1a5c273866282e305e43fd821b043e234c2bc892681ab05e40b9816902ea1b8406a811505ba1f243f981710a4614a42938493091e125c24c88c1118622ec463818903f2031c15e830b0e46086c10f888d09222312185c54502e60a8414e888d113a17cc33a42bd8a8a0ce40b987bb0f5a19dc302863f0bae17b42fc41f98a8a14dc19c832d0c2619047b2863e831305cc3e4817505f20bfc45184e3018d05c60b980d5022a05e43f987c905ba1b8419c816902ea0ccc0b8888d04360a8415e80c70616231434683f903120be445184e3118e159c0fc870d012202cc05a86b7113a38a437a86330546175c0bd827683f30a8410d817302ea0ccc19e8041008604d43a78e5703e61b3c0bd86f705450626150821b064a07e41a78188861705e40b987f302d2152419e85bd0b3e142445f8083112e0fc435d82fb12860c2a15ec6e1054205e40b981150fe6086c16e81690d0e0bfc0fc8723064a04d43dd834f01221494338417182e6035408a81790fe61f24370816902ea0ccc29f8171057a0c8414c82a5053a228c463889d0af223141fc84e3018e185430286171186141433b87b90d4e201c311c5ef0cd918560b9811502f21fcc16e854506721a143208e59100e23242b185d70cc61ea42c48f3c89c7151429b8339065a18543208f651cb10af606a811502e61f240ba82bd05f60be417f88971146031c28488c509c6162c464457d8a6e0cb42be44e383420ce4199853f067a19ac336818f09c515f634186810b961962284c549067a16842de42bd81aa04540b8817902e61fcc0b481750666152429f833d057a085c10f8897118a16f424885a30b4222ec45f80c71e120fdc284866b0ce2201c3cb42bd81aa04540b8817902e61fcc16e86e10a8a05a43918283064a1eb4366834f068222ec2be889d057a231c33a85d70bde201c2fcc66311910af606a811502e615f444e86e102f21fcc0b4817105ba0a0c3668325069e0d0445d8491118a1c5c38787230f5a0ccc29f82bd0cda17e42bd88c08afb05a406a811502e20b7414186cd1c421b822bdc0b71cad0af606a82dd022a05cc0ba88071192198c2ed85990bae22743a7881704620af2248c549067a15ec71d434187ee0bf672b8189826a02420b8c1730d1a1a2c4628579118d0356370817902e605a40ba83330a7e05dc41787ed05fa05c4441866d01aa17bc2f6885101b621e416c829d0172124c4a281f9107615e443f821f031107e610d818881ab14fc199817502e2220c335866d0b8a05cc41782fd0f8a1b842a4833d110207e471d887f0922035416c885103ef17dc2a940d582ea05e43f683f9043e1264152868b0bae05cc4178169065a1c8c38b83250f3a0d041a786330622159c302883b0c460354037807110923b6c43b40d582e605d441787c502d203540fb88590afa2122311c17502f21fb40b9882f02a6023a2bec339067a0684271c75103a912460ba8171110614fc1998f070cd50f1e2e2865a83f305d429f83330cd619b42e287c50cb6063e29b832d031e3d920b8c17302ea20bc17e81790fda1b842a4865d05be138c44082a5093205c432b84910ac607e410c8217043e2104424887f0b4239da0fcc65d0cae1264152868902ea05e43f68173105e14dc0b4832d0e461c5c3ce87410ef60d0431886050d062034705887f0b3e168443b88490a1601c41e3802103f112460ba833d0a9238ec2c5887e82e31a240ba81790fda05cc417853702d2152419e832d02e219fc063850d0922158c71d887f043e389a248c17302ea20bc286868902f21fb40b4849110fe087c1fc87230e421e7432f8632892305cc0ba882f0a1a1a240bc87ed02d2152419e85bd0ce21ed43dc87bb1c521c8c31982170cbe212435385a307e221da0b8c68902ea05e43f6817302d2152430284910ac618c43c8879d0f5e1c8c10c8217043e2104424887f1cee16840b880c689231814344817502f21fb42a2817302d2152429f833d1c76297443f821f0aca159c2cb85990e4621c441d881b10821eec3ce81710c5e124414f80c70bae21e4428881706ae11642e780b10496186c31144e385be1a240b98175105e0bf40bc87ed0dc2151419c81690a920cf448080c70afa38ec320864310fe18142eb821f02e21ecc3dd87670e46198c14e84e310a217cc43c457d82ea05cc7bc887f0b2e166440d884102f2152429f81771ef615f41cd8e05006d3dee0bc8333067a05dc01f8039039e115a7bcc17902ee3dde2bc8577007d240632e85450a6e0ce419689010cfe18fc2e28658920305cc0bb86150c2603f245ac17902e61fbc10f88b290cf05cc0ba88b5022e219a404c17302ea2402401c17302ea05dc401811710110a6e14d81351cad20360bc81750fda3cf41f8887f0b3e21da403c11509ce2322370c17302ea05dc4068115100d15e62a4833d0af238ea185c08f0d4a0c2a06ac2990dc203527bac487052a03f2480c901116d3dce0bc817506660cf40f9801500c13dc605482469edf17442658e151db6196a7b6c46b1b913dae79b82729ed308840f94c9d86e639141bc84651ce52ed65da8bc1086632725dac431086a2ed27b3c2070349124624885d90c5d3d966e0867e85670acc2f986429ec7113c22982729ec3083c0f04f5f86ea0ffc7224f5d9c9609547adc5930bc93d66177826c9eaf0e9c1fe8e149eab) (ReplayFast.packedGroup 6 0x5cc0b481750666152429f833d100601c43e388230fde063c09b8867054a01cc29283f907e222cc45585bd02ae168c34f80c711262024183821705ca389a039c0d5100604dc4338499054a063c0b9817500e2208c27081790fde05a403980c70a021a9c29687b90ce20c8c14d4073831e0354401813710ce12640b9817500e2208c2708169031214b436986a30d4e1e6c15281790fde1f1c2a4833d056622ac1508e3b0a12158c09c88930c66202410b80730bb20d0404688ad02e2229a150c17300e2063c06a8803026e219c24c8175104613840b481890a5a0a940bc82a10fdd0ace0c780d5100604dc433849902e605d4038882309c205a40c4852d054a05e43f78157054322d414dc6d30d460bf20c4c0d5026e219c0b9817500e2208c270880309fa12d427f88af11560624141c5a503c106d633c85450a6e0ccc29f84890ba202ac32c813b0855062624c817302ea208c3e38537066614fc19686830d02181430c86590aa619b42fb85d70bea226418888ad016a10f20abc549067a167c2de4137831e05cc03887c701aa05d40ab8189026e13f428088af03f2031a0c7c17300e21f1c0ba83330a9214fc19e868d0d0e1a2445980c7116e38ec0c7866c831305cc038817510461f1c06a88030a8a0ce4249848f092e22b445788a703f2031c0a888b502e2062432086430566185c2f68899113e202417180b5053a0c0c3b4418982a222d40b988b302ae05e43f7856301220d3c3bc85b282e305cc0bc87ef02ea208c2a4853f0082011406888a882a3152419e815082af05cc0bc87ef0a920cf41fc83f71166229c0a8c5771c7504de06a817302ea01c441184e102f21fbc40181690a920cf4353871d0a5a1eac37c8e0d0d461b4c09b88b31c7615e42bb8889114e086c1508340826f03540b9817500e2208c27081790fde200c2a283390666152429f85b1043e04dc2eb866d0c8620242b185970b3222a43a78151115a055c44c829d12320d0402080d1114d055e0b981790fde055c020809082af0ccc2a4853f067a07cc1e18559030e0d5c2c1415182e605d44118333067a02dc2ef875d113201040f9817b030e222415081b4826f05cc0ba8823066614fc0ab88b70cda17b42f788ad11320a742bd41078cae2992038c17902ea035408b87e7026e21941fc821f02e601c40638687020e140c4018545067205a4199853f0ce21edc3dc85890b66158c0a9866b1012137c353849910ce05443214153866614fc78441518bae1ecc3b387b902d205d426f86630d4e0b8c249884b0be6217a09bc17302ea01c40638687020e05e406a81170f82140c4018549067a05dc2de8e3b0ac604e433888090f6a1ee43dd84df1c5204dc7bb8866826f05e40ba87e702d20a9424c86330d4e19841f8872310ba085c2d1884280e3041c0bc817501aa045c3f387c10a06151419c817302d2152419e807110ca16f471d85090b3e04e4421885d01060544404821700de0fc44c786890cf237044c6863f1316219c315862d1d8d01c60ba80d5022e1f040b9817700e2054c09b886682a705e40ba81170fce210c1fc868d0a06200c0b4849902a21c4c36e8f3880e3041c06a81170a6e0cb403886830d0218142e5815310ce054406a880309320a940bc8175022e1f9c1fc868d0a0605a4199853f0d4e1e6c31785d70cda19620a9c175022e1f040b98177026f138c0fc80fc80e305e40ba81170fce0fe434687c10a06200c0b485a510ba01c40a8813710ce07e4430848f0ad104de24c813682a305d43e083330a7e137c26d886910be04ee2f3866c826f05e40ba87e707f2087c34681690a5a1a8c047410782f205d406a81170fce1f04401817306460c240a883050602031c42188570a12138c432886707f21aa206ac17302ea03544588137124e041c1848305018e1424474410782ea0354431817311621f642a4833d026e249c2de8e3b02721a5c17284e702ee2054083892909320a940b881790ff605a409d80c70a1a19c43dc87bb0d4e1c8c1f88217123e168c474413b8a920cf42de81790ff605cc45881690a12167c474891f042e142c1f8872082730ccc29f8694826f05dc06a8815020e24a424c82a502e205d443181790ff605cc4588169043e0fe40a98139026e04ec386415382ee20540bc87fb02e622c40a886a88273054c1fc821f0e420c9409c86d11cad054e10f815502a60c941a786d10535041e0b880d50fb205dc40a817510c605e43fd81731162151419c8169066614fc170810705420a6414e88d3120a23bc2bc84e3124e031c1fc850d031219b431f86750d2e181448d84e7092e19ca0c4c177102a05d44318173116205a42eb85f30bde248434b84e509263aca0b8c0d50fb205cc45881750666152429f833d0d1a1a244a389270d2e1a4471d410781aa0c84170817102ee20540ba886302f21fec0b988b10a8a0ce40b483330a7e0cf41928e3505060d3c36882bd0ece1bd448d830b11a6041c49081890cda190c34b85630aee06d4493817b07f2166404888df008207ca185c0d506420b840b8830a86431f640b988b102ea0c2418080c709c62412170c17501aa218c0b988b1066614fc17082e511de188c34b430b82ee20540ba886302f21fec0b988b10a8a05a41928e350da21d9c15e891b0cea062449084930af50af6368834f092e0d020c4c5d70bda)))) (q (q (ReplayFast.packedGroup 6 0x149e167877c8a4b2da4230c3911d59117e230853908bd148e12a8dd90ec2392c2ce8e8687e305441f8450b8a0a14261aa872f0e5628d43b28f5b030914162ca8591030a12642f244ff8b2a16440c28e8709331d94373449180422c7a1f8c0211675054624c8151069a15341f884910ac213fc5b543f182a22e2c1f88b7489ff0f54504449980421262273c17702ea036c4b4449982a2153459e8b45092319e4248415182a212642918679069a0d3c282850b0a12123c25f84e7057612c427f4509886214245b845238932148c2188b7113160c92291c5250962148c70a4525882e1d146e7835507560e94291c3d516e9142e592850987aa3aba282c971064a2d2224cc1510042126227fc4ff0e9209444c544ff89c615342b0848f096212fc20b84e70e9a0aec16687090476031413c863b0c3d123e2a6848f074d12661a7854d163e2d0459a843104a21262273c54d139a077a271c1f11d71137e1db827289b713540194499968a19e424c82d90c3e11943138415117a178a24cc96d04f23c3448381e31d720a2c062449793060c945b5449395f610ec5c34491899624ac247c3b705d910f61d28e15075612c46f943f7886210cc58043f187aa376a1c1c4b107560e9a1c0c0c31c9604cc0f18066869f07ac0ff81dc868313b4496432587aa3bea191c1bb1d810c860f78edc86230d2449241f789e207da185cf6f03c10c1e0dd8f28860b15743eb430387063a5a0abc3fd02ad0c0610281a485ff3a340d442fd83f6259217dc0090e8d0be62ea8eb485cb02ac75d42e39daa3b9a170c0a90bb90b7e0b98e0885b3172c70942bd8b9626aa159c5c912390a8e10485ae85430c7475441518152054214fc31f1ea10a6e5318f2c851f0d147874277893e221a122c0b1144d08ce27b87f4843f1754731421b8baa394a02bc4f500ad085e1a4855283f30eac1d241b7834e06a40dc81b71e3907de22d8541078506d61aa83ab074e2c9a0c4c2091725061e010801f0abe156c2ab854d16562c7c5978aef02e22c8412981b5031206ac0c381a4836b1bfc11b8b2d031f09e45014171851a05c47a18f7083131d843af801f00422c7c129818902a62cc42b5858b1d05062600f8021163e061e1048b2c82e30a340548f7104960b9c13b4169830609441278b0082af14ec2a083ff06c60d842ad845c82a70a540d441518b9e0a44123413b822a214209cc2510d3a105209bc17302ee000407c4107874200e206ac6590cae172c76d40d18b9a11f421640c787ba385205cc5490a7e0d241a283b88123137c25c408d84120692039c5550c6a1602019c17302ea04b401989bf00e605cc0ba812d0066271a039c1e11c2a05cc0ba812d00660f5410489bd004226e2038c70f057d00ce2a2833902f205cc0b48175066614fc0bb80d500e2046c08c88010fc600cc418868d043e0fe4039808d018e054c17f866b0ce220d43d987b70f5e137c16f87670b121c4c33185b30932175c2b1864310650236039817501aa01c408d817902e604643f1803310620fe434687bf02d20ccc29f80b9011a3cf43bc86a709be136c41a813b1055023606a80710236046405c808d00e605d40bc81730fc600cc41883f9043e1a340bb88010a8a0ce40b483330a7e0cf42b180910c0a19e4335883509be0b7c2cc871d0e3e1a9c3a787671c52198c2eb864310660a942b3829f064a206440f82f9030e205c410828f03a902462b180b902ea05e40b987e307f2087c34681771002151419c864110660a942b2882502ea05e40b987e302ee20040b485490a7e041436786cd0d4a1c7c04884dd09b6010441380d110550236199853f011a19b4083853f066619b42be40b982ea05cc3df81771002123c24c882d03f220ca046c07302ea0354038811b02f205cc08c87e3006620c41fc821f0d1a1efc0bb880102d2175c046883509be0b7c33187ab0d4e124c2478499105620b441985f303f2207c063829d0a5502360ba80d500e2046c0b981190f7e0ccc29f866b0b8a07dc06a8071023604640ba8173103e1efc0bb88010bce20ac06d80b9135101ce06a8071023605d40b981190f7e05dc4008537066614fc19684fd0a0220b406380730d061a0430d86191042154c32c866d0bea17dc415881f01b6091405c8233133501ce0ba80d500e2046408d81730f7e0ccc29f807305be0b6441a881f0cda17dc2f4407380e2035408d811902e605d428080c709fe20a42d2881d05f605dc40087bf09fa20b40fc8833054a05e43f1803310620fe410f81691c161594412836f036a0c6451f81a90042281a019c0d500e2046408d817302ea152419e85bd0066140427f80c70b3e20a2019c0d500e2046c08c808d00e605cc0ba87bf0a920cf471d8139106a0b7c26f86890ac605e40bb81690d4e14b438f87ab0df21b4c39b8663026e20941c0834d006620cc2bc803e8067175c0b9817702ea20042a2853f054a176472b8033105504de2eb808d02e605d43df8549067a38ec09c88350ac605e43f1817710020ce41998151092220cc40c82a50bb6086c151881f1cae05ec0598276811b05cc0bb81751002125c24c882502a220ca039c07102e6035408d811902ea1efc2a4833d0b7a38ec09c883505be1a240bc87e302ee20040b4852507e20fdc414882502ae168c0a880c7103a20cc17f8217054a389a038c0d502f2) (q (ReplayFast.packedGroup 6 0x77c24986850772019a249c1df0d0a019c204805e888f1864104834f0352078418680c488370ec426f43f787620e942018061111e018a100c3f7092505461008151088e0544100834d0a9a02ac09d841a8b6b0c342da413b8a9a19da08dc68d0236207c08c889c8237046c09d468d909623bc08b88988d130e3c1ba468585d6052233bc46f1e6e10a220dc0ab08fe106a0a8ca3902a119ce3c189ae82e338547ab89e682a308040b881508bff202c11c45f5850e3b640d345b5861e06a2283c5070189118e297853108c5166e33c86528a0f0a2418cc1c3034d06d6397835282e310441a6854d063205c40da80ab085210b420d84a70a6203ec07c829302ce13342834567852a188220dc4290ce610b218cc4710632159c596431989020d340b88561036a1cec208854d04f202ac6f1847b0b3617fc18c841b074e141e2838b7c863314ec21584bb097a0f9c18c82a28b37197c1a6854d08c610ac33b8b4b0bea23cc4be82730b6a23d42cd891715f106d61a68561165e2bbc5908253036a09e439d41b5846e1c1c3758b33164e132c0da45678ace2dea33bc4cb0bb6263c139467582ee19d2223c01108fe111a33ac17501ad089e1b782270ce9111e052854d0f2a39147af842d088e3cdc288832f04e605dc06b465f8cbe2c041278b528ceb0dbc2c384010b4616f2339c4e908c519860c1833f867e1b9a0e0c4e3018a07ec0e04227844e161a316c13300cd18661048ed28beb0d341d585ff0df60ee40d585410b6a10146e8457583c207740d281a9038a3c34701420182a208042ba898316ee16c61928b848aeb15d44c58b7d064a2e4a2bac5b1069a15d42b0459f946a1c242fa45758b3e18642ba86608c33167c3168745193a373c1ea861904a22d42338c20905fd15d6397872b0e121a6c20a846506ea15d40d38279139e2d2a330c35316960de41ba84650271167e2a6859e8cbf094412a8af28c6709442fa462d882a11944f8461986aa0d4c1d58379074e0e9425883d50796399437487810306178c0d58627034a3a842c3420182a216c41008a39170e2bec12a8505170a0d543978a350c31080651c82008c470dec291ca4b06a508060a88523069a15844c58de3172606241008f311da60312291c1510a460d342b08b7b038e0232291c34d0ac205442d885230bf22dd45b78b4904123842291c1510b62188c3168523038e069c13c82370e0e18be375870507070d541c184168a472bcc2918b5708d62d4423b8b548c5b05440b8c54d02e1188e2a6825104aa05c4579461b92be179230cce4b03c63b3a30ac2bb1bad184e37487070beb17d40c145f984a217dc1aa872f146a1c240c28e5b1bad17de1d583a70962105c46d87450b3a37da09cc251082a04e43a28dd91b9e06142ce83548beb06ac74982368a47242420a85230e8917ce6e7852306a9162670a8f570b12123a2f7c7450e9a37642f6c7091e9516c659385b10bd325ac1928b2c8bcf27c41c88a09038e0f2c0d281a71d4209dc2c345df838e00f22d8cb2d14722ca4597854d15de05c459085b1166216ce10481528b63094c592846b1eda24343a282790ec2069c7a781c7165511de2a682950cf20b640d3861f08ee15cc15b86428b3f0a347b8415189220542295c225042912462cf84910a562e1a2a5c02116d505460a8854b16f5159605882468a97152c0a885650acf2e5c26585668b1314741f6456582a22cb22a5c15116f6054459f854b170a1594596438d871a11d41ba4565869a2e4c51c845f15fe09542b245778dd2060a2b2cb93130e13fc5cb88f31df6138c1d185648acf138c2b2cb930a9a0e9c1d5888506aa196439782bb05a21c246eb8b508a9700845b7449788b2129c06b441389d213c41d3415182a215342bb8413092e10bc0558e60892f10bc2488567170d1246218843b0ac9104e2178b71086210ec5b585b115ed05460a88491082615dc5b4859f092d141e2c48b8089cf043c01e4497892e11941a689f10ac1125e5bf8b3b16fa2ddc51c854f15f2095420a874d0e123a1438d8b4a882715dc209849707aa38541d28ef5085e262c21d84e6892f153c5b8843108762dac4528af6882715dc2488151069a16cc2098465092e152c5b8859f0a0d152e1ea8e448a0f15345b58507082e12c41d38e1507560edc1ec8b7506aa0bb439782a10e1238445a482511d09141e3a687090a0e15f224bc5db131a2dcc1ea854b1c2a0dc42b0838d0ae209cc28985a6882716cc2cf85df092e179c2098b708bcf15f420a87450e9a373c384835507560e941ea8507813e02a42838e851691177e5b98b8908270f5470a83a509620eac6f884128b6725b41928b388aef12440a88577004216ca2eec01101b9176e1e683b10749176623884288b6710bc5a0843108762cf457885b18022029473a4577804215da2cfc0ab0af916265bb85891696165e128850a8b130b4410d457d8a9e370a2bdc915082515e60f18eca8aef2d0c5a0896d167615dc59e8b45099624ac70a83ab13fa0d54052872f0e562bc451a87651eb915de2a7846b082a1d146ec87611eba204c578449189222c9c592896b064915ae265892b13fa38522b4c4e904e514a639785288acf0fdc0088109013e0372292c62705790fc616c84e31e2e0af20a8c34d0ac20fc40a885248acb28e457d452b94720fda294ce9906a5) (ReplayFast.packedGroup 6 0x2e4a101c369003e080a3dac09f17651ece04f8bbc8f5f029c5d047ad813e029c5ce479d813e2f023bec09f014e2eb23bcc1010181191e04f80a717510c4604f80a71755080e031840301520c443bc864704061bd43ce83ab06a21cbc3848a350aaa17b43a781b10ef91d3e1a887270ec61d3c30147ab813e2f0a3d4c09f17b91e761bc80931d7e0bea101c6470756080c1a8872f146a1c24010877d8efa1c823cbca610e351df67a5809f0ef726a438d8bce8e43284c668871b840e397c4664647882204922d3c09f1819159e51a87091e9113fe218825109fd0c4603184030ef2104400081250ace0c4437a8bbe8acf104409283ab078a0f6c101802106a21c9c398836d005211942a689e5190a32fc20d86370acd080e1ed83791142016c20d4125812615541d883b700020f7470a880f1b9a1c840928ea30426080c20d84d50b4e016c0868647094612a401b821d055e075236ec43108791b460538c1c8cfb02ac69c406380c6100a2f6c09f1811018e049809f00c517ae04f8bbe89330a247014139886204e2201c053080602ac5b544038152014c5a48b250ef2156c5ac8169065f027c57b4283807200dc1bc81ab0c0505a621985ef1d8a12c41d383ab02470d54397809b946a17b2029c09f0ef2014c091855b013602ac5ae409b8ef2014c09183ab0152026c0b486df0e5e28d4384832f1e92093c0558afa82d315540558b8282470ec41db83ab0152048c70a83c50ab61554054840302d22c8c5a38af516be093c5b084e309321b9c6ea823905760a0c7844499830a060c0f181b103ba082459b41698aaa12640b487270e5e1cc451a87090bd60dec01480210c823d2c5818af102a6082457f464196aa2cd40a9820916a117ae2aa8afd1e962d3a24cc54d15de2424232846b165a2cc433c82bd0bd6194a201c55b16662d9c2aa81690e5e28d43848b571e962c120b4c6df0dba0d52091c3ab074612c42ad8169024612645a38af508062d8224cc5550dea2bf436f872b0d36106457f846b0e362c0a201c55b0e362d9423585ef083105a657786f51645048e2ad8b670dea2c12029c09f0ef2156c029812316ba24ac5b3412380a60e94031840302f20e9c3bc80a9013605a408683a5074e018c0bc840302d214e400081230aaa0e941e283a70a2202ac1978afb1706093c48b837b030a09e45c586e50dce13443988dd506da08e423282bb1d4a03f2197c0ab169905a628882730976126204dc0ab1651014e1d283a70a22018c20183ed09621de42ad8555015200043bd809b0a7204340298b4715ea05a4091c1e300ce048c34281de82d3093c48b818504f21ba45b387050832119423582d916c9014e29c8411074a0e9c288806308060fb4000816903c6019c091805309c613520b4c4b1000205a40d5803d06f2148c2198afd03620234578416983021b9437487630dd61c147628afd06f61b7c2c6856c81371de42aa855b074e0e94031832f0135018e000816900c6018417a86d0865f05dc1d283a70a221de42aa80a9000215342018099065e0fb41398067082613b4073810b01ca3d6410e86410c4a19f40f880c4813712c43bd85110002026c19783a100ce228401e81e304e606ac25f8b6703021ba43828ec516091dee5778b231656188e21986228ef3027c0a8409b8002026c1ff803882a3029c0a846fb8866093c37d450594ce03021fbc253018104961d1812500fd05a600083a7024601820a8c77902a22c945b8897715ee12445ac83b507ee1be45b5415182a202a403280010ef6197c3be8535076a0e9c288879707ee2d340ab83ed02d210bc707839904e6126625f8b8a82d32e1c29a80010aae2e0c1da83a70a2214141ad841308ba129426a810d09360af401e8b89035626bc24c81688a0b141447943f78a6a0ed41d3851100020fda3cbc0011ee61a323bec151015612445ae477b80022ca44b5849116460ed41d384c307ef12ec20f83f704e60e64707415181520004208877902a2197c248877b15ea2c0429a83b502ae0e9c258879706c210bc3be47978a2225a41cc8273097e2c123bec41711b61d142c98df68ef702a42088779092200040a8877b0a6a0ed40ab83a70df212c4288898b16a61df42178e0f073209cc25f8b9a8efb17bc20b477b8ef22d8c4b986f90e1a2d9c0108b370383378c0e0477981261c7c386876902ee038c086807f07b6106a3b4c0011d911c7e0498001074e1c7c476415180ca05440c38b228ecf24dc75e475d946a3af23a7c58f0ad91d1e16881de8d3f01e402f453b812601f4107853b0d3e23b229dc52f0a760f923a0c25508760304391cf2f06a91c8628a8513010a3a8c2d3471f89de018238dc5550cf23bfc4aa470f8aaa083c1a78e3b0b551c361da85608df310d41d384b1082e1d1435f8dd90703000412a83808deb10cc21e46e1841e373236ec43315f91b460a4805d0da1014e0a480530da313bc1d3405f80be018c27c81488d9b144475342279412071c0d281a704ee089a35dc6eb0e0a1ade73383528d53106c13983cb07491a7e1fe83b88d3b38541d2850f09d6135234bc3d308351a56000839100791a4613782f101b11a360ba817900bd14267a180c485df0bbc17381de838315d410281c0892328e424844ff89fe142233bc315004912460a8857d015201920a8c49102a1137e468860e8927))) (q (q (ReplayFast.packedGroup 6 0x4f413486628f472ec43cb801f15dd180e00f802116561e5c6414523813e048c291855d0f45148e091860306f60d34029836908be1edc29184b1074e3d5c1e1853909ee0e8449985930b16238c49887b9845a38ea3dbc43308622a523d1c05315522a1437a83dd003e29b2301c0530c062ba436e8203803e080a3bdc209128116ce6868db70b6636ea311c20903ba062c0d246038aba155455341f987ba07e211ec0a7173d080e57383dd14f5048e04f8122831f1e5c00f8a7283130eb436f41238246014c11e85550aae080c362801f031e05a40108623049e062455784351bc9080e3f18021040508f6118817b00a608f42ad80650c06007c0c7824f040210d4010818884031c1420b841509620e9c1ae835906d623c20c4c20103121e5c68b870f1a1d06265a081e7031224f448b420195761e5c53f418f803e014c010870d0f46063c57882010e1e1dea0c7c79703ce241c0c78afe8f4729ac3cb8a868e1b2f443cb8b008c07156c37484770fc62a54606802103ce17fc5e8449988623b5a11ec23d0042007c37580530932180c0b4862319c22cdc3878ce68c471e5c53981e7122e063c5b04603847e1b7c3018797075a2a1a301c3ad14d512662708169093113865e6879715f908f601084770dd2014c27086e900a608f45458bc517d2079c2ffc209127508f6029801f06f608f42ff8bcf0e1e2bc22ffc79714d62bfc1d6820912721d3a270cbcd1522079c0c08c090356023211fcaf50f2e2f12101c5570aaa08fc0b48a29040508fe2aa89ad047e2f4224cc71b16bd048e04f8122880730bc4e18c6f18e208240ee81e10352069418684988247048c201824f013611dc2f787830d8a029c3018435082e1054152c0c10186178c233846909c20a942ff84b88c07156c63b8c730e1e26ca2ffc75b0da60412201c0a7175e2eac387801f15d909a63d187530971048e02981230aaa09a405381691532312c2f78c4903ce10d47b68415120e3134232827905b2313a134c1230aaa029c5d684ff1745080e2aa8ce30406358211fc2031819048e029823f074e12c413480a70246188c54c85ef1892079c20c891708ca11ac13c8c4f05b23132091c123188e0eb454f4269847e0e940538bab003e0f74576423f875608fc053812301361cbc36f8c49189e1c3c00f8b0c8247311c2198122847f0eac0298647014e2a0c5d181e706f6180c5d58021035602345cf423d80420806582879717a9018e104861903ba069411481f280a7014c2ad855f0aae018a090c1210db21c1a031c01f06d21c34031419381522f6a048c753096d014e055809100a6356c0298091143e111c2014053813e014a064c0c904020852064c1ef0002089411188d70192064a100c00103de1a3417e87b912a209a40624053840208f405381ef0d96077479386090d0a235c0298093047d014e11e81ef014e1b2c793868511ae077410080530c12024c190c8d7044a07bc10a83211e460bbc138423d813e014c3dd420180a60d3c00087d70f6e07bc793868d0c120804160823d018a072c0c9420183de07741078f27013e0aec2ac8091003e2e0c57d8b4d04020dec12985fe8fcf16442f247d7812200843eb47e384a214aa3dbc0a70f6d1f6621d850b84aa142a3ebca55088e341a3e3c43b0a1516262688e1480a702ac029440380423372092c24f0305014e0298797024a02440108d0480a715741b48052824b15741b4801f0806018c055855d0249041e2aa8001088e05dc0bc8545020d14ae37487071e910246295855f015202443e38d1d0f8e14ac0f780a71e4e027c365868511ae077415d855f0aba02445f48589003e00843e4cb630f2e338a2c4c369086a094c3a48d650962385403c85888f8f14ac0f781dd00021a342af8091088e083c3e2c01f00422cda365c001076e0e9c27780668a570da429586ca8f831b1408c80c28d9702443658369003e100c3cb802119c11c6e510871b19bd1b2e365809f0f770da400f81508f6f007c1b484030e1e0da4201806307ba083c1db8e150e43021428a84d48e1f0f747b0820f1c2a193c2d746cb88220da400f8403024a018a34fc5db07ba1c3a1f8c2cd07e1014e00f80528a570ed400f8062847f00040f7868d015a08fc160805f036e14aa320c4351eb915d6127861288ef1c1c3748f4a888f111c10481a905520692101c2090ae902463dd843304060da437a83c508ee1a7c1bd83530a461c9c397872b003e008439886c70e121d941b6802908ca119c23480a7015219043db872104a6030c0608239046e3a1c14c8105023202443aa86ca8f6f12c42ae8589172d19061ee864104a6030c11c8237023209e458d82d916391a7e23b87bb0dea10cc05982030ab2007c05380a90f6e2e340008db903de0774271869e8f6f15742ac83dd169e094c5c881ef03ba3c9c2d282bb091e12c43a444778f761bd41e28433040615743e0837b06a61c9c00f80210e6200a423b87b714be1c6c687447787ba2d045cc847717351f063dd86f5040615742ac801f171e0f746db47bf813e02a45ef47bb813e1eec00f82030dba15745808c0d0aba00845e881bb12691eee04f83c5003e080c3dd837b0f7e10c401083530e4e1cc401487c107ba1dea3e0caf116060a544d347bf8aba2c041ee8c0c8f77007c101855915fa0f7460447b98396098c0c947b78aba) (ReplayFast.packedGroup 6 0x175c0c38113069a08c40268219077a0fc4059825300ca10f42bd8aa5075a04d442643f1809a0fc43cb8491003e2c9a248c189009a13fc00f8af9014a2dda10cc1890bae061c089804d04320fc4059843b04a615ec00f84910b1a175c1188065069a1584026841108be14ec1a988f10e5615c43b288f50b163a1a29dc34d06d20de404982fb01c614ec03f457b84a61f1a1f8c04d07e215b60108c7e87e3062402684ff0d9e013429142198bae1e5c00f8490831306242ae804d0432008467e42198aba15ea0c4c18702260d34118804d07e20ef40c485630aaa086456f83ad013e01945fe843d026a093c426418987e201342b686410312007c0108b270f2e31fa0c4c37b009a06d40c4869981561a620c4c04d0f2e15d4375801f031229da320c04d0c821b7e04f8bb88d9f029434cc02119ed198e00f8af88c83190404f837b009a2a3c5e483ad03621d3a320c063013e01345fd456d87e2061c026821915b60eb40f3809f17f2013e1278135030a013c35886e887e301341f885550ada16ce0558d908af701343cb801f16f915b602683f10ac608642aa809f17fa10cc0da8477049e0de4362801f018216cc24843f187e215ec320804d0ada16360558cac8adb0dec026824f01361cbc3b8801f0dbe16542c68917030a15b413c86e7035606c40d38dd519f6014c59d4641813e0134301c0ab17ed15ee02680ab1b190fc6026857b0866180c1bd83530e5e1cac00f869b082a1194235809b13ba32dc5938cb1196a3d841a783f08c0710cc0268219049e06d423b83790d8a007c0608b790b67040417d457b813e01344d08bfb088e148e0108bc889b3027c5fc4467804230aa1fcc9491e4d08666598555195d06d6219809b036906ce6c685551b21061e02680a7003e008458887971855014e4a48f60809b02ac02684d9009a014c0c3855f003e0084291418788ce013400f857a80a70fe40d9804d00a60dec010801f013e029c10c843b04a60d4c39786c71bca061a029c3f9036601340298559075a029c635809f180604d421d82531de20d52029c34d046206cc2eb8467009a014c0538c1b013e10f45dd845f00ca04d421d8253109d06ce0268021003e06cc0268467003e15742bdcb290f2e00846404193813e064a270ca5b009d0a7604f829c88cf02ac026846709b3007c01080a9199a1e5c5a6446789c209442eb823108ce05ec02680530fc61ac404f806509b2044c00f843d0042086409a81e7009e20f41d58591074e0d0442944e188ce013427084d9026a007c01081b30ab611dc35881e7009e0eb4291ccdd0f2e2d72270c09f009a007c010821889b3013400f8021014e061a233c0ab07f3014c026801f14f21e5c0108ab4853b301c2aa8c0284332bec3cb8bca83672e1c3cb8d06830f2c4c3cb8c2c82471ab4027404d81520132047c6790cb50136026808f0822048c2af87b50166061c010879718f101362088123009a06ca047c4110246023c04f8522811f014c2088123009a06cc2ad84d9011e095421a82191bca1b140be42198822048c00f80210b65023e00f8021011d06ce00f8021168e1e5c663417d8f021ba4320404d813e1044026413d886610c43df40bf95860f74538404d824601342ac85550a46007c01080a90866023c2858c790f2e2c82047cb530f2e334a026c12309c2148c219813d06f60d4c39387290e5e1cac39887630d5a1b1c34d801f004215ec23385b3026a379405f8ec5053a12c408283a70d9e0eac35286f7009e013410c808f07f215b40be81b28b6702a405385b28af715ec1b645b3984a1e5c585413d803e0084054813d169d148e00f802101522bcc3cb8bc289c3048c02984d9803e00840548aad0f2e29c2134c0a9151107de0f38e4a827b1e5c6674123813e09a409e85550246155c2ac8bb508be014c00f80a7087a008411885550ab2019426c81f70b66094c234c135109d10f60a382eb08070bd40ef4269827a048c2ac8402847f0bf40dd8323040303940d3418f806e1a6401e413d824604f41348201013e157c0c780210abe15742a680a7047e007c3e4843504a610f46f286c50d7e1c1c3c08745046e08e44d785e50bc6105420b82790576197431384650962188432c8d66887b309c3cb8b0c847f007c11f418f80a6063c0108aae8403048c09e8269013e10f4010820087533d8410783dd0751080609182310a9a138403287a308d2148c21a8253003e029c2d982011bca1c1c3c086bf047208dc4d785e50bc61d1415d82790cba189c20a841708ca12c43108659198916ce60a8797160d148e00f81f689c3156c234c01f08d113665d8879715dd11a663d8797164510f6091840380a6007c5368aab0e1e2aa2134c2690abe007c5af80210e3509a613480b30f6509a613487970042320a134c187193104f604f8523069a04f42ae845f04d200841bd855d069a014c1b483ad0dbe1cac34d8403087a105c78c84b1074e3d5c1e1853909ee0e84499858b1261100e2198431003e1c32134c0210a4604f42ae826908d20eb41aa89090e5e11ac36380a7080616cc1298de488d3007c2704269886610c4605413d869a04f42b041f7965e1e5c643413d8246148c301837b00a60eb436f872b0d3604f401087a2827b175c1a6836908662424762846909620e9c7ab81f70786136429c84f709f20e844378933026a)) (q (ReplayFast.packedGroup 6 0x158c2b081130a9a2f3c4d484f91df60bfc1e983cb006a3c2c2c68c108e370b1c3338654806b0a5424380351d590a76055829c8c4b062c02986248ccb15743fa85a68c4b1fec0008625064a261400e89688c4b1fec191c01d0643027c57f40c981920c820c5c053064618941fc86230315190615d823a8c4b014c29d832302f619042188c9d03160f8c00e8447813e2be2191c053069a0c8c1fc806303150fe604f8bc8864700040c5801d130a2be4150c3e3041e0ddc0788084831700044c28bfa80a7014c0c582a10876094c248844701560fe417e8231022602cc3fd85d7069a1fd4190843b04a612440008ae5106a1b1c060810106450c860f78f27064207721fcc0ab069a1fd412985b3106a1c241fc8ab8888f10ec12984910bae0d342b0857b071a18244e98aa10d2e322a150c18b00a60a842ae834d0fea02ac6878daf14be20d438481bb034e09e4143880104750a860c58053088e05a43eb86f507aa0f2c1e981690a9a0d342b1856113ca321417f8625054233042c6c68106ea0e3c13984bf0cc9111e055818b00a61c6c2c68821088e1f842e0471b80a6062c05585b1049e14ac37585630b66207c5288efb05fe36cc340837506f20e3c1a88697075a2b92340c00106de039c23a80390d2e3c52312c2051df60f2c1e9854d052a121c28386810c4916ce4ff83251a0916c64ef83251971163668385551a0513e63fd81731df60bfc1e98e9e89270a542438ead07a63a7c01ac1a7006a03f20c5c05309f210ec1298491092602ac2c688350e12262411c82790576077c793818b034e2aca2c6ccf70c46363a27cc0530926157467e86231b3d124e02980ab0e3620d404d81b38dee31fa029c34d0156014c0d987fb0fea124c21d8253092200745c288350e120fe453e4493869a014c0d987f50ff6157400e8b928367014c2ae817b015602cc089834d036610ec1298491003a124c41a87ef0e121e044c482391d0e067415d81df1e4e16440c58191077a233a249c00115b22ddc0f783ef0126124c27c88d6836716cc2198c9d1b3e0f8c00e8b7c80a702ac00e80530ff606cc2198c9d02d20f5459641b38ff6260c2d84053803a02ac1a680530bae10ec1298561092206cc3f78477164e2a9404989f101ce1da20d9cb7715b227c41c880e705f5014e02987ef08ee20ec59340538b1a06cc5bb824f0362049437380531b1d20ee2d98433193a0f8c658483588661fca419c01d160d20c617382708c13089c2b0414785d6051a190c6090d961a141904633946a1c24319482f88763792416cb530aaa2d3a414cd270aaa348a332c6650ca50bbe17788279e8609b2316c3ab0c5920960268bc7020e2fc21f0c3e107a209ca283c1fb0a9a141c23982c70cce09cc25f8658904735e42aa8d74904336ac2aa8dae903f170438d481d84f2245a40dc4ed09a50486090823a89071fbc2ba43df89060f7c722481989a20e9a40bc1fb0a0d205621887f304a2159a06dc177066605d419c826f01b520360f384e08a0f081428344e1875a04d4270835490170bdc32a480985763c9a354c993174e0c945d546978d2e131c25f86a8844f089c4f84807809a30a43118c5690072fcc2aa8bee8d2f385434b83a688e711cc344480185763c7a064c1ef0c1203240ee47fb87ae1fc477d47f587aa0c941d2853f0a9205d40bc88d707851fce3a6872f0d6d1fbe21986ba8fdb0d3402681071949018e00084471cfe018a3f3c7f112d9170622383d5067a170447347e39ade15546b547d7809a1f243eb855513d20c9465e47d793c20c9465d47c9994615546534107809a111c0318549020e28f23dfc3a31de91eee23983748f6f01345f789a5064a30223d9c4131ed51ebe28784d28f47027c3d74771886a105a3b1c09f17b11d3e0538c3a8e5702a40538c368e4702a468d41938156064a0c3c0a7187901360548187009a007c5a58187009a00843cb8cca8e37363c520844719ed1c3605580a7183515b616681e0829f083c0a742a5814e307a0c3c04d054a061c2af856d009a1bde4ee844719611a660538c18854b0a940bd804d003e1c8c34c46158156027c5e546138156184a152c6f70c2a10d4152825108ee026c2f786c50f06105c06185e50232375c37f8dd90b26392a30ac1870aae007c37b8251009a027c38d8bf915f206c40c186e717f6375430a8f60854b1bdc128870d086a11dc04d85ef082e1054362878305491c360268188847b027c11e41878e1a061c026802119b51c360cd870c8def008437b40539baa014a394c09f17c9053e0f080850576053a393cd8f015e318a391c79712fa111c5bd471b97921e5c57c470d830e013466d8797003e2d6a37bc04d02f61bdc2ad8a4d19fa111c6cf46f782f6061c0268a1d19b6111c6a945bb9da216ea223c44700c51b3e3678d990aae3552367c5550ab63542331cdcf093116ce2c6855d0b6519061f8855d0dbd184e04f8c028c0702ac0538c6a8b1702ac0538c5e82df05b40b780bc8a77027c30145238a4602940508c5e8a472fdc0578ba687e3027c5fe4189813e062210cc7050c2506260538ba6830f06240c3804d07e210ec12982190922007c53b879700422aca248c3ad0e46379210cc18907e2094c21d82191e4e0aec11c87070dfe1bac3b087e706a90fc602683f1013e148a1f8c04d0f2e027c33142198312) (ReplayFast.packedGroup 6 0x10cc64e83d714551a160e08433193a32c41f1862d803a2c9a207c391038e06942c1803b081e3a82311c01d16ed17e60028dc08a133b844a081bb1322069c0cb8221062a1422211c4230aa517de1f18a088be739c40de8f2a8b633d0c01241c1869a07042f985f70b621fd429545f7838214ea2f9c1c100a6001405285f3121626d41928c108be7242c60045e7932a2ee41928bbe8a57027c602431386261a0a0e0c34d0156070429585b10fea124a2e0c4f7078515ee53189de8ae300744c1452b838202ac6ca872718be3ac41508209087f2ddc00e8cf68763244c0f7868c853b00745c241c1876202ac0e0418b853a062a0e0c34d03820c943fa89de8383014c00285531b6632e452885d30ea2244c69c8daf03822b920c5c18b1d5d0ec61d880ab00a600142a98d950ba634b21d8c0ab00a600146ca8cad14821d444898d9115b2070621d80f384a6124201ac03502a60a74757851f1d3d01e60798a0280a7013402980790382027c0548bd707622edc5f5843f100612be21885f8887f0d341d885630ac2175c0268079013e014c5f5843f104a007457b869f091f0f74107883f010110fe0268079013e014c5f843b1809a01e404f8053038215745f98beb0dba2fc431183dd178e0c6600e8af68383027c0558bec80f302a4026805300f207040538c39009a014c03c80c902d231420e0c04d00a601e40538c1700a6013403c8c570aba3164064880718a21b741ee8151803a2c3a064c0a70156314a03cc0a90166014c026834d019228340558d21086601e44148d230bae156422f8065191a09542f98d1f09221d1436e862f157e3b1420a8d2b0dd21e0437c85f70962119472585e50bc60ec41db8741091e078c31381011c92041e3498571095d01e602680c900a602ac6908d1f069a158c03c85610bae1bd4692810707ba05420dac01d169101e62b1804d0192014c0558d210aba347c37a8f1901660d3422f8433022601e455f843d026a0eb4270887b10e616641fe83c309ee21f203cc04d00a602ac69086f501663c9c0f781dd0d961a1446b8d2500f2188c0a8cb49003a3322064c1b5015603240a88433049e014c026852b02d217bc3628ec5018604643f18dd70be61bfa0a8c053009a15ec41140c9809a014c2e08253015610fc21984910192156418c8ace819302ac21f8433009a014c2e08253092203244ed8ca3154632ac0e0843304a6013402984911546175c0598c7d003a05422e0c7c90aba15646c0450784a6329a0dac0ab036a141c1a6856302f615842eb8053009a05a46bb810719d600745b5870f1af9141e05585068b1b1bfc3b089ae8a0f01340298563069a10fc21986f50a0e15842c6825309220c6456b8ad10e1e188c53a801d15611636029804d1b06188c1ee8cf10a1700745b8450780a601342eb855d0fda329463e83dd13f110fe0268053194215746bc843b04a6124418c8acc836b02ac21f834d0ac605ec2b085d7049e014c0268d69086611dc0da84910d8a0de46b68acb0182041c0808ce905f613e600e8b68887f02ac064c04d00a6327c2ae8053009a35a46b7843304a6124418c8aca80c702a43d140538152014c0318001130a141a031c0a9019205ec029834d09f210cc031843f193a142c1ea8d3b0aaa179a285c58d1a5d10fe03184f9086602a40648053087e1fec285882d003a333c2aa8cd2887f10cc06480531a5e15542858d32853b3abc01a807b02a5018e316834d0ac603240bd80a900c617042b0805314260bfc14e8d3e80c703240bd8053069a018c69843ef87de078c21f4665803a332a316c62d0152014c00e8ccb13e60c94668462d8152014c31687fb12e20c945a8462d8152014c5a582a11a6118960548d2c8c1728d441a40c980a6032400089850152141e4cd8bd9064a2f72072c0a90f690326054805309f210cc0648c9d01ca156469783d51a75039602980a913ae323c1928c90819313e421980a9014e014c000834d0ac6327428385d70ac2182c3fd83d516a2007466889410376069c072803701923c52305c0a9086632740298d3107c62d2c00e86231995141e27c8433193a02a4029850707aa34f42ae8c908a0f34cc2ae8c8e89f302a405580531a5a014c50883251a71014e02984f90002261405386a889f313e4283858b813620d2283c0530b16014c05380ab13820c9424944f98c1613e43f787810866141c12985e30c4e20d4384898904f2327402980a70c4a18b4332460b89f21fbc3c084330a0e094c2f18e87106a1c244c4860b0b222422332cc210ab231c2316c2531e9e319c1ea8c748c4b153424386208c273aac388450780a6029c283855d139631cc1928c648a0f26dc60c8325183913e6029870d00a6124c1a687f50b15124e05380ab18d90c6600081ef1e4e0aec11c87070d8a1bac061862d06a90a760fd820509f2031411fc2870631062e249815280a718940c58053069a08fc14e85070ab21fd42f6450780020d344c285070bae1b7440a856107aa179c5d84507800226141a685070f6e16362aa86088a0f2f442aa8bcc89f33bec1e583d30a9a141c16386671e16195214ec34d053a184c30a85d70ab2182211fc62503161fec0298113046200041a6856309f2175c2b087f50192261411f8bce89f318940c58053069a19942b18001130a13e42e08997064913e60008985069a))))) (q (q (q (ReplayFast.packedGroup 6 0x388a1b5c81500a60dac342886110be1c3400085088e1b029c4e8436b902a1c343a0807910ba10cc420824f06d60d4c2b3872e908320543a0870d086610543a286bf1bb22102430c81500f2008442e485f814e30d242ec0a718b92166317857490af029c61c4853814e305a428c01f161121066e7835306f22102426c0a718a1212e0538b0e9093029c6144843814e315a420c001049e049406081ab020200f22dec301018908be2c2822f0b7920ee0108d00904b007c5a24823803a2dd240ac8151076044c0548823003e2e5c08980a91049205642180531082322c503881508661c444898abc908720ec054884300422054219824f0ace3404397874d0705210e0108cd69083008441d483d813e304a41dc07900a620ec6558a3f013e2fd4219871112262b5a41dc0791076027c5fa483b815201e4695824f0ace1d34397823d1ae520b61078f6107ba3b4c74d82d690532afc4898c8c9047280c30c8209104607820c0c1b1030120961038ed3091a2334411c30d05ad208604f8bd6903f027c5f94803813e2fba3d0c0210f411f1e00e8b2087032d4c590838114e11df621d84688ec710ec4d747278b1a2622392c0a718cd03be059823108660d342eb82531312117c032870711d61b1438280ef01863b1408b889a83031c946f082bb03be07840f181f50302380474447258e021bfc3778dd903163a2218fc31f0d051be604f8c0e8d97027c578468988ea1a2235bc0051c7d1aa60538c148a5310c429446938e4a2622312c43307ae285470a83ab096237c47624615814e30aa302c0a7186516ce4f881cf01ce1a522bcc24f046e1c2441a40db8a8a14fc22c80da8a0b10c435b44db8ace1d3221fc32d0a7e0ccc16b84da8367029c01a41938a0a060a0c5c579030101e605580a9032610fc03c818b199a00743fd8b4c8317062c0c9843f03660c941ea80a90e4e284203cc0a9087e01e40c98d39036710fc0c9818b0366014c00284331a7e154c31785c502fa34f221fc0ab015210fc0c9818b1a5a332c39387a907c615c600e8b4a887f064c0298005087e154c6d185d31a6114ae0558624887f064c33880a9141d064e0558192847b10cc1c14193831606cc1278193047a1fec2b38835087e0a74682443f864a15c42d9423d847a363c0c9823d054210fa0c9c18b0366093c02981930a56085c03c8db30b8a1f1c6d7452b8326363c5208670867f0cfc092423d831620d40d9809b0315064e0d984830317062c11e8411032508f60c5819303161b440c5852b0f421aa402980050df238fc11e452b83161aa403c86d084af0f5c722418b831614ec3fd82570c2a0074055809f15f5095e0c5853b015614ac03cc3d500f239120c5c18b022610440d98053000a095c27f85530b4e207c2e2869307ae007404f8b048b4f0fc42e286ca84af062c02980050aa6095c30285c50df2169c40187d68df30c941ea8c9d013e222a302c11308221a4c1ea809f1821095e3b183f88317062c0c487fb0df108f63fd800500020c941ea8537003a38541d2825712d1062e0c5823d10061df20c5c053000a154c2e2818b0c0a08f40c48311064a0f5419685370cfe0a8a3a0c0a7013e2eba0c5c18b081e062c04f8740831706cc02980050aa6170c0c584ff07e2207e3fd801d1003027c580418b80a600142a985cb031610c44008815813e2f520c5c053000a154c2e183f10b86062c403c09f17a1200e2188801836614a612881390b3e1194294418b814e062a3fac0a9013e2f823d5c0a919951ea60548d308f4302a43d546d181521ea2340c09f1605103e04f8bfe8647027c5e941c1814e02a461f41b3864607043d081b313a60c9464242ef813e2ec20e0c1b30382014c10b87f50e4e0f5421980b30da2044c3d0841100020d344f282ff0152062c64882ef197e103c65d8cc10b8a1a0465e845f06ea094c314838f0c7a23da3fac7a10bcd1eb60538c208da306cc0e087ad0e4e0f543d086d08fdb385c7118c928f5b1eb43d0c1b3064607041a687a10e9e1fb421987110fea014c3f7ca0112262ae23f6c1b306460d343fa874f0fad1f8604f8bcc8faf027c5e747c983da25ba3d0c7a10e4e0f543a780a718611e863a7823c8367070419181b30e9e1e823dbc0a718c51ed60538c608f4717cc04f89a08ec7027c3b147a180a60fe421980a718561c443b4cab313f6244a388c05300021c42320c2790c811d8e4d0867117f51d3e00080530d3f298c28441b3864606ca342c0a718450c8e0e0868506461a7a3a0cc0f13620c92393c43319391c3605380a918810c8e1a687f50ff60c8c00e80a7162d0c8e3fd834d0fea0c8c029800108660074386871189221e84270470d930e244c53e46f9813e00740538aec8d3f070434f8189086632740538c6307c6007458846dd81521d3a34fc6850d3e0702365c09f18011a7e34f809f17f60a8400e8af88d5302a43b1469f8d521a7c35484330166044c2088053000a0d342a987510ba6117c5078913077a2b0421e83ad026a21ca354c433193a00743548da307c62e02354c835003a1c242198c9d00a600143a88e230d520a046f089890576367c7b08b7c8d5336841f18b7e8d3f02a469b469d8aa6388c2e28d408d0b1a142f3c09f0bcd1a4e34e8e448d1b388c2a985c51985187631a861c8d0b0704342868d064a1fc400e896a8d1b) (q (ReplayFast.packedGroup 6 0x3d7213fc17702ea03644cb427b9e3216a2134c1ff018908f640d8654845b07d40f04219841e0f740ee85ab074a08b474042038866093c0fcc46d1bc907061c88584837b102c73b41898ab217ca0c3c3471ca105f600e8b80817f0d240034063817e05f403186dc82fb061c21981890e1a05f403180bf0f6a17b43924189830e10cc386817d00c602fc1b58053016608c400280010e4a11ac20a87450e9a376438480211e9618540de8698830f018c05f818882fb01e405f8063109903be054817c80c701e405f80ef03f2018c219836b00021a140e0846b1ce60de41bd81870042080c100c5df038e0802101c0a91df9061e054818683f302a442b417d800a00040de413d814e3152077c1f906d6014c05f80ef027a080c0028433016608c4000834d02fa11ac2f689090756007c40c81bd18de0bbc58a417d800a388c432817c840704f407781f906d602fc029800104060ec4284860508d624241d58819075a2a5a101c021027905f60538c74827b03bc05f807900a6000409e869f109104f603c80bf01de0dac1a6884305de007442540ef800a014c1b5813d1c4607e421980bf01de05f43d6846b082a1d143a686bf0ec21c2471f82a504a624342f180c3018208e413d827f0c560b7430982be82fb07e42198858827b04f40fc80bf02d21aa209ec02101df07e405f807902d2214a072c0a9191d02fe05f821901de0dac03c8053064600143d4801f1c2e2d2c50782e2817f0dac02980051c2e04f437a843301ca1c44134805301de000400f83b1017d04f60728269000a014c1b58e2301de00043fa846b0762080c1d6813d0ee50396002805306d6385c0728269003e014c1b580ef04d208f436384330c5e1ba410c80050aa638fc0be846b12120eac1d683a707021944246417d8fda05f434e40e581de0014029836b01ca0a6409ece3f02790a66134800500a60dac10c8e2301de1fd4235862f0ee61ba42ca85ff0da109a610c874f06d6014c0028e1700f203bc0db836b086618bc0028053191a05f471f8d26843303bc14c8269000a014c1b582990042385c10c86f5053203bc00f8f028433086414cc0ef00f20a64191c0a91a3d0a6603c80ef036e10cc029829902f61c44054874085330014029836b1c2e01e40778cc91a4a007441f8b4884d300843d5423d8e9a1cbc11e421981de1e82101c09f04d106de054882081df000402980ef0d3e06dc07783230866080c388805300421da2101c1b701de0c8c219807900a6000438883b1159506de000800500a60dac1188323016603bc10c81bd1c461bd42198711036e0ec414c85ed04050a664b3801f15020b8c575421986460dac02981b7086603bc3888001069a0ec4010801f0fde0bbc53741bd8be606f46f18333032e1d4413841b7864603bc10c84330e220dac37a805300f200041d882fd12b217cc78c8ad10c32386471781b684330c8c219836b01de05ec03c805300020d341d88711102a2b4400e82ef14e9060610c8ec481df0a64191843306fe12cc07785ed003e060465787a5164d060614c84b306fe060463f44b385320dfc0c0836b02260c8c0598053000a1bd4077846b003e24241d583a709660eb425a82090aa619440f044b5965a1c7c55444b3963e0f7464240ef86460dac14c837f0302014c00284110966388c65f80ef0d1912ce1b58053000a388c644437f864610cc127846d0ace030c060874d0e5e1fe47a2429980f20dfc64f8323086601e412785670e9a1cbc762841506aa0d4c25a84b307e6122c5198a2f0a5a1b4c23680c10b2a041414c891688db1b0c36286e70e0e3d2a1bfc181064601e40b489db18fa19c465240ef940609e4077418180421904191843300f228cc5178c9f049e159c3a6872f1d8a10541aa8353096a12cc1f9848b0e261d0c3a583f508da06041bf4641864601e437a8169003a2c942d3c3dd19490c8e420881f064607e42d3836b00a600141fc866309b217b421886408cc700043d1463394c20b8a2d3c81f064607e4420846b07f21b7c02980050aa6169c218863314a5190671f83f08bdb0dec2f5c46b1ce507e61b58053000a38fc0fc42ef87ba083c1d28e150102077425f8409117107e640f8323004211ac43382ef03f217ac2f68431082a198c3a245ed80a6201c000801f1002081c0dd85bd03460a9c0cb45eb8fc21dec2f641f990ce207c191846b00420bbc2f5829b103e0c8c235843100421f5c00f877303f21b2a2f5c81f0042217440342ef8f3a0bbc21884150e9a17ac3848209140619040f04323903e21043868323003e1a0453082e30df104e6235813890cf0dac02980051c7e219a41fc20f07ba07741d2808100aa20fa433c81f004212bc1b58807003e20045308207091a3d9c0ee82cd0386380a0e2ca61040e12347b381dd059a0714701485d803e1e9440048418042207a1c1c74d0e5e10c41c1481f80f221840298079103e218c1b58005105221744208865841239c449f81e10c9a154a42ec079103e20a4029885d00820d3400e809f15ee083c1ee8081074a385404b8ee490c7027c5db481f80f2207c430c09f17d5207e1b5807900a600142578e3f103d217e15d81e090bb027c5db899f12262a32420c09f178d20a604f8bf08b7b3b8453181bb132207a42de481598fa27dc4898ab08e832834414470d86d61a160298509800a) (ReplayFast.packedGroup 6 0xce4199833d065a08ec38386d90e0a02244e0895d1bda268a044c419082e11ac53484351361012602283690092029c38c8049108a01143a1817302ee029c07b80f908ca09e41a8404980920d141188276809308c421f804506d2012438c85490a8a01141b480ed074208c421f8049067205e40b9833d02ee03dc14a80890aba075401f4089846210fc16e817302ee08c421f804901ee0a5404440ed846210fc024817302ee03dc14a8231087e15542e282170113011401089fa8093011402686b6808f151429b833902e60cb40bb8489052e03f2022c089008e012405380450462001413b806301da27d450e801d0fe225ca076c231087e00142a4833d01da09b42aa8e3b144a28741ea88e684db38fc21f408984620124053804700c600140228277143501260b9817701ee15ec1a48089092a267c022804704620ce40b9833302ee09e438c85c301f2119430b8351087e1d4413689db049e012421784330c02156c50d47198a8a14dc0b981771cf915ee518849581120114023817302ee03dc07c827908ca125413c834704620ccc19e800706a210fc2bd875108af115c0ef4675933a093c4ec457b84f20aec11d8de70e0e1c1420a80090962152429f83c3074e287421989a086a305cc0ba8350892b0d1c118817302ea09dc1a8c1290e3204aa13bc0ed087d022604f817502ee022400580d88113027c0238089001619d2044c42f013e0222022c047046205d40bb8045013e036c00c80d9022b19d42178089849a01260b9817701ee03e413c846510b5011602382310a8a14fc22e8045133e02244c98049022a05e40bb806304ed01264d6823106660ce4138817902ee26541288049086209de017899c811326b4118817302ee029c36a80f701f21d3c13c846504ee26c4044899504a214a411b899d0e021f7c30789a50cc20e1c2ab883881130d1c0448415086212544ce408982e605d43a6870904760aec0944045846201140538089049e094c4f48a3d022b298c36a4089814e011c0bc817302ee022451e80f701f209e423282370e0e1c1420a8433005e28a2044c0a700df05cc0bb80f7106e03e2022c23106660ce4138853f0a8a1174023853702f205dc03789bd1396094c21a8045136e02242698033057608e438386ff0e0a376420a818308ca06ac09b8036811305e40bb84af005e26ea022c1790fee05d442785490a7e05dc46b894d0086011446c88f3005e22e2037c04702f205d408a824f04a627a451e806f026a235c4b1406f84a6093c4f4853f0a8a11740bc817302ea0cf419680890fd620ac1a884b1149a1fc470a898b07aa01bc4238a6304290d460ba8173105605e43f585370a7e21e426987f100d6262a044c53f0a8a11742198a290712022208ac23106660ce4138853f0a8a11740bc8177009210cc21a8a29005e28f2024c17302ea213c44d8117022a1d22023c17902e605dc51b804704f21d8407b4047868e1dec50f8079008e39444d140478ef6287c03c879d0ee60d1c2bd87a10e0e1bfc6ec86eb016608c419c8333001a277c136824f122e04940d5833902f205d4199833d065a05dc01f800906f225741a8804700921f923d0c23102e605d411b823b049e0aec4ef81290ea210fa2bdc7a1046e093c2bd47a182f205dc37f8dd9006e298c0d5812513bd1e7650f82310a8a0ce40bc8175066614fc0bb8a5508b2036c4d182711312094c21d8707109e1fdc375835506a601141bc889512b5036e2a2853f08b205d40bb80d9002e036a3bdc17702f200ba21fc537087d1dce0bb817904621b543b0c079005e287a3aac0010a6e05cc0ba853f006604a4269474182e605dc3a0474f82e605dc7ba474b804228323a1c02113fd1d0614880f68e3f05e40ba800900c11c762a2853702e605dc1a38005069603dc07c829509110ee6199833d0ffd0a0e0f183ab0a9214fc1a688b90772018c00082830156277a1dcc3b90692001c1a685490a7e22e40048333067a07ca388c24d0dd90ee61a685490a7e0ee2386c281120d166e2e5859a8df305e40bb80388dbf014c00342138a6e05e40b9854900fa01fc10983e488ab12c415d8032850705e40bb828288a3114422a82728da7173c12346cb8b9239b2361c4f108b91afe0dc81a68d5b069c11181a88c9312842538428862f0c5c07d429f8c920a7a354c45b1c0e1172161c2c3124512e638e875509711a76055842680a3014435c4225844a077234cce3d034907260f481c903291a3635686c0860b172412f83048d0b0bd40628229045600da340c4351bd2379233bc2a70e8e19dc708421184223cc20a5c0d701ba13d40a546638542001a320c5c9049109a67a98416841b0834134462f9ed60fb2315c2c9040a078230cccdb075a2aca30ac5d5016210aa236c41308d9168e20085a31d41184e0588481052203fa201c403025118163028cdd19c610d45e246058c0a39ec5e54605887610cc68345ff845601440f945f383da077a2b2c5d50ac9177e2e7824a8a5b13d40a444b585920b4433f4305860a0922259c2bd1c460b6415685570c8511b624d817086ff0dfc718440b821a03ea1c0cf571c9238521bfc3671d9a10aa1b5c51501f10c1e288827285df06ac33042e39c620d8c24d8ee281a70ed41b1405980b2034c77942dd8692388a15fc337060d0a9600b87c8805f003c01742998f02))) (q (q (ReplayFast.packedGroup 6 0x18842b982b70be21294321406b8522177a030c02d09d2116c23e8f5f060e3912024c09d0d720892023c3150105011600780be80870aec116403384a21982017c5d305a2092a016c043008a1fa429b853f005e13540168032805f00bc0108143147d00b60b98177008a02a407b8241005a0de437c800905c203bc5278811074d010e022802d06f20b840778f7b0e8d00be02282e1005e27dc00f8046805f0114170802d06f21be400789f50fd2002c00489531b7e265c0b9854502f205d429f814313fe116c21987eb105627ec03587e6805b00b40048060805b00b4024802f009201141688a3e805f011429b80a90fd20ccc29f833d006600bc26b80bf10aa077a017c0450a8a14dc054874102ee05cc07c8115091100b602280a902f205cc199833d02ee050c07c846500de00b403f8187005e003402181f303bd010e02282e105a2010c00e89fe808726d451684331ce500b60b98177008a02a407b80f902860d1c0bc85490a7e203c03e836f005a1fc43aa824103ae010c2a9835f077501fe0bb8173008a02a407c8465028605e44c18187005e25a44b9818d1ce501be02280a91c59018602280a902f205d403080b9000d012600f8369008a0b84010804792da203c07683dd1401011607e8349008a05e40b981771026266c0238a0b042603e403f803f0092050c1b786f51421012607e8045008e282c0bc817300de296409b81dd041214dc2a483ed00923852037c045008e282c109806e80ff05dc0b98045008e282c10980f7026e07740d0806e808f03f409b81dd008a151429b817902e605dc017800f141a02fc01b80a7015610fc01089f300fe06840234137808a03f40bc8177026e275c0068a63017e27cc1098a0b005e1d2a09bc0fd008a0ccc19e817b02fe1c7c0f9404984260114506804902ee05cc07c80f701fa0ce4199832d099a132c24082d7026e0a5a109c0450156018c508417f85060ee450540fd808a283a076c53702f205cc2a4880f00fa083c1f240db88662032037c9f30daa1d2a024c71900de00844f94047891203f2022c049008e01140bb8173015603e424081430a6e05d429f80db006603b437e813794c60ccc19e8457017d03b6196830b1461036e0238045028605dc0b980ab01ee09e41188333065a0aec06d811305ae08ec2e887070d8a03b408ac4cb146103b60898047008a050c0248a6313b602ac215842f01da002c004899f12b2093c6f240ed808a02ac0a182310a8a152407686f9067e0e8206dc9bd082209fc3798a30809301140558231067205cc1968177022a03e2023c045008e15242a280db028601241d086f8808f01140a18049015605e40b9817702fe03dc023826d00f9011e0b98177008a02ac07b82790092050c402800d001606ac023404382f205d438a886d0ffa010c470404984ee01140a180ab02e605dc076813702fe03dc23280490426007c4be4049899609e40bc8177001a002c0e38049007e1c041bc8731003e263c40783c506d903b602280ab04620ce40bc8173065a05dc07b803701f2071c076427781b60114055823106660cb4019827705ae17446f5842b09020d4402280ab069608c42a2833902f205cc29f832d02ee03dc14b81c71b821e4c01b4351808a02ac19980db028615140bc81730a920cf40bb83a101ee03bc01f8a63114206840f981dc84ef05cc02280ab04ed0cfe019834b06660cb416b85d10aa60d6c2154047803e011a151c24f067d011e4b4896b008e0cfa13fc17304ef05d4095417f808a02ac118833902e60cb40bb8137022b03dc076c481052d036e022808981560d2c6ff4049846e08ec15d80330996012412789b480930ce4199833d065a27ba023c969049e25aa022c045009208c4023874300df211403f843e8093011c022823100920014053804d1c4610fa024c089008e0124022823102e605dc03780f7052a03b408a801901b5045619c8333067a0cb44f140ed808a0224037804702e605dc07b8295004209fc08a899681130114024804701da211404440ef867205e419e8177129503b60228049008e08c421f807f01130084502407f82e605dc38e829501ee01347114047809201141b482310a8a14dc0b9853f02ee1224023813701fa1c7413c8719014e027c026845d00fe0f14076806301de29a4514846b1c620de41b687331baa1a6c11d8455011103be076853f0a8a1174118843f0a6e03bc11d8989057626740198e2506cd03be1b4853702f205cc2a487070dfe1c146ec8089096200cc52c83ed0412154c0d281dd0c9a06ac0f185a902fe39c478c40ed82f205cc52c827680ff01140b9817900fe09dc118804506d2011c076817702e6151429b848901fa1c64053843f009a027c13c871d0092018c15180ef074a38542a984b10ca202243a68709046e19d41dc81de854708c402283690a6e1c64023853f014e10fc026871d09a6154c019864d05462922076c231008a0da4023817902ee05cc2a28537091203f438c8049013e09e409b80ed00660aec11d8e150e0e1bfc3828dd914c600dc0d581a103ba078c5208a4d02ff05fc4ca8f6d13d909de00f898281db08c4022836902ee05cc2a28537091203f438c80a7013e09e40238137009214fc25884d3074a03b415d81e104db068440240ed82f205d4199823b01da1c1c1b2805f0e0a0a0c0448a1e81db) (ReplayFast.packedGroup 6 0x8f62a6823c8b33014c0268be317d2001400083030cc62f1400e8af481e30f7c083855500a603c4367826d1ac103c607880e713e10fde21a851d0bca23d42cc818481e3159c3a68231071a15542ac806500a60fdc3738dd504720aec28e8d5d01e209dc6a740f183c2077c11081e30ab207cc21e82f7072203c228ec6e71baa1ba4362843504d309a406140f180a615341ba83731d5a03c4785811b0caa12c42f88d5c87ef060c0d58694820f08c42aa855900a601342a68d4b0156027c1288d4500ca117c5f184351a9a159c3a687830ee210542f185e509621194313865d1a86194c32c8e15074e147415d86211bae2b1438386ff04e61b146ec83f7030a04040f181068d37326c1368c9687bf014c0268d47000a00046af83030cc6337c00e8b5e847b0f7c33c823d011d1a660298e6e845f08bc2bf44bb8976027234bc54f1ca113961de83bf1c7613c458c416d82da1394389469183c2138c1164495801e27141c485430929099e13386a088af0d2422b432581560c92259c3450965151e0f685468763004c1d8453d886a14f218dc389063517c621a85f086df06cc1b74351898e0d4209fc349027d15ee2a7857a8c3b170c30e42eb814a0baa1c9c0a707250e06002838081a700540694687801a07222f9c2c10be51486006869e827702ac09d425d81460972182c0ab060901ae054806a863f148418f42998dd20a62342c54f10d60dd233bc00d017d19d600082e28ce30c0c66d45198a2e14642d74401880216ba328c02117e101c603887168a0f141c127825117e5141e2838bb68c87132404e43138a320c4a317c6590a261952288c02118a50f2e28884bf0796027230dc61b0471188612881e71bb9185e0048e2c8a0b1bac38285048c2b235476183ff067917c64488e4a8a6714cc2f84613868e01e4003438783be195c27b892c85c70e1c17140578696015c00345f187b23c02178c6871c4d092e051824a80b30bc402c45df81561754146821e8bb309544d781b10eba1e0a2dacde50bca0b0e3638782822b02742988533022a17441614537875e027223dc37b1bf50b9e29a80d31bf20ffc29b42c388f602ac2164247879628ea10fc247043e0b9c2da86ad0bb1097612e82c282ef0ecc1d783d302ee1eec04e45d99e86020a1a1c0ab068516c605582748267030c0998949025d0da61e783a485c7155c1ba837306d2155c171440b815611c4205458d9c6215343ca457b809a001a2b9c3b5074d0c6e4e2831b06e513d627a845880db0984036433f8a9a069c0cb81a5067e0652144c1b90512068a1d8c3b10a9e1b7a142c2850d7d10ae2e9842a8ad711f42b4c42d0a9310a47228f5f0a2213a479b809c8a8f07a47888082895312a431f449b84460cdc195821285c7145c17140eb8aae003c4f88a1901d6282424d84f10a2e0da404e4545876a03aa2a1c157147514fe24283d306e114f6129858d1d09040e08081ab020514de1208357098e0e9a100c3450736003c100800689df10d420b84cf8e8a1c146ec829888570b44206c249081a092a18dc51706350bae22285d8825704c409582eb1de5103615381e103be3c34012433b92ea114218dc01906c638c41fe833c85273cc4149831b01ed09be0058109007a00dc20683a081bb0424005842b0852037406c847b05e213bc13782af04750b2e34880dc80af3a7426786e305aa015c09742c583be077416582c50675149e1d681e71445135e2688ef880df1534240806f10e90cee0fd808285f3120423f8d7080ff153403f842c824f0be419d861481eb02a409380f50c25090e12180b903bd13562e98e4f0666149a269c2a9010512b633c85a8893f14441f54497863a19fa24ac48505c5037e1a58005068a000c24b80de805b00b4365447985d211b6166808288d7171c226879488b70e5c4654457827e19fa22ac6ab0dfd0ae625682b90c7d0dae23c80ab06d6032a187c2e7061e020a19fc315067d11462c48eb109a20b5406a43d7876a050a192cf5708fe09b41eb83d3084e104c192443f89520ffc04e441b893e03ea201c01d16e50c5e19e8e3082cf0c5c0b343e5803a2d1a1f0c4bf074d0eee5fe824f1a650ee6052801908960d0a1c9c15d01f1049e309848100d6049c17c4381809a154a1b7c295090e0dba1bfc2c508050dbe1a383751caa069a1b6c09f021203e20e1c1bf0386020a047c5cb011d0da61fe839306c50d9628b836307fa0b8a1afc4290d9a10b2198c331055e052a1a1c34308510d462ed84bf01390c162a682e508fe01fa016c02d06090d0e016837e867f00b42d8420d805a0832171c02d05c50cf60168450867700b42364339805a0e020b8c02d02e10cd60168f1e866700b433b432d805a1a62192c02d0c5d0c1e0168684831300b40c44303805a19c217fc02d12250b8601687be856f00b440b4283805a0f8213fc02d0f6509de016869684eb00b42b54273805a106a136c02d064909060168f62847700b479f422d805a3d32112c02d13f9084e0168e3c831b00b477b417f805a380a0bcc02d1e0905de016830282eb00b477d4173805a0bfa0a1c02d0f1100960168024827700b42a34137805a150a08ac02d0a7903f6016834281df00b419d40ed805a0cd2062c02d1c9102e60168274813b00b41394083805a031203fc02d1c8a14447af8429027615a2037c295034e)) (q (ReplayFast.packedGroup 6 0x34a438286e71a561d940838d248237022c02980f10ab601340548d26822f022c02980f10aae01340548d22820b0074585408b80a6022c1818001000a198c13680a90ae2332a081c0f100020e244e283730a2e0fac13f8361076a0124342408b8152022a05bcebd126e3722045c103011606c405b80f1020a045c75e86e90e0a0c4208bc0530da10416078855b00a634f2045c08b00a602a4668410380a603c42ab80a91a7502de05480b6817b0e143dd40b780a619f2045c09f0115024615a8f20811703c405580010a861e5c0788389138a0dcc28b81770351014e0d9808b00a6046c0d8818b04a2013400e81830ace1b9c3a68dd51bae0aec04880b71ec2212c055851d16d502de42180ab0a3a35da048c32f1ec220a2045c11b0316014c12881b10cc20a0400e81830dce37546eb82bb011603c413687fb06de2e52045c0f101160dbc6d0408b800a00043318b8116fe02ac053823c80a7014c0788557020602cc3f0405381e2155c029808b06b60e241b9851709b2091c13f8e0f08ea0ecc1d18170811703c42ab804d1005014e07881f7012227140fb809101e2155c243808b05020a8c0c580f10aae07dc09e8091090e022c140891703ce079423282510ace1e3c3c181ad035e014a045c0ab1b59014e0f181dd03ea077c15d8053009a0a04045409181e2155c02680ab1ae9022e11c8f5b087210dc38386c502de1b64381801d0b1e164c2ca85e10d16024405e80b70242041408b86110c621e443cc879b0e7a1a941fa808b0d4d045e18482f0820b1a2c28681550c22391a05bc68b022e02dc280861102d6391a05bc4b70eb61d5c3ac87530d461cdc39f816d0117022c1be83c907f5024605b8105023a047c3648503012107de0c582d91b9211940fb42d9886a133a0fbc13d031609440788557009a14743b881f709620d6c6b58573159d04f60c580f10aae013409e86470c060b64188c9c91b910b660c5825109b5062e078855b0aae062c686804d01e2156c2ab8d811b321fec00e8b8e8317046c16c831101e206c41c4818a862303c42ad804d015635e20c5c0f10ab60dd42328ead06820a040c582a306221b9a1a0c0ab1b69062e09283110de2062c0cf431181e2156c2a68dd50f16378430882bb0cde077c41e865b0682195216cc1b101e2156c026831106b209e4140835d1b12360c16c8d8a86bb06c4188835b938a03c21acc311013e03c42ad804d054627145f94311813e0c4414082a301e2156c0268bf3181a09b41f8431188ca027c078855b0abe01342a683110a0e2fcc6c481250dd21b9c6c18d8b0e0a375433c84190ed608e2188c0f10ab6121c6de826d1b490b8614082a28367066c08dc09f0207046c08141a981e20e244e281b30a2e0f020bbc0f1071227140bb81b282370c0c078855b0352046c1288c0c8237046c0d4830302260c4208dc1a9060601345f880f10606046c3cb8389036703c4000836106e60dd479b841d0d52104c79a411b83520c0c078855f0462156c032804d06b230345f88bab0f2e05cc1b9837507fa145c28d83eb076a0b8421e8a9302360aec31041a9860603c42ad81b31b3e03c42af82310ab60194127859f0e9a1e0c18181b306ba155c0d485bf06b602ac6c7435b886a37242f2846506ea0d641ad86da86bb01346b641b386060f7c127859f0f060c0c0788557009a029c1ae8c5718de124c0d98435135e31d21aec0ab06061e5c078855f0462156c032835d0a4a06a612781a9034a0bbe13c82ee86bb093c2cf87830e9a03c42ab804d02ea0e946bb835d0b760fda292c0ab049e167c3c1874d060603c42af82310ab601942ab804d000216e40ab85250a5e14c41e9845d07ee35da292c0f10aae16e4055824f0b3e1e0c3a6854d07da09fc0d983f71b623c2c6d58e830712383c32e82e10ca636ca1efc0f10ab601346c183d5848e05d41e9827f07122714707817788ea0ecc04e4107886a37242f184650a49040e0818107009a2f1c1368bc8820f2f3c081c10701e2156c68780f10aae342c1ea810302ea33ea081c3d519f6093c07880ab1a0a10d4081874d0f061dc44d784b11a2205dc1d343d5809a33ba083c24f01e2156c2ab804d020e33c467685ef01361e0c1ea80ab19d50f5621a8771096226bc2f28cf30cba166c67a436f890e2712081c24f01e21b1c51a80c102060492083c26d049e03c42ad855719f233f404d8783015633dc21a8107135e33fa083c4350e9a1e0c3b885e5096219742cd8d0081e302ac08383df0ab20dbc0548699020e0f5404f8599022603c21eac0a700a61aac624826d18890dbe029804d0d363252019c2810065041e08386a1003a014c1b7804d19b233841368cda86df1ab436686cf0ac6014c2a680a7013e0dbc34f85990d960f546b1817303f608147858d650ce205ec2b0823f0e36020a338c0530d361afc21a8253135e1e043c186c50e12379411c880915910f560cd83d50ce11b3e0cd86cd02ea19c602986711aa51b36029804d06063522365c3031ab51afe64d855d1ac11ae63b387708d57014c02686b8820f041c3fd80531aa60a84083c053009a350c0838c950ab21aaa35cc0a71885041e08386ad81521a62083c053009a350c0838053009a1aae10c8d488d43014c5ad8053009a2d641368b608d33014c0268d190e4609b434c469f86063122078c24f01e1) (ReplayFast.packedGroup 6 0x74588892f18c502961a2881280db0d146e3402d9856311401680ff183201b420f406f83a205ba036cc4500de018c0b88c6500da30ec0528ba7049e10cc2bc883504f21b1c3bc8ede82e301bc0528ba70a0a1ba43c08e4b04aa372c7438c6113e211942ce8908814b0294037406d988a0a442e7806f00c61b4c036824d174e10cc20c8c6103623adc35e402d9856311401680ff81fe107a016c457188a30646338c2b005a30ec1a3828100de018c2bc8e51174d00b6615802d083e311407fc06f00c603061a380cc805b00b460c40a580c6061a016c02d1856107c6228c6500de018c3ec8187174d00b60378c4500c6029460c800d0059029607f8c45185602940608c6081ff01bc6228063085e10cc0c58ba6818306c403780630042314430b8a9d0d761ba44ab40a5985615542e480e9083d01be0378c5f01130d2c1fd406f98be02242e6834b088230ac03785528113306463381b7018231141a18c6508c60804630862904a208c421b8c510112317c052806501fe198400f81ab162224d463140ff815609e420580ff0c7a23ec3068903063e3b9c79240a5801e112c05283c906da1534472851506b9030663381b70462118c60c843718a2317c1a6817118c20dec0608c6504a212540d581a704f20a1c0bf8ba70d2611ea0bfc0ab001609bc0848445059503060448c5f0b8e11ac5d3824f015610a421783530e5e1b1c38480c1130208da0b8cc1902e231943ec8523183205c463287d9174e317c1a58e5082e3056462f408998be12040bf808908c6119462f8c67085a31940b88c450abe006c0c48c610376087c19f8c3b07720c445d3418982fe05c4622801b0312118a0b8c42d18ca319c0bf808908c6119421b8c5118be0d3400681bb05360cfc630860f0f1a1bac23d8170885b05fc2ae852108c505fe62f8481183205fc630808908ca319c2168c650c1e1e3c384821f139e30ea216c44918ce05fc630808908ca10dc6288c5f069a0dec2168c650c1e1e343c286eb0ebe11ec2b78ba7035611c4137417182e22e9a216c21f187630640bf8c5f085a093c0558438885b30640bf8c5f174e148c226800b0872093473a421f88c60a3410f417f9832118c62f834b02b231940bf8467085a154a233c201188a1f6434b8ba682b30d2c2e38158836f118c62f85df187502262318279134e06dc622808918bd112e055844b01b91126622834398be171c2ad8449001e0d0a0dbcc1904f2087c61d843718a2317c1a6846718c20dec2498c6708de31941288471092a06ac1378ba7036e37ea24ac56f1eaa060a249c48118bd11be62f8279043e30ec0558439049a093c5d3844d02ed10e621b8c5118c2317c1bd834b0a4e10e2233c2790e76118a10fcc5f0162087c231c43708af119c628417f869605fa220c437083d10e66e18a9c886f317c23f80ab0ad210b62e88c6880ff01fc2e380e887fb0ff41b944278162175423f8568843f175410f442380360b8a20fc02118a1107615c8584883717342b544198aaa03a2209c2631dd510360078345098e12fc1ae835b000d0d761cc835c87870b440354339874e3d5c2e04193849e064a176c4a7094600e20dfc5d107860efc224844106720bb204cc099037e00da202c47f0d390ffe3dc85a887fb11bc141416782ce03e21e7c0211a55045e1e68116818b0ffc06240bd879e02f2072c0e502b50fee05580cc87ef02ac4bc42458946127412243f5874a03b41d343df874a0e9c1e682f087930064225858c85e71754058840c846708cc33582f30eed0f067888456814b112c0528426874710b421385c708c50e8600787b0872b1ddc776883086fb10141d040f181e20dbe00a80be823f175408f418d802602fa08fc11f081905fe0268422823f047c16082c902fe063204bc00f072a025c01c43138cb20c4c329435d872a02721adc001009a38c21accf6903c10b9e2ad801505cd0d063588dc4865f0ecc29b432b83620b8218dc3a507960e9a188c4df13110c26289853285e3130c25d42eb9e02125c33f85ab06563a0216cc6b30e990b4e31f82b908350aa62e286670bf90a6671886c306c509fe164808284c33ccc06383dd09d61c2c390423d815210aa0fec30508fe3934487821706bd07de0fe820b004a0c3c0ef41f583f60b0404141f1809a061a0f2c43b0bb101fe026807e836f23f43b141b380422b4a0d4c04d0a9e03320c5c00b04c239d20bbc00b1ce904be00e802114e9016600082d30efe20642688059025d05c6175826e82df0de44ea416d8c1604920b5c009017d05560f881de827b0154734412185ee3da208fc2a9055e159208dc535079e0392083c1c30349040e18d849481e301342a240e5809a37e406985350826128c05ec3db0139022e0268df9076a107c1d340538042305a026c04d017a014c078855f015632e2026c04d017a022c059805301e2157c00084110a8632c43fd8102809b02f402980f10abe013465240bd80a603c42af804d017a32ac64f83030e1e27e463e40bd80a603c42ab855f04da32bc136805301e2157c072830304da022c02980f10ab6157c6598c7f015632b429e8cb7196a02f424384b28117014c078855f009a179c43140538116014c0268107036d045e1ec809c820f022c029804d022e046c05480ab1a42041c664811d86063492083c43504aa06c42ec82991d7a)))) (q (q (ReplayFast.packedGroup 6 0x4b61a5881282570074017803916d2390400e8039005e17440308b7f15f22d6c0958b4b049e0a0433081b116f210643ec8b7c8257109c01740d18cf2100425640619c82034423e847300c210a2086c20d0ada020a082c6790b96023c05bc65509da19b202ccd430c2e2b1a017c021003a00bc01c861716d100be01c862300b200e400e8b6901d600bc5bc8b4b03620e240c38ead15f20b845bf402f807229dc07585d3007202dc37286e907121f7c3828ead05a200bc5bf827913921db205bc0b716f1016601c8059003a2d6a076c20d03b50166076805901df0d1c40940ed807200745bb801d007229dc01c80db15f10396219843117f90326127826880bb2ff41dd8de480b300e427c4053868e2b6c6e08ade807316c401c403b8ba2132c01d40398072014c00e8b290ff6390a01cc03900ba134440c858900b2057a01cc5b10072014c02e87fb0a2101762d8805d0072014c00e8b1310320ed45ae854b00f205aa02ec05306920174072858910321344064801d04022d72072c05d0072014c14384cb0ba200745868275007738541d3803b07660d6c0778424819302bc112405d8042057c01c805301920074589805d161d032603c80c880bb132c72e405985aa3ac4371807b00ba04b2029c05900a60d24135405b9032135c02e86e280a7066c02d80530ff6041402dc0590336016c0108411069203b43ba80e481db0ed41d384c7002a1e9c258853507c203b40788c5518b206c435c8ba518ae18542ed8351009a0cf41b0849d087e0af462d803303a9016e0108059025604340cd814100b6310a0a0c059025601040cd834900c61fec10f412b8336016400e8375161901660108058820b066c419405980b2066c08287fb02be305a082c15f033620cc02cc0210336016408287fb008a123c4214105820a0d240a08059020a134440c80a702ba04aa082c0210336041405981930ff601620c9c3490325041602c819b0ff6310c0da8c4300c6075202cc02103360164082822f02a200740ab80a5071a0e145768b151d5a06c41708b1a820b0164082822f869208060538dfe820b066c08240a18142061a0eac42b187101660cd80590402057e053815e837f10cc1278e1c80b301640df806302bd06fe0cd8349102600740b48aec836b05a45d2415f89a20b5475886e3026204840af845080b3066c1a48813036a0d243958007040201641f241b580c6066c082881909a204ac0af8eb10dc604842284105847a04120cdc021082206fc01c81b50ff6066c1a480451026013443181d505ba328c654853d0f4e329a0eac045009a038450c839b0e1e0ebc1d9822f0f4e129422e41bf836a00e41a488130ff632545db85a70de906d601081b482af0dcc0ab41b5807200742f48b24833700840cd8039036a1fec64641b583361fec01c81b5192a02a402241b5807206d43fd8ca0836b018c215419b807208f43e34157865e0c6a088c09305d9043608683a51c2a131c139410d87b602f413983e081cb005429a815701c902de0d8895680770ebc27884cb037d00e601081b50ff600e40da826d053a05ac0788063007500e60da87fb036a0dcc136829d03360c9c19f803906360cbc01dc01d16c100e614e81b5033609b4193833f06e6044c2a0838f009202dc01c8001021900e601c803b0222126c0ea40b7871e0d246e089f101d611942508039007e002c0d5801d15ea02dc5b1433f86e609b40318187067e0c6c1d5801d15fe10cc1aa872f146a1c247a5880d14e10cfe0318113021b11d4086816680b70e3c02d41b5853a06d41dc81b50e1e0a7419f804d072d0cfe1b481b50e1e08f41a482dd1c7e0ff41a483c91afe06c40198d84836b0a740da822706ea0d0c069c015076a0fd406941b586d208f414e81b5009a0cfc022840a867f08f43d38343009a0cfc0d8801d025e2d2405f83ad00161bec57b41b5847a0d2416e8e3f03690f266c08d271b1206c4170881317e50e5e1cb8ad086d30a74201823d07921c3c216841f002a0ed42ab8368885b0f2438783491b82360a1e4c3c901db00541da8535074e155c076836288070d246e0829d047a100c2e589eb08161c3c6c1841f9a4a12bc6a44403847a0d246e081b50e1e2b446c18d85083e34920dac50b036a04bc0f389070502100a20fc1e70e190fee72883fa88170d0c0da84af0a150ff611e8d24872f0d240228e511a92036c5f8436986d20e9c1f08363098e0e5c04e43fb957e036c5eb432785a21d1c7088221042a0c9c1ac43c986ea0d0a1dcc3491b86018c08d8d4907ba1b821bac06302d50dce1e98365898e38521a6c01d16d50d0e00e8b58853b0d0c13687fb02fe0a721a1c5b11aee00743878b6a867f00745b642db841e0772038c2db00e1064e0108813174904060808192844f01342be4107858e041a0e3c1c70f0e089c1c88a090aaa168c2c142ef811a0bbc5014333848217ea188c1ab060b0e6c07f429b83a600da0e8c1d1005d062e0c585848533003c4e2838906ca0dca03fc47f00fd0a464288c28850f007458941d183a2001470b421f9b862a6a100c01d161907462e982d1066609220dbc3fd06e9062e15c803c831311fc17280ab0a9105fe182890e82e310d41298726805b00b41818c6281ef03dc28d80fa82df10c412886bb0aed03fe00789d5007a043414c402d805a30ac0108c510712) (q (ReplayFast.packedGroup 6 0x3261928e4c817708140fa409989ee08ca04bc1a90b790206004809880f702c408f4061813e285a02bc2f50bfd00460bd801080a7027c06e404386da0e8a017c6390c01004604b801100a600e40178d8d0696174402b802d004235ac40980ab17f2018405d80431b35015e057805680870a04072402f804201ec1a580e71ca200bc03d85d10696010c07381b1012e00e45f5805705ca11fc2b584bd098a38cc5ff82810cc209440408bfc80f7004401c80c9002200e40218bf701ce061a021c0e70362025c01c824f024a0cac37286e70dde375403d85d100420be407d8279046a010c0cf40fb885203ec217810080f7025c0d881250dce3754195824f01ce004401780391b2600846b48347000e3abc7568487005603ec07c827900f6217c11a40e7802200e429d8097002200e419580ab0326364a064c0211ad1025e0108096813b01344874027868e009c33140818886020408a4097802200e42958097005a10ac6968e911a3d025e2958113085634b468f85d103f90206141838b06e100ce02686b680230044029802f007202040108063013a06c4019812508ee0b8437386c50e0a375404b8193009a35c43928a570191025e0c98d56806706c403188610326103c01983f10e5201345238389089e114c04b409d9ad60a846cb409785060dc40738485012e0272040c0210072004419180630e4601de026829880230e8401c80110262014c01c801101020d1c0038077030e2f9203bcd5103620b841518d5700e309e40a24011804201c430b8071007200bc0408141036204ac5f5801100a6024c08484ff006e35bc24d81ad036a0444157813a80e30504040803900e22b2c09b8077151d01c604080710b16061c0178039068e001c0138bfa828b3ab40158ede80e302040a081b1005e00e45198a2f00e22fac72883ad03ce0ef46b687cd0f963d8411482e903e5050602980391ad60d1c05d803900a6290c522808100e2061c5fc4071849e10cc0fc80708277042413782fb0bba06ac1bc837d085e0fba09bc1b1049e10cc17086bd1d6e2b82095c24f086604da094c24d02ed02ee6e18ada8103008405d8039005e0d1c0038027085634c2013c20f07c624bc0138080817710ac01c8d1e80ef061c565407397da01e45f3405380a600e40948073025601dc33a8021017501de095802100ed04ae02680051c46018c0958d570cea00840a0412b809a04ac33a8021082235bc18880328257018c6aa8033035604ac098c0211a8504ae02686950722107205cc435019101ce02980730cea00e4010832280e7014c01c8073004202e2094c5f900a502ee0558d6880ef02ac03b40b980ee02c468d80791a3d01de0958d4e80e7018c3914053805e014c05d8eb105aa3d843718e5100ee02e42a8822d00e60dfc17b80df863e195205cc6e31d620b54728855100ee08b40fb82f705ea196426080de80ef002c0e9810f017200dc1cf839d00ee04a409881450c8502e600581d309cd01ce2aa820b0c6a01cc0e980b9055208b205dc14d00a600bc01c82d51d6204ec1d08057022600840b74073817606f4039416f9a8635a45f58a33145e01c20a6c02100a600bc16a8eb109aa00e468f813b9412185c03d837f029904de0c186bd0dd20de4362877905f5014e1d0805281d737943468dc480a70084029405f8b6e07ca029c053005e00e402f8d4f1a8617dc504839113e20f4409b405f805e017c1188053007200b407583470bee28241c889f10c2e37040c383d100ca10f409b8ad91b22117c5fb82510ef904de2e881b708fa04dc25e84f3062503ae6b4834b1b8639445658beb1ad217441a5856301ca0a040a087d90fc503961278917046e078c38381df0d8a1b6415d8de51d2a37b202fc053007210ac696813b1a3d014e1d0802100a5016608481c10295014e0cd8039005a00bc02c85f71a86017c02981eb041e3d84084800b03ba3b4c15d81e30e22052a02cc19b0462104401c802d01ca350c02c83470c2e37040c38d5501d6019422f843d04a210d423440e5805e066c01c805f01ca014e2b18053159610c40c386bb08ee2a3a072c19b007200b41008203030e017611880e50d761fcc38386c700ba05bc0ce89ce840713fc6b7405f8012070402f42018b8a10646b6405380a62b2a0f5c20317d5076e2e28418835f036c5f5419b807206bc0cd41d5802207020d7c42b030e06ba0e0c109012600dc24d81d3036906b600881090126099c01b849b0369066e01c819b035a155c2aa842b1a361f6469941ad8072066c21581ad0742346a0d6c1ad068e06ba02fc4e30126017c0f581b502160a6a0dac4e308da1a420d6c1ad035f008468f41ad88661aec6e086e90f0234cc12a8ebd0bc606ac31381c0833710ac5ec402f807200bc01680a7074200740cd8039005e00b44bd897f16b6015c5bb807115f200840c38b6880e3093c21981b50dd21c1c0928185035e06b403841b58dd61c141aa8353082a06d420b4071846e08e413e8070836b13f426e848b07e612e20a6c14d026104162e58679101604120cdc039005e00b400e84d51695064e0268508805f00e40178193033600745bc81b1088e013400282e11c462dfa0cdc01d01522d2a0c9c02f015600840178039000204ac00e8b5b05c62da20a0ce231ae103ae5f580eb17c904ae03180791ad100be010812b005e) (ReplayFast.packedGroup 6 0x9b46b2402b8056059a012c025023a0104012804f00d101d65a68063168d01a618180791a39013e01180db0083009402083a1009e348413a8d1e809f347c6468d190692016c61c816b07f5010606f8069006900960128041009e0c0c652404f8002184c03b83031935011e02680d280830094023809d060601046a480631aed011e0128041008e0c0c6b6404780820134181800101ce0eac1da815f15a2079c62b80a5009e2fc2020c043060600140268e2302e608141b9868300ee1a2413b8040804b009403a8047194901d60188069008500c61ea8042804b009401883d5004a00c4034c17502e605ac03485cb08e60b7415b83cb0c120b1c333865880d305cc102826d06e61a0c020c17303f608140ba8689047e0f2c0418339058e195a018c043004b0e840128031008209d40b58acd151a05a456240419a8600c40208beb00d200b475886e3040a078c56584e3038620740d34069849e044c565800909c6370c413830307d21f4c6b48b690866026c23b81290faa1cbc362852d06aa030c03a83ab02321f3c03381d70fa101061a58dc3159500c60188041008e35245f881691aed011e104804703c101060188d43008200b475882091ad901060d78d68806309d45f5824f028900960128187001602fc56584e3021208fc0184025830e009400580bf0212053409b80bf1ade1714149823f008201a419681fb01ee06840c7414d84a205161778d6c804b054c14a8109047e081407b82c5004a002c084823f060e38da09bc209034a0b7c2fa82110425014e2178052826302346524129849e060208ac093001200da083c16f0b0503a62e9842b009a03a2056c2cf015a0a3446e81a7040a090a081c2ed06b5037e1ea803481170d2c303403b84ea022c01d408d804232143cb808c819f0e9c70a8f571e260fb2065c3c7070d03262ad85c30c6e0cca02dc05b02bd030622784530482028605e8364811b007c59640718692204a02ec021193d00d601a80710dba03040388c8f01920174038c035005a033c021c08d0196051401a802d019601c402180a101be040c083858b08c22fe2083c58b17fd040e00881b102da300206fc0a100220a0408a40438086032a038c023068e353c65680791b8602840038ad917ee037c6c9807108c23632038c1b100e20a8a06fc24f0502079c47f40cb819600d401680a101be0c0c6a98cb109062fea06fccdb18fe162c5e440cb8046032c67b40db809a040a067c00d0edd020611681e080d30b5475886e31ed20dfc33380de806b023401a8d1b00d202046474069806a01a4064cccb002234da034c03500bb0c0c69840358192033c01a80db00d201741a385530b860204083405d88c20d1c03c8dc30aa6170c077805d15b604dc5474069819200d406d812900f20d1c0a68069019a04c20a6c0350192036c0948079018218b2094c01101de04541408da8822b15e4600410780f2045465940db819e0d1c06d8e231ab1036e01a80c90086325c6ac81111aa2355c14083470f3e35540b88be50e5237f2021c0111ab100d60678035020e010c0408c7e8087033c01a85210ded00d606780350086032468083471c7e13fc67e4043868e033c0218e3f01af0c0c6d14043819214a4011807902f608fc34480d70b3e20d43f98bfd085e010a06bc24d0776002c084812909ea035a01ac11319b600d466d80cf01920d1c6ab81c71aa2356471f8d5504a2036c3948435013619ca06dcd55047e09440bd859f0f06036a09dc9610471041e66d8521192d033e067813b029a041a08ac431068e370c55287f30d8e0454129882e829b02040a2c01d0261041e067813b009a0d1c083413b8022368c013817c826332c40138b26822b39445dc4107819a325a067c04d01920d1c0678107019a31fa083ccdb009a0d1c6e18ab303ce0eb40df81871791033e18180cf035232c2067c303019d036e4d7842f086a010c5f240cf8192354c02683471b8607c456e80db17f503260648023019633dc01180270c45032e18180c98046363a046c00f068e01dc0034081868e01e40664047859a082408340438212002c1654031852602040414023884e02ac1a380cd008602ac20d817f0046023423f837713e2032472080ef008e34040188d35191e34cc69781e517b100c66d08cb718020cac6ce402381920d1c021847f0156106c04680230061032623f82570085011e6ab8cdb1aa2346c64b832b17c900c60bf85c7019610a41af8ea706e2058c1b583f7021600c402382968047057435a83930e5a042c0118297062a01f2046c797008501fe098824f0275010e05580c11c82109c064826d00fe2d2c021866480ff0324136807f008605045c0407f819209b403f817f196d010e064826d008501fe064807f04da05fc0a2407f9406023413c81ab0cc209440bf826d00fe369a064c14d0192000423f8347019d0326000847f1ebe38e472683d30192133408a82f0819f06247af8e4d02ee0fac202851f019e0e8a0bbc4211c8a3d7c24f416f895216020a6c0ab1c59051600e8d0082832cec0088b268277094c6434131976209445e8412b868e089c2a9412585fe0134003411f85fa020c12d82c10435045625581668087393423f8f5f01560c0c1f5849f0a3e390402141118b660302080c55f072903ee20384e481cf0fd41b140e5809a1a5a06ec2b50661))) (q (q (ReplayFast.packedGroup 6 0x184c026826d1abe359429e806c819f094c0f181df0576164c30d4075816e031c00980a7004600040678677003a01d2067c26d0c4a3472063c013014e02dc063807980f219da063c023003a1fec5ae40b7814e0f5400940a78002004c08080a70ab2008405b80cf15a6352c1d684331be600742588d83018e2dc2067c43501ca03ac08e8253019e048c387817c8247054400e849116b1033e09180ce823b346400e81730de903ae21a8d2b04a603ac09940e586922afc562825307062b5c3848e231d0a2b5205bc0a70202104408e40a7814e02dc0808013004203946a586f5003a360c1ee8b7081cb004c0a181790756078c6c180e518b2371400e86af16e21b5c06383dd0962053a072c3a90a15029e08080b7002604bc129802101ca05dc053817d886a315c2488d48814f029c00940cf85aa16242688eb10672033c10580d482ef048c129843502ee1244340801d0962031c5ac4177803a0864587413398ba12446a6412382aa03ae6a683ad0265039612984350026050c0bc83ab03c603ac0728c57002603940bc8143076624b40918d8681cb10d41298143075605e40f180eb0abe0d240bb8c5d18aa14f4072417782aa0ea40cd412f8202004c000812f0dea008400e81739a4a0f745a4412f802600040108d191a56058c69240b78366040400980b70dea05cc1ee812e82e70084568415d8036072c1ae803c816f040400980b71d1e05740108acf0a7a2b520b1c17903d207b408681430766006c2af810b03963d0401e835702c505762af83491c46008456b410182020224745410180260004080843b011200845668d771a42094c2488d7d02aa314a080c0890202387a0aac8190b12134416a8eb10b4a032a080c1011cf1048e268833a8203004c0bc8143076624b40f481ed03c60eac2af8349000200845668d211afa388c0868d7b06520a04228898918a60d04383409189860242009c1230762008409181011a860d1c0094101813e000409181ef0abe1ddc0808ee902aa09c2091c00102ba02240918001004205cc21d809f08be0ef40bb806302fa03341d687da82fb00d456541779ad200746c7802716ed05ce00081728267094c031843b06aa37d439784b10d8e1c240994123824600040aec02102ed048e010815d02fe02240c6843504a6027c000801b068a05d4003817d03c6064409a8de50b6a1b042c881228323213401387b6831b000401a8d6882ff00842af834501122b64565842315c62b6c29e8e2315c10576010800102b905f608081de81bb01340c640b7800205fa036c2dd1ac5000603682d10be602dc2ae825f0c820acc7088001062a0374269894e816f01b42e985f305a202dc0be80ed03221a0c334862e83230f0c03640ed8ba617cc1688195009a092412c819101d906562e98553000a07420bec31d1c2105be0b7808282e300845f5406d835201b40b8819502fa067c2f9820d1b660686031867682fb05f40ca8687034101b6006891100da35620d0c1a10be608b20d0c5f301060b240f0406d801a01b20cfc5f303ba07840f4827e833b008418c419b8042208a0cac2591dd505c6058817080ab015409b4163814203ba08fc53f048103be1b38e3107320cba072ce2318b5029e00680a7017d027e096809f014a03940388d5881cb03940b180ef013e36cc0ca811f1ec1065604f80ef003a2e2a0c3c079030d03be031818701dd03760f481950446076200bc01704c603740cb40ef81de027c0c4c0211ae503be00b80ee823f0c3408f4181803a2e5a0bfc021157d05de01a8d6e82eb007401a8b6882e700d46a14171869603320b7c67b016d03be03180be813f03bc010809e82db089c17f409f813e005c00e80bf16d224946b6854f1ec20b340b1408188f202020b5c1d70209058e15286870826020a08fc2a50d0e104c08f40b7816e196a0aec0351a3d028629880a082a712b406887b8829b08342d7414580420d320a0c20d07fe077209bc585057200fa094c1f703b904960108d86823f020c0b08060823b157c0e78304823708342d6401980320ecc1d7835d062d040600d8100819314c4064401380260492089c285023d011e08d804681cf0afc012403182f600c206fc7970049036e01280db163e037c01c814081bf2ccc06dc025003a007c63e8c8504da31fa05dc3470ee902b6145861e81230f6470a4025804a02a4012828d034e237431580ad048603dc04880ba81a738541d28309075e0baa012c02500620c0c046406986a20e9c70a83d904e500c61818031172e01a4069890f009a04da069c03116f6009403b80698062034c181803116f601a40188b850692018c0b48e5115fd01a6034803106062d82034c03100d2034e1818b50815f02bc05f406980d200c4181822f16f501a601880d301be01a406d40df80d22dea069c30301a5036e177825116fa1e9c5c040d380622dec0128b17001e15ec07383ab017e29f4190857503ce0d02055c15f10320edc2c484d109c63ac416a89750cda035204ec1e305761bb203bc5d1070209d2018c01f004b00c403b8025195501de0188025006a09b466040739afa018c6a6404180e6018c5f14031804a00c40204069808e0dba027c0ab02d5010e3b182c3105d01061818d8680630094018803504da34fa018c04304da00c401180251b6600941368041090601e40c38c108083) (ReplayFast.packedGroup 6 0x1da4665802d179204d411c84550095002e00083a1019a0ef42a7834b002e117c30286190fb500160008cfa8007000c01480050007000c00880db004e0172001c003004a08f401a8ce900a208f40128ccb19f200d4674805318fe0b6c1078eb102a633fc0968cf7041e3b4c00580b307f204240528cdb00ee0dec2f5824d085e17740a54053804a31fc11e803519d2332c5e4824f003e01dc59d40258c660092009c24f00ed000e009800300a50156008801a80a733ec002c011011a35b407480348007000c4f5800f0aae2864070839b0f4e172c27880051ec207840ef81ff027a04dc0e9810d09c60efc07d85410c7e15fa002c00313d6172c3d3839b01c2155c00782c7059a193400285a90b6e03ec04181d300aa0772002c00313d60b1c2e887a70736155c10681d301fd000e009800500a6036c0088b3b00ae000c168803d806a00f2001c6790b96023c32a8059099213b4371816b05ee370431a861d041a000c30f81d3055608ea02cc6790b96023c32a84ed00b204140ef405982b21ebc30e405780a6078425685b70cf216bc06882c7059a0b4404180350c760f9c28c82bc80a719e42e5820f1da612b42db810d0c7602b2002c013000a076c029801100b9014e029820f1d62004c0028dc11da615540ca80030bf231fc6658077049a093c02c8bc880a7004c00280db00222cec00881db007b007c6744013838a0092002c005002631fc67e8ab319b61f645e48057006a332c01e85970ba2014a02bc2d10ba60974051824b12460934153852700de05ba028c01f1675004e00283bd0022036c16d820f1ec2078c7698eb11c22004c16681f3005a0cdc24d80950b6e0a5c083807d0b52153c026829f0c9e204c16981470b0e0e7c06284fb085e2a9464b84e11771001600484e3069e04340e980050aa2174c2e88303006a00f400880db041e024c003811501c601f201ecc7f19fa33a46658cff19b604e467b400580a20b6c37181dd044e138c1a7810d0012154c08581d3007a015c156868f0b42001479d850f0a5e01e2002c00502ce03e4297851500f319b43294057800a03da028c4e3069e04340e9800900a2089c0c54051844e0e7409584e3069e04340e98009121e06542a9800500f2015c085806501be002408a803701b6014400886050faa1ef43e1807f016a2f0a02bc10f01b2015c01b4079800a0e7c22f845903aa043c29784f309d2122432c82d502cd0076013801d04da2e0203bcf61013a0b6a02dcb3d003e33aa021c20f0e1e0982018c0010062010c6638ccd178633546678cd3093237bc7b64043800218140218ce319ca2f1466f862904a604ea021c0010086343468a85ed1a0d010e0008043185e2f340798ab680870dec1a9872f0e1208e41298bcb0bda2f4a018ccc9185233646768cf319e22f1c5588253008500be0f08e150cae3c4406a402b83c2088470a83b5076625d406580d50b4a3c2c4968121005e085200dc01b00561ce4018402b99a201dc01a801b00ee344c0c9837302f6016c3fd84871d5a00ac05f407799f605ec68980770076341403c8bcf049e11dc35886c5010a343c055843509de30c406780c30232377a042c17b0ab60b9c55c815f03ce30c46e28de5075610bc70d407799de33840388bcf00ee05a4682407980e233ea00dc01b02f600a606f8cfa803705ec06f8cd10052006c0bd80df1a2633bc03b8d0480e7007c59e402982f6037c014837519c2011c0ad402980360d240bd80df00e2344c6778ab902be30c45e78477049e05a409a87350d8a007c67080c3085e10d400783a1081a15ec1b3835b1c2a03bc1d983791c7e0f1405080291731017e66c801f166d01064128cf4803705ec06f8cd1004605ec06f8d0502f6037c00d80f1017633840b48bce8037006c02087fb048e055c0248385001e040c1d0404182f6037c670817b01be05a40c38bce803705ec06f8d128027017c2d540018002010403c80130002010400e826d00e6006c03a8b6080e7007400080410026157405e87fb16cd006e1b9855d0036091c060404180820084009855d000201cc48780b70342004c03a814480e70104010800106920034066808b00e501060008013008202640098001010a049204cc3490ea102160bc81ed02860ecc1d7801b010a07342a3809e810b050c04c817903da0ecc1d7855d01a60f6408b824107820a3c10e82650281010600080130aba04fa017c17903da07a40a183b3075e006c0178099008203240418085065d03060ab82411e8d02f61238a470712047a04fc14d07b2045c120845a80eb157404f402f8b86050c1d7801b0aba030403a8265005d021605e8165045a0212000c001006a00840c4800100261574006804100ea05d205bc0130aba00745ac809f801a027a03ac1c900e9027e343804100eb01d4040c1ed010101d609481988083072c7354013816e010403a826d0026027c006861317d102de02083d500eb000401a80418082013433b8074808302dc208809f0026008403a80c7008219da063c075013e004c0108bf500da067205bc09f002600845f6890f17e9029e343800d03ba077c777830f033101b60bc81e903da050c1d980a100da020203ac013013e05c2036c10b02b9004e036801301ba0bfa036c06d0026029c1ea826d001a184c6b0406d814e044403a80b7018e029c009800d0cee)) (q (ReplayFast.packedGroup 5 0x37c3fd80110ca22f3a008c003000a02a41a48dc3091e037c689800501520d246e187fb091e011400a80111c5500563fd8e788023001405483491b86123c312800f80060492002c0df000600140138d010042000c6b940078042344a002cda30007000c06f8003000a06e46e9400585fa005c19a400380060014003800f001a00442d88d05002a157c1eb81790d0e01b400b81cb1dd60ac47a04011800a16c46828011002b06846704011800a3c9c2d88d0500222f3c55c81df03c600342af814300560eac25884c709a203bc618842f1b8a0b6420b4011800a16c468281df034233842af81430056131c00c400f800e000c0088f271ec2077c0f681e1041a07a400681cb001e3bac158818e8023000c0aa800700521c3c15d823d04da0d242d88751001e0bfc16e800d02c6029c3438031002e073c0858f40801f013433b400b84f616ba003c003000e00441a4800b042e0134728400b8006003c70a8007000a002c0f085a51e1601ac004400f800e000c002864f03c200a4007820f047a0022008c64d0c961914017400b800e000c00282d10c9a193c0048e150b4a077410b81e3009a09d4005400f8006001c78881df03c2078c1108215047a19e4185800a800f000c002801f0e8e001c004c01b1909001e00f802900061d1c002826d05b6036c00780070b62002c01680090022079c54340118f8a05a4039400983ce2ac2003c009003e000c002800f05b609b43a38349000e331c02780111b85001e00185b1003e00a40018eb900d214e416d8005001e036c3a383490016005401b8033000d00de6718bd102d2341a00ac5d704a2019422f866d0c0a164c47c400f8052000c75c86e3001e00541da806707c20522007c00300761e9c01487470016001416d80db1d72077410681ff03be0aec0168039001e00da01cc1e7157500de1288dd70dfe37640c181ab0216063a016c1e7155900a60388002803f000c1a48813000616c40f18003005a002c21582d10ba6011c32a82f706b1002e0018005005a002c13680430f4e016c001800502aa09b414880db003e2bc459a865f168211dc6ef84350f8217c200fc037005201fc04d8477030a1d34362801f0dce33c46ea80b8805b001411e800b04da010c06d805b00be00140168af102d22cd2016c26d000a00b401bc01f178d00b60b48029803e3322008c06300b5002e02a8c84800b000401c40038022002c001800500022cec076803c800b000c00280118006002c0084017858e11b2008c1a9012e0bfc073400b8f2e000c00282db041e3d8411e81e303de07a40408eb10576000400680750396002c0268197082609341588037010e) (ReplayFast.packedGroup 4 0xc00080051076000c0008da31ae6001400e8d00800b000c06b8001800a00040b680de800300140008003000e013c684400780060004689826d19ea10440218824800b001c00280010006344c13680430081001e06f81bb0352025c006819701ce0a9c10381a2800b001404880230002000c0048089000e0102004c0251d9e08240f08f1b00163c442a382890cfd001600280010006002468981bb03523b840068097015e039c246830105ad0016000800305e60b2400280090226344a002c00f01120012007c12709860bcc03d800f0a820f341ef80fd0812101c01f82c101ea042c25a811a801f049c02482f10baa01ec05882450c9200fa000c001001209b400380030335002606f80031a26001c0018180800f037c0038003001233ec00280350311002616d820f1da600244cc822b0fb900267b080050006083c76982d702c20c34013800700c20024007801100260172008c0270006003c00480df0026322a007c00501be000c66b800500060f3a004c00701be000c0b88bd4800f00140018007075220b2003c007004604c4002800f0035001e0018cc100e2000c60880df000e0014004801502d2000c6b283d50249001e00280031a7d001600283490152037c0018dc3091e00440118d870006001a008c00501520d246e1848f1ca2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27418 : (runProg 6 (evenMask 217) (s27418,get4 s27418 0) p27418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h54 h57 h68 h69 h75 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u53 Z2681 53)
  have u55 := (R u54 (R u53 (R u49 Z2682 49) 53) 54)
  have u61 := (R u54 (R u53 (R u49 Z2686 49) 53) 54)
  have u37 := (R u54 (R u53 (R u49 Z2687 49) 53) 54)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s27418 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4904,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,(R Z6434 u55 55),Z1181,Z1181⟩,⟨(R u112 Z2064 112),(R (R Z7271 u37 37) u61 61),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2996⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5184,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1375,Z6899,Z1375,Z1375⟩,⟨(R u75 Z2231 75),Z7494,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3261⟩,⟨⟨Z565,Z5650,Z565,Z565⟩,⟨(R u32 Z1578 32),Z7050,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),(R (R Z7611 u37 37) u61 61),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3555⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6140 u37 37),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1844 u4 4),(R (R Z7151 u37 37) u61 61),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R Z2676 u115 115),Z7784,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3848⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5061,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1229 96),Z6546,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2121,Z7409,Z2121,Z2121⟩,(R Z3049 u115 115)⟩,⟨⟨(R u65 Z437 65),Z5248,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1430 32),Z6946,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2275 112),Z7532,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3331⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5733,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),Z7084,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),Z7698,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3619⟩,⟨⟨Z967,(R Z6202 u37 37),Z967,Z967⟩,⟨Z1865,Z7191,Z1865,Z1865⟩,⟨Z2822,(R (R Z7813 u37 37) u55 55),Z2822,Z2822⟩,Z3868⟩⟩,⟨⟨⟨Z247,Z5097,Z247,Z247⟩,⟨Z1293,(R Z6602 u37 37),Z1293,Z1293⟩,⟨Z2164,(R Z7443 u61 61),Z2164,Z2164⟩,Z3103⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5293,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u85 Z1497 85),(R Z6984 u37 37),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2331,(R (R Z7563 u55 55) u61 61),Z2331,Z2331⟩,Z3415⟩,⟨⟨Z695,Z5871,Z695,Z695⟩,⟨(R u96 Z1657 96),Z7104,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),Z7730,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3688⟩,⟨⟨Z1022,Z6322,Z1022,Z1022⟩,⟨(R Z1975 u118 118),Z7212,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R Z2892 u118 118),Z4148⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5142,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1343,(R Z6692 u55 55),Z1343,Z1343⟩,⟨Z2187,(R Z7462 u37 37),Z2187,Z2187⟩,(R u54 Z3176 54)⟩,⟨⟨Z511,Z5464,Z511,Z511⟩,⟨(R u32 Z1531 32),(R Z7014 u37 37),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),(R Z7593 u55 55),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3465⟩,⟨⟨(R u75 Z767 75),(R Z6088 u55 55),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1760,(R Z7133 u55 55),Z1760,Z1760⟩,⟨(R Z2574 u118 118),(R Z7763 u55 55),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3759⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6378,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2021,Z7246,Z2021,Z2021⟩,(R (R Z2968 u50 50) u57 57),Z4741⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4926,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u85 Z1187 85),(R Z6448 u61 61),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2071 112),(R Z7279 u55 55),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3006⟩,⟨⟨Z357,Z5197,Z357,Z357⟩,⟨Z1395,Z6906,Z1395,Z1395⟩,⟨Z2236,Z7499,Z2236,Z2236⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z5679,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u32 Z1582 32),Z7069,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),(R Z7617 u61 61),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3561⟩,⟨⟨Z921,(R Z6156 u55 55),Z921,Z921⟩,⟨(R u68 Z1848 68),Z7156,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,Z7794,Z2680,Z2680⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z181 68),Z5065,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u96 Z1238 96),Z6558,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2133,Z7414,Z2133,Z2133⟩,Z3054⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z5259,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u96 Z1444 96),(R Z6955 u55 55),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),Z7537,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3339⟩,⟨⟨(R Z665 u69 69),Z5744,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1644 96),Z7088,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),Z7703,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3635⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6218 u55 55),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1923 u69 69) u117 117),Z7196,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7817 u37 37) u61 61),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3877⟩⟩,⟨⟨⟨Z267,Z5110,Z267,Z267⟩,⟨(R Z1305 u81 81),(R (R Z6614 u37 37) u55 55),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2170,(R Z7449 u55 55),Z2170,Z2170⟩,Z3135⟩,⟨⟨Z491,Z5305,Z491,Z491⟩,⟨(R u85 Z1503 85),(R Z6997 u55 55),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2337,Z7579,Z2337,Z2337⟩,Z3432⟩,⟨⟨Z720,Z6030,Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7119,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2485 112),(R Z7737 u55 55),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3703⟩,⟨⟨(R u68 Z1027 68),(R Z6336 u55 55),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R Z2003 u37 37) u55 55),(R Z7219 u37 37),(R (R Z2003 u37 37) u55 55),(R (R Z2003 u37 37) u55 55)⟩,(R u113 Z2928 113),Z4236⟩⟩,⟨⟨⟨Z300,Z5146,Z300,Z300⟩,⟨Z1350,Z6702,Z1350,Z1350⟩,⟨Z2200,(R (R Z7467 u37 37) u61 61),Z2200,Z2200⟩,(R Z3206 u118 118)⟩,⟨⟨(R u75 Z544 75),Z5537,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1547 96),Z7024,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),(R Z7597 u37 37),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3495⟩,⟨⟨Z777,Z6102,Z777,Z777⟩,⟨Z1765,(R Z7137 u37 37),Z1765,Z1765⟩,⟨Z2648,(R Z7769 u37 37),Z2648,Z2648⟩,Z3763⟩,⟨⟨(R u85 Z1122 85),Z6390,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2026,(R Z7253 u55 55),Z2026,Z2026⟩,Z2979,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4992,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1192,Z6506,Z1192,Z1192⟩,⟨Z2083,(R (R Z7289 u55 55) u61 61),Z2083,Z2083⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R Z379 u4 4),Z5217,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u75 Z1402 75),Z6911,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u48 Z2254 48),(R Z7518 u55 55),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u68 Z611 68),Z5697,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1601 96),(R Z7074 u37 37),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2429 112),(R Z7628 u55 55),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3595⟩,⟨⟨Z927,(R Z6168 u61 61),Z927,Z927⟩,⟨(R u68 Z1854 68),(R Z7162 u61 61),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u54 (R u53 Z2742 53) 54),(R Z7800 u37 37),(R u54 (R u53 Z2742 53) 54),(R u54 (R u53 Z2742 53) 54)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z185 68),Z5069,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1254,(R Z6570 u37 37),Z1254,Z1254⟩,⟨Z2144,(R Z7419 u55 55),Z2144,Z2144⟩,Z3077⟩,⟨⟨(R u65 Z452 65),Z5263,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1451 96),Z6962,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,(R (R Z7542 u37 37) u55 55),Z2295,Z2295⟩,Z3378⟩,⟨⟨(R Z670 u69 69),Z5770,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1648 96),Z7093,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R (R Z7708 u37 37) u55 55),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3644⟩,⟨⟨Z993,Z6226,Z993,Z993⟩,⟨Z1954,Z7202,Z1954,Z1954⟩,⟨Z2840,(R Z7828 u55 55),Z2840,Z2840⟩,Z3881⟩⟩,⟨⟨⟨Z287,Z5122,Z287,Z287⟩,⟨Z1316,(R Z6638 u55 55),Z1316,Z1316⟩,⟨Z2177,(R Z7453 u37 37),Z2177,Z2177⟩,Z3150⟩,⟨⟨Z501,Z5362,Z501,Z501⟩,⟨(R u85 Z1510 85),(R Z7005 u55 55),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2341,(R Z7584 u55 55),Z2341,Z2341⟩,Z3437⟩,⟨⟨Z738,Z6048,Z738,Z738⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7124 u55 55),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2518 113),(R Z7742 u37 37),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3716⟩,⟨⟨(R u68 Z1034 68),(R Z6346 u61 61),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z2010,Z7224,Z2010,Z2010⟩,(R u113 Z2936 113),Z4428⟩⟩,⟨⟨⟨Z309,Z5152,Z309,Z309⟩,⟨Z1356,Z6890,Z1356,Z1356⟩,⟨(R u75 Z2219 75),Z7477,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R (R Z3233 u55 55) u61 61)⟩,⟨⟨(R u75 Z551 75),Z5610,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1557 96),Z7040,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),Z7602,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3503⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6126,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1812 u115 115),Z7142,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2666,(R Z7774 u37 37),Z2666,Z2666⟩,Z3800⟩,⟨⟨(R u85 Z1129 85),(R Z6400 u61 61),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2039 48),(R Z7261 u55 55),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2986,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5057,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1215 32),Z6528,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7403 u37 37),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3037⟩,⟨⟨(R u68 Z391 68),Z5236,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1419 32),Z6936,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),Z7525,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3320⟩,⟨⟨Z628,Z5707,Z628,Z628⟩,⟨(R u96 Z1605 96),Z7079,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),Z7688,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3615⟩,⟨⟨(R Z934 u81 81),Z6184,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u68 Z1859 68),Z7170,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u54 Z2749 54),(R Z7805 u37 37),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z5078,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6576,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2155,Z7435,Z2155,Z2155⟩,Z3082⟩,⟨⟨Z475,Z5267,Z475,Z475⟩,⟨(R u96 Z1458 96),(R Z6967 u55 55),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z7548 u55 55),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,Z3395⟩,⟨⟨Z678,Z5816,Z678,Z678⟩,⟨(R u96 Z1653 96),Z7098,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),(R Z7714 u55 55),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3656⟩,⟨⟨Z1017,Z6298,Z1017,Z1017⟩,⟨(R Z1971 u118 118),(R Z7207 u37 37),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2887 u118 118),(R (R Z7839 u55 55) u61 61),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3885⟩⟩,⟨⟨⟨Z291,Z5133,Z291,Z291⟩,⟨Z1335,(R Z6660 u55 55),Z1335,Z1335⟩,⟨Z2183,Z7458,Z2183,Z2183⟩,(R Z3156 u117 117)⟩,⟨⟨Z507,Z5436,Z507,Z507⟩,⟨(R u32 Z1520 32),(R Z7009 u37 37),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2348,Z7588,Z2348,Z2348⟩,Z3447⟩,⟨⟨(R Z746 u11 11),Z6066,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1750,Z7128,Z1750,Z1750⟩,⟨(R u113 Z2552 113),(R (R Z7747 u37 37) u61 61),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3738⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6362,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2017,(R Z7240 u37 37),Z2017,Z2017⟩,Z2958,Z4536⟩⟩,⟨⟨⟨Z336,Z5173,Z336,Z336⟩,⟨Z1360,Z6894,Z1360,Z1360⟩,⟨Z2226,Z7490,Z2226,Z2226⟩,Z3248⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5636,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1573 32),(R Z7045 u37 37),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2389 112),(R Z7606 u37 37),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3514⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6136,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,(R Z7146 u37 37),Z1818,Z1818⟩,⟨Z2672,Z7779,Z2672,Z2672⟩,Z3831⟩,⟨⟨(R Z1173 u55 55),Z6416,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2050 48),(R Z7266 u37 37),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2991,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4910,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1184,(R Z6436 u55 55),Z1184,Z1184⟩,⟨(R u112 Z2065 112),Z7272,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2998⟩,⟨⟨(R Z351 u67 67),Z5185,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1385 u11 11),Z6902,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2232,Z7495,Z2232,Z2232⟩,Z3262⟩,⟨⟨(R Z588 u11 11),Z5651,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1579 32),Z7051,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),Z7612,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3557⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6142,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1845,Z7152,Z1845,Z1845⟩,⟨(R Z2677 u115 115),(R Z7791 u55 55),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3849⟩⟩,⟨⟨⟨(R u68 Z178 68),Z5062,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u96 Z1232 96),Z6548,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2125,(R Z7410 u61 61),Z2125,Z2125⟩,(R Z3050 u115 115)⟩,⟨⟨(R u65 Z440 65),Z5253,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1431 32),Z6950,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2279 112),Z7533,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3333⟩,⟨⟨Z651,Z5735,Z651,Z651⟩,⟨(R u32 Z1629 32),Z7085,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),Z7699,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3620⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6206,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1899,Z7192,Z1899,Z1899⟩,⟨Z2823,(R (R (R Z7814 u37 37) u55 55) u61 61),Z2823,Z2823⟩,Z3873⟩⟩,⟨⟨⟨Z261,Z5104,Z261,Z261⟩,⟨(R Z1301 u81 81),(R Z6605 u37 37),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2165,Z7444,Z2165,Z2165⟩,Z3104⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5298,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1499,(R Z6988 u55 55),Z1499,Z1499⟩,⟨Z2332,Z7564,Z2332,Z2332⟩,Z3417⟩,⟨⟨Z697,Z5883,Z697,Z697⟩,⟨(R u96 Z1658 96),Z7105,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R Z7733 u37 37),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3694⟩,⟨⟨(R u68 Z1023 68),Z6326,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1976 u118 118),Z7216,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u113 Z2921 113),Z4164⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5143,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1347,(R Z6696 u55 55),Z1347,Z1347⟩,⟨Z2188,(R (R Z7464 u37 37) u55 55),Z2188,Z2188⟩,(R Z3181 u61 61)⟩,⟨⟨(R u75 Z539 75),Z5466,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u32 Z1532 32),(R (R Z7015 u37 37) u61 61),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),Z7594,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3488⟩,⟨⟨(R u75 Z768 75),Z6090,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1761,Z7134,Z1761,Z1761⟩,⟨Z2628,(R Z7764 u55 55),Z2628,Z2628⟩,Z3760⟩,⟨⟨Z1095,Z6380,Z1095,Z1095⟩,⟨Z2022,Z7248,Z2022,Z2022⟩,(R (R Z2970 u50 50) u57 57),Z4751⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4927,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u85 Z1188 85),Z6494,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2073 112),Z7280,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3009⟩,⟨⟨(R Z374 u4 4),Z5198,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u75 Z1396 75),Z6907,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2247 48),(R Z7500 u61 61),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z5690,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨Z1598,Z7071,Z1598,Z1598⟩,⟨(R u48 Z2410 48),(R Z7619 u55 55),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3564⟩,⟨⟨Z922,Z6158,Z922,Z922⟩,⟨(R u68 Z1851 68),(R Z7157 u61 61),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u54 (R u53 Z2736 53) 54),(R Z7795 u61 61),(R u54 (R u53 Z2736 53) 54),(R u54 (R u53 Z2736 53) 54)⟩,Z3855⟩⟩,⟨⟨⟨(R u68 Z182 68),Z5066,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u96 Z1241 96),Z6560,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2134,(R Z7415 u37 37),Z2134,Z2134⟩,Z3055⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5260,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1445 96),(R Z6958 u61 61),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),(R Z7538 u61 61),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3372⟩,⟨⟨(R Z666 u69 69),Z5745,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1645 96),Z7089,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2467 48),(R Z7704 u61 61),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3637⟩,⟨⟨Z989,(R Z6220 u55 55),Z989,Z989⟩,⟨Z1924,(R Z7198 u55 55),Z1924,Z1924⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7819 u55 55),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5116,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1306 u81 81),(R (R Z6616 u37 37) u55 55),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2171,Z7450,Z2171,Z2171⟩,Z3143⟩,⟨⟨Z495,Z5306,Z495,Z495⟩,⟨(R u85 Z1506 85),(R Z7001 u37 37),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2338,(R Z7580 u37 37),Z2338,Z2338⟩,Z3433⟩,⟨⟨Z721,Z6034,Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7120 u37 37),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2487 112),Z7738,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3704⟩,⟨⟨(R u68 Z1029 68),Z6338,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2004,Z7220,Z2004,Z2004⟩,(R u113 Z2930 113),Z4280⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5147,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1353,Z6884,Z1353,Z1353⟩,⟨Z2203,Z7468,Z2203,Z2203⟩,(R Z3208 u118 118)⟩,⟨⟨(R u75 Z545 75),Z5591,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1548 96),(R Z7032 u55 55),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),Z7598,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3496⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6114,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u3 Z1774 3),Z7138,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7770 u37 37),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3764⟩,⟨⟨(R u85 Z1124 85),Z6392,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2027,(R Z7257 u37 37),Z2027,Z2027⟩,Z2983,Z4761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5001,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R Z6518 u55 55),Z1193,Z1193⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7291 u61 61),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3031⟩,⟨⟨(R u68 Z380 68),Z5224,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u75 Z1403 75),(R Z6913 u55 55),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2255 48),Z7520,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z618,Z5704,Z618,Z618⟩,⟨(R u96 Z1602 96),Z7075,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2430 112),(R (R Z7629 u55 55) u61 61),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3609⟩,⟨⟨(R Z930 u81 81),Z6174,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1856,(R Z7167 u55 55),Z1856,Z1856⟩,⟨(R u54 (R u53 Z2743 53) 54),(R Z7801 u37 37),(R u54 (R u53 Z2743 53) 54),(R u54 (R u53 Z2743 53) 54)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5070,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1255,(R Z6571 u37 37),Z1255,Z1255⟩,⟨Z2145,Z7421,Z2145,Z2145⟩,Z3078⟩,⟨⟨Z459,Z5264,Z459,Z459⟩,⟨(R u96 Z1452 96),(R Z6963 u37 37),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2302,(R Z7543 u37 37),Z2302,Z2302⟩,Z3380⟩,⟨⟨Z671,Z5772,Z671,Z671⟩,⟨(R u96 Z1650 96),(R Z7094 u61 61),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R Z7709 u37 37),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3647⟩,⟨⟨(R Z1010 u4 4),Z6228,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1955,Z7204,Z1955,Z1955⟩,⟨(R Z2865 u55 55),(R (R Z7829 u55 55) u61 61),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3882⟩⟩,⟨⟨⟨Z288,Z5125,Z288,Z288⟩,⟨Z1317,(R Z6640 u55 55),Z1317,Z1317⟩,⟨Z2179,Z7454,Z2179,Z2179⟩,(R Z3152 u117 117)⟩,⟨⟨Z502,Z5368,Z502,Z502⟩,⟨Z1511,Z7006,Z1511,Z1511⟩,⟨Z2343,Z7585,Z2343,Z2343⟩,Z3439⟩,⟨⟨Z739,Z6050,Z739,Z739⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7125,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R Z7744 u37 37) u55 55),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3733⟩,⟨⟨(R u68 Z1035 68),Z6350,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2014,Z7225,Z2014,Z2014⟩,(R u113 Z2937 113),Z4440⟩⟩,⟨⟨⟨Z310,Z5158,Z310,Z310⟩,⟨Z1357,Z6891,Z1357,Z1357⟩,⟨Z2223,(R Z7483 u55 55),Z2223,Z2223⟩,(R Z3234 u61 61)⟩,⟨⟨(R u75 Z554 75),Z5618,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u96 Z1558 96),Z7042,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),Z7603,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3505⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6130,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7143,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2669,(R (R Z7775 u37 37) u61 61),Z2669,Z2669⟩,Z3823⟩,⟨⟨(R Z1147 u118 118),Z6406,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2041 48),Z7262,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2988,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5058,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1218 32),Z6534,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,Z7404,Z2110,Z2110⟩,Z3044⟩,⟨⟨(R u68 Z392 68),Z5240,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1420 32),Z6937,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2269 112),(R Z7527 u55 55),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3324⟩,⟨⟨Z634,Z5712,Z634,Z634⟩,⟨(R u96 Z1606 96),Z7080,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2434 112),(R Z7689 u37 37),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3616⟩,⟨⟨Z936,Z6190,Z936,Z936⟩,⟨(R u68 Z1860 68),(R Z7171 u61 61),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u54 Z2750 54),(R Z7806 u37 37),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z5083,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6588 u55 55),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2156,(R Z7436 u37 37),Z2156,Z2156⟩,Z3087⟩,⟨⟨Z478,Z5272,Z478,Z478⟩,⟨Z1466,Z6968,Z1466,Z1466⟩,⟨Z2326,(R Z7553 u55 55),Z2326,Z2326⟩,Z3397⟩,⟨⟨Z679,Z5849,Z679,Z679⟩,⟨(R u96 Z1654 96),(R Z7099 u37 37),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),(R Z7719 u55 55),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3660⟩,⟨⟨(R u68 Z1018 68),Z6310,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1972,Z7208,Z1972,Z1972⟩,⟨(R Z2888 u118 118),Z7840,(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z3886⟩⟩,⟨⟨⟨Z292,Z5137,Z292,Z292⟩,⟨Z1338,Z6664,Z1338,Z1338⟩,⟨Z2184,Z7459,Z2184,Z2184⟩,(R Z3157 u117 117)⟩,⟨⟨Z508,Z5440,Z508,Z508⟩,⟨(R u32 Z1521 32),(R Z7010 u37 37),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2349 48),(R Z7589 u37 37),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3452⟩,⟨⟨(R Z749 u11 11),Z6074,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1752,(R Z7129 u37 37),Z1752,Z1752⟩,⟨(R u113 Z2556 113),(R Z7750 u55 55),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3741⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z6366,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z2018,Z7241,Z2018,Z2018⟩,Z2959,Z4596⟩⟩,⟨⟨⟨Z346,Z5174,Z346,Z346⟩,⟨Z1364,Z6895,Z1364,Z1364⟩,⟨(R u75 Z2228 75),Z7491,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3252⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5640,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1574 32),Z7046,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2399,(R (R Z7608 u37 37) u55 55),Z2399,Z2399⟩,Z3515⟩,⟨⟨Z883,(R Z6137 u37 37),Z883,Z883⟩,⟨Z1821,(R (R Z7148 u37 37) u55 55),Z1821,Z1821⟩,⟨Z2673,Z7780,Z2673,Z2673⟩,Z3832⟩,⟨⟨(R u85 Z1175 85),(R Z6418 u37 37),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2053,(R (R Z7268 u37 37) u55 55),Z2053,Z2053⟩,Z2993,Z4854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4911,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1185 85),Z6438,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2067 112),(R Z7274 u55 55),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2999⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5186,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1388,Z6903,Z1388,Z1388⟩,⟨(R u75 Z2233 75),(R Z7497 u55 55),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3264⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5658,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1580 32),(R Z7052 u61 61),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2407 48),(R Z7614 u55 55),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3559⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6144,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1846,(R Z7154 u55 55),Z1846,Z1846⟩,⟨(R Z2678 u115 115),(R Z7792 u55 55),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3850⟩⟩,⟨⟨⟨(R u68 Z179 68),Z5063,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u96 Z1235 96),(R Z6554 u55 55),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2130,Z7412,Z2130,Z2130⟩,(R Z3051 u115 115)⟩,⟨⟨(R u65 Z441 65),Z5257,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1432 32),(R Z6951 u37 37),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),(R Z7535 u55 55),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3335⟩,⟨⟨Z657,Z5736,Z657,Z657⟩,⟨(R u32 Z1642 32),Z7086,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),(R Z7701 u55 55),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3632⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6210,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1920 u69 69) u117 117),Z7193,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2833,(R Z7815 u37 37),Z2833,Z2833⟩,Z3874⟩⟩,⟨⟨⟨Z262,Z5105,Z262,Z262⟩,⟨(R Z1302 u81 81),(R Z6607 u37 37),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2166,(R Z7445 u37 37),Z2166,Z2166⟩,Z3132⟩,⟨⟨Z486,Z5303,Z486,Z486⟩,⟨(R u85 Z1500 85),Z6992,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2333,(R Z7566 u61 61),Z2333,Z2333⟩,Z3418⟩,⟨⟨Z704,Z5887,Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7106 u61 61),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2483 112),Z7734,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3697⟩,⟨⟨Z1024,Z6328,Z1024,Z1024⟩,⟨Z1977,Z7217,Z1977,Z1977⟩,(R u113 Z2924 113),Z4172⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5144,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1348,(R (R Z6698 u55 55) u61 61),Z1348,Z1348⟩,⟨Z2189,(R Z7465 u37 37),Z2189,Z2189⟩,Z3190⟩,⟨⟨(R u75 Z541 75),Z5505,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u32 Z1535 32),(R Z7018 u55 55),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2361 48),Z7595,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3489⟩,⟨⟨Z770,Z6092,Z770,Z770⟩,⟨Z1762,Z7135,Z1762,Z1762⟩,⟨Z2645,(R (R Z7765 u55 55) u61 61),Z2645,Z2645⟩,Z3761⟩,⟨⟨(R u54 Z1113 54),(R Z6386 u55 55),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2024,(R Z7249 u37 37),Z2024,Z2024⟩,(R (R Z2971 u50 50) u57 57),Z4755⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4932,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u85 Z1189 85),Z6498,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2074 112),(R Z7287 u55 55),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3018⟩,⟨⟨Z377,Z5203,Z377,Z377⟩,⟨(R u75 Z1400 75),Z6908,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u48 Z2248 48),Z7513,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5692,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1599 96),Z7072,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2411 48),Z7620,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3579⟩,⟨⟨Z923,Z6162,Z923,Z923⟩,⟨Z1852,(R Z7159 u55 55),Z1852,Z1852⟩,⟨(R u54 (R u53 Z2737 53) 54),(R Z7797 u37 37),(R u54 (R u53 Z2737 53) 54),(R u54 (R u53 Z2737 53) 54)⟩,Z3856⟩⟩,⟨⟨⟨(R u68 Z183 68),Z5067,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u96 Z1242 96),(R Z6566 u61 61),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2135,Z7416,Z2135,Z2135⟩,Z3056⟩,⟨⟨(R u65 Z449 65),Z5261,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1446 96),Z6960,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),(R Z7539 u37 37),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3375⟩,⟨⟨(R Z668 u69 69),Z5746,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1646 96),(R Z7091 u55 55),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R Z7705 u37 37),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3639⟩,⟨⟨Z990,Z6222,Z990,Z990⟩,⟨(R u54 Z1943 54),Z7199,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2838 u115 115),Z7821,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5118,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1307,(R Z6618 u37 37),Z1307,Z1307⟩,⟨Z2172,Z7451,Z2172,Z2172⟩,Z3144⟩,⟨⟨Z498,Z5309,Z498,Z498⟩,⟨(R u85 Z1507 85),Z7002,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2339,Z7581,Z2339,Z2339⟩,Z3434⟩,⟨⟨Z723,Z6042,Z723,Z723⟩,⟨Z1712,Z7121,Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R Z7740 u61 61),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3706⟩,⟨⟨Z1030,Z6340,Z1030,Z1030⟩,⟨Z2006,Z7221,Z2006,Z2006⟩,(R u113 Z2933 113),Z4336⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5148,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1354,Z6887,Z1354,Z1354⟩,⟨(R Z2214 u11 11),(R Z7470 u55 55),(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u75 Z548 75),Z5597,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1549 96),Z7038,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2377 112),Z7599,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3498⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6118,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z7139,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7772 u37 37) u55 55),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3793⟩,⟨⟨(R u85 Z1126 85),Z6394,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2028,Z7258,Z2028,Z2028⟩,Z2984,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5007,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1199,(R Z6520 u55 55),Z1199,Z1199⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7398,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3032⟩,⟨⟨(R u68 Z385 68),Z5225,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u75 Z1406 75),Z6914,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2259 48),Z7522,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z621,Z5705,Z621,Z621⟩,⟨(R u96 Z1603 96),Z7076,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2431 112),Z7630,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3613⟩,⟨⟨(R Z932 u81 81),Z6178,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u68 Z1857 68),(R Z7168 u55 55),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u54 (R u53 Z2744 53) 54),(R (R Z7802 u37 37) u61 61),(R u54 (R u53 Z2744 53) 54),(R u54 (R u53 Z2744 53) 54)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5071,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6572 u37 37),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2146,(R Z7422 u61 61),Z2146,Z2146⟩,Z3080⟩,⟨⟨Z471,Z5265,Z471,Z471⟩,⟨(R u96 Z1456 96),Z6964,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2308,(R Z7544 u37 37),Z2308,Z2308⟩,Z3393⟩,⟨⟨Z676,Z5785,Z676,Z676⟩,⟨(R u96 Z1651 96),Z7096,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R Z7710 u37 37),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3649⟩,⟨⟨(R Z1015 u4 4),(R Z6230 u61 61),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1957,Z7205,Z1957,Z1957⟩,⟨Z2872,Z7830,Z2872,Z2872⟩,Z3883⟩⟩,⟨⟨⟨Z289,Z5126,Z289,Z289⟩,⟨Z1327,Z6642,Z1327,Z1327⟩,⟨Z2180,Z7455,Z2180,Z2180⟩,(R Z3153 u117 117)⟩,⟨⟨Z503,Z5381,Z503,Z503⟩,⟨(R u85 Z1512 85),Z7007,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2344,Z7586,Z2344,Z2344⟩,Z3445⟩,⟨⟨Z740,Z6058,Z740,Z740⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7126,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2550 113),(R Z7745 u37 37),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3735⟩,⟨⟨Z1037,Z6352,Z1037,Z1037⟩,⟨Z2015,(R Z7226 u61 61),Z2015,Z2015⟩,(R u113 Z2939 113),Z4444⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5160,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1358,Z6892,Z1358,Z1358⟩,⟨(R u75 Z2224 75),(R Z7484 u55 55),(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R u75 Z557 75),Z5634,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1559 96),Z7043,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),(R Z7604 u61 61),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3510⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6132,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7144 u61 61),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2670,Z7776,Z2670,Z2670⟩,Z3829⟩,⟨⟨Z1148,Z6410,Z1148,Z1148⟩,⟨(R u48 Z2047 48),(R Z7264 u61 61),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2989,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5059,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1219 32),(R Z6538 u37 37),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2113,(R Z7407 u55 55),Z2113,Z2113⟩,(R Z3046 u115 115)⟩,⟨⟨Z403,Z5242,Z403,Z403⟩,⟨(R u32 Z1425 32),(R Z6938 u37 37),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2273 112),Z7528,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3326⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5720,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),(R Z7081 u61 61),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),(R Z7693 u55 55),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3617⟩,⟨⟨(R u3 Z944 3),Z6194,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u68 Z1863 68),Z7188,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u54 Z2754 54),(R (R Z7807 u37 37) u61 61),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z5089,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨Z1286,Z6590,Z1286,Z1286⟩,⟨Z2159,Z7438,Z2159,Z2159⟩,Z3099⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5280,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R (R Z1488 u21 21) u61 61),(R Z6970 u61 61),(R (R Z1488 u21 21) u61 61),(R (R Z1488 u21 21) u61 61)⟩,⟨Z2327,(R Z7561 u55 55),Z2327,Z2327⟩,Z3399⟩,⟨⟨Z688,Z5859,Z688,Z688⟩,⟨(R u96 Z1655 96),Z7100,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),(R Z7727 u55 55),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3680⟩,⟨⟨Z1019,Z6314,Z1019,Z1019⟩,⟨(R Z1973 u118 118),Z7209,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2890 u118 118),(R Z7849 u55 55),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z4096⟩⟩,⟨⟨⟨Z293,Z5140,Z293,Z293⟩,⟨Z1339,(R Z6670 u61 61),Z1339,Z1339⟩,⟨Z2185,(R Z7460 u61 61),Z2185,Z2185⟩,Z3158⟩,⟨⟨Z509,Z5453,Z509,Z509⟩,⟨(R u32 Z1522 32),(R (R Z7012 u37 37) u55 55),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2350 48),Z7590,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3460⟩,⟨⟨(R u75 Z761 75),Z6076,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1755,Z7130,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z7753 u61 61),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3756⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z6370 u37 37),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2019,(R Z7244 u55 55),Z2019,Z2019⟩,Z2962,Z4720⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5176,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1371,(R Z6897 u55 55),Z1371,Z1371⟩,⟨Z2229,Z7492,Z2229,Z2229⟩,Z3255⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5647,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1575 32),Z7047,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),(R Z7609 u37 37),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3536⟩,⟨⟨Z894,(R Z6138 u37 37),Z894,Z894⟩,⟨(R Z1842 u4 4),(R Z7149 u37 37),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2674,(R Z7781 u61 61),Z2674,Z2674⟩,Z3842⟩,⟨⟨(R u85 Z1177 85),(R Z6420 u37 37),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2058 112),(R Z7269 u37 37),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2994,Z4859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z4916,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R u85 Z1186 85),(R Z6446 u61 61),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2070 112),Z7275,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3005⟩,⟨⟨Z353,Z5189,Z353,Z353⟩,⟨(R u75 Z1394 75),Z6904,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2235 75),Z7498,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z591 u4 4),Z5671,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1581 32),Z7068,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),Z7615,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3560⟩,⟨⟨Z920,(R Z6154 u55 55),Z920,Z920⟩,⟨Z1847,Z7155,Z1847,Z1847⟩,⟨(R Z2679 u115 115),(R (R Z7793 u55 55) u61 61),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3852⟩⟩,⟨⟨⟨(R u68 Z180 68),Z5064,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u96 Z1236 96),(R Z6556 u55 55),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2131,Z7413,Z2131,Z2131⟩,Z3052⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z5258,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1440 96),Z6953,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),Z7536,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3337⟩,⟨⟨Z660,Z5743,Z660,Z660⟩,⟨(R u96 Z1643 96),(R Z7087 u37 37),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),Z7702,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3633⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6212,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7194 u37 37),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7816 u37 37) u61 61),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3875⟩⟩,⟨⟨⟨Z263,Z5108,Z263,Z263⟩,⟨(R Z1304 u81 81),(R Z6608 u37 37),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2169,Z7447,Z2169,Z2169⟩,Z3134⟩,⟨⟨Z488,Z5304,Z488,Z488⟩,⟨(R u85 Z1501 85),(R Z6993 u37 37),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2335,Z7578,Z2335,Z2335⟩,Z3420⟩,⟨⟨Z718,(R Z5951 u61 61),Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7118,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2484 112),Z7735,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3701⟩,⟨⟨(R u68 Z1025 68),(R Z6334 u55 55),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z2002 u55 55),Z7218,(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u113 Z2927 113),Z4212⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5145,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1349,(R (R Z6700 u55 55) u61 61),Z1349,Z1349⟩,⟨Z2191,(R Z7466 u37 37),Z2191,Z2191⟩,Z3191⟩,⟨⟨(R u75 Z542 75),Z5508,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1546 96),(R Z7023 u55 55),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),(R Z7596 u61 61),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3493⟩,⟨⟨Z774,Z6094,Z774,Z774⟩,⟨Z1763,(R Z7136 u61 61),Z1763,Z1763⟩,⟨Z2646,(R Z7768 u61 61),Z2646,Z2646⟩,Z3762⟩,⟨⟨(R u54 Z1114 54),(R Z6388 u55 55),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2025,Z7250,Z2025,Z2025⟩,Z2978,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4969,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u85 Z1190 85),(R Z6502 u37 37),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u112 Z2076 112),(R Z7288 u55 55),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R Z378 u4 4),Z5211,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1401,(R Z6909 u37 37),Z1401,Z1401⟩,⟨(R u48 Z2249 48),(R Z7514 u37 37),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u68 Z605 68),Z5696,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1600 96),Z7073,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2428 112),(R Z7627 u55 55),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3589⟩,⟨⟨Z926,(R Z6166 u61 61),Z926,Z926⟩,⟨(R u68 Z1853 68),Z7160,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u54 (R u53 Z2738 53) 54),(R (R Z7799 u37 37) u55 55),(R u54 (R u53 Z2738 53) 54),(R u54 (R u53 Z2738 53) 54)⟩,Z3857⟩⟩,⟨⟨⟨(R u68 Z184 68),Z5068,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1245 96),(R Z6569 u37 37),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,Z7417,Z2136,Z2136⟩,Z3075⟩,⟨⟨(R u65 Z450 65),Z5262,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1450 96),Z6961,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2292,(R Z7540 u37 37),Z2292,Z2292⟩,Z3376⟩,⟨⟨(R Z669 u69 69),Z5749,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1647 96),Z7092,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R Z7706 u37 37),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3641⟩,⟨⟨Z991,Z6224,Z991,Z991⟩,⟨Z1951,(R Z7201 u61 61),Z1951,Z1951⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7827 u55 55),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5120,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1315,(R (R Z6626 u37 37) u61 61),Z1315,Z1315⟩,⟨Z2176,(R Z7452 u61 61),Z2176,Z2176⟩,Z3147⟩,⟨⟨Z500,Z5343,Z500,Z500⟩,⟨(R u85 Z1509 85),Z7003,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2340,Z7582,Z2340,Z2340⟩,Z3436⟩,⟨⟨Z724,Z6046,Z724,Z724⟩,⟨Z1723,Z7122,Z1723,Z1723⟩,⟨(R u113 Z2509 113),(R Z7741 u37 37),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708⟩,⟨⟨(R u68 Z1031 68),Z6344,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2007,(R Z7223 u55 55),Z2007,Z2007⟩,(R u113 Z2934 113),Z4372⟩⟩,⟨⟨⟨Z308,Z5150,Z308,Z308⟩,⟨Z1355,Z6888,Z1355,Z1355⟩,⟨Z2217,(R Z7475 u55 55),Z2217,Z2217⟩,Z3211⟩,⟨⟨(R u75 Z550 75),Z5603,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1556 96),Z7039,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),(R Z7601 u55 55),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6120,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,(R Z7141 u55 55),Z1796,Z1796⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7773 u37 37),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3794⟩,⟨⟨(R u85 Z1127 85),(R Z6398 u61 61),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2029,Z7259,Z2029,Z2029⟩,Z2985,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5053,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u32 Z1209 32),Z6524,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7402,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3035⟩,⟨⟨(R u68 Z386 68),Z5230,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1408,Z6933,Z1408,Z1408⟩,⟨(R u48 Z2260 48),(R Z7523 u37 37),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3318⟩,⟨⟨Z622,Z5706,Z622,Z622⟩,⟨(R u96 Z1604 96),(R Z7078 u55 55),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2432 112),(R Z7631 u61 61),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3614⟩,⟨⟨(R Z933 u81 81),Z6182,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1858,(R (R Z7169 u55 55) u61 61),Z1858,Z1858⟩,⟨(R u54 Z2748 54),(R (R Z7804 u37 37) u55 55),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z5072,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6574,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2152,Z7434,Z2152,Z2152⟩,Z3081⟩,⟨⟨Z472,Z5266,Z472,Z472⟩,⟨(R u96 Z1457 96),Z6965,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2316 u37 37) u61 61),(R (R Z7545 u37 37) u61 61),(R (R Z2316 u37 37) u61 61),(R (R Z2316 u37 37) u61 61)⟩,Z3394⟩,⟨⟨Z677,Z5813,Z677,Z677⟩,⟨(R u96 Z1652 96),Z7097,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),(R (R Z7711 u37 37) u61 61),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3654⟩,⟨⟨Z1016,Z6294,Z1016,Z1016⟩,⟨Z1959,Z7206,Z1959,Z1959⟩,⟨Z2873,(R Z7837 u55 55),Z2873,Z2873⟩,Z3884⟩⟩,⟨⟨⟨Z290,Z5127,Z290,Z290⟩,⟨Z1333,Z6648,Z1333,Z1333⟩,⟨Z2182,(R Z7457 u55 55),Z2182,Z2182⟩,(R Z3155 u117 117)⟩,⟨⟨Z506,Z5414,Z506,Z506⟩,⟨Z1515,(R Z7008 u61 61),Z1515,Z1515⟩,⟨Z2345,(R Z7587 u61 61),Z2345,Z2345⟩,Z3446⟩,⟨⟨(R Z745 u11 11),Z6062,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1749,(R Z7127 u61 61),Z1749,Z1749⟩,⟨(R u113 Z2551 113),(R Z7746 u37 37),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3737⟩,⟨⟨(R u85 Z1070 85),Z6358,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2016,Z7239,Z2016,Z2016⟩,Z2946,Z4512⟩⟩,⟨⟨⟨Z334,Z5167,Z334,Z334⟩,⟨Z1359,(R Z6893 u37 37),Z1359,Z1359⟩,⟨(R u75 Z2225 75),(R Z7487 u61 61),(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5635,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u96 Z1560 96),Z7044,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),(R Z7605 u37 37),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3512⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6134,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7145 u37 37),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2671,(R Z7778 u55 55),Z2671,Z2671⟩,Z3830⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z6414,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u48 Z2048 48),(R Z7265 u37 37),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2990,Z4831⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5060,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1221 32),Z6542,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2116,Z7408,Z2116,Z2116⟩,(R Z3047 u115 115)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z5247,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u32 Z1426 32),Z6940,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2274 112),(R Z7531 u37 37),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3328⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5727,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),Z7082,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),(R Z7697 u37 37),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3618⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6198,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u68 Z1864 68),Z7189,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2821,(R (R Z7812 u37 37) u55 55),Z2821,Z2821⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5092,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1292,(R Z6598 u61 61),Z1292,Z1292⟩,⟨Z2162,Z7442,Z2162,Z2162⟩,Z3101⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5287,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1490 u21 21) u61 61),Z6983,(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨Z2329,(R Z7562 u55 55),Z2329,Z2329⟩,Z3412⟩,⟨⟨Z694,Z5870,Z694,Z694⟩,⟨(R u96 Z1656 96),(R Z7103 u55 55),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R (R Z7729 u55 55) u61 61),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3684⟩,⟨⟨(R u68 Z1021 68),(R Z6318 u37 37),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1974 u118 118),(R Z7211 u55 55),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2891,Z4124⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5141,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1342,(R Z6690 u55 55),Z1342,Z1342⟩,⟨Z2186,(R Z7461 u37 37),Z2186,Z2186⟩,(R u54 Z3175 54)⟩,⟨⟨Z510,Z5459,Z510,Z510⟩,⟨(R u32 Z1523 32),(R Z7013 u37 37),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2351 48),Z7591,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3462⟩,⟨⟨(R u75 Z762 75),Z6080,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1757,Z7131,Z1757,Z1757⟩,⟨(R u113 Z2558 113),(R Z7755 u55 55),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3758⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6374,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2020,Z7245,Z2020,Z2020⟩,Z2965,Z4732⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5183,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1373,Z6898,Z1373,Z1373⟩,⟨(R u75 Z2230 75),(R Z7493 u37 37),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3260⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z5649,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1576 32),(R Z7049 u55 55),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2403 48),(R Z7610 u37 37),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3553⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6139 u37 37),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1843 u4 4),(R Z7150 u37 37),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R Z2675 u115 115),(R Z7783 u55 55),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3847⟩,⟨⟨(R u85 Z1178 85),Z6422,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2061 112),(R Z7270 u37 37),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2995,Z4900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27418 ok27418)
