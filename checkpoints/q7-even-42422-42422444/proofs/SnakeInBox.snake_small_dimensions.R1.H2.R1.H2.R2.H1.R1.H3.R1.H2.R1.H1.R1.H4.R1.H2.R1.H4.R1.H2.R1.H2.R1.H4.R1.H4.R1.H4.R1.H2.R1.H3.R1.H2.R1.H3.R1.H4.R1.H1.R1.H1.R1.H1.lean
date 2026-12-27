import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s34799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 7748524313849688014884) (lf 57349)) (node (lf 828759099802157192) (lf 8855193843688383250456) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1679501) (lf 900818889976905780) (lf 1679501) (lf 1679501)) (node (lf 1080995317913796782) (lf 15973228654) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95118293082253) (lf 954852741804097566) (lf 130855440597066) (lf 95118293082253)) (node (lf 3288670225) (lf 8043744270026546003992) (lf 3288670225) (lf 3288670225)) (node (lf 118211795902611) (lf 954875279644983372) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775554745) (lf 666607518621007880) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117110136283283) (lf 1080973872671359048) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622809) (lf 7896017198347805163550) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 1157560353292206088) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 9002758782482003574796) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 774698309201002512) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 8855401018067335692328) (lf 2105529) (lf 2105529)) (node (lf 1777873) (lf 1098966829697499156) (lf 1777873) (lf 1777873)) (node (lf 3260743) (lf 9003083042754686468110) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 810737552788455440) (lf 765703203097755686) (lf 73735)) (node (lf 33538124898341) (lf 7527055291976643887128) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912858267791) (lf 9150512902146787754038) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 1157559257941311558) (lf 16577880275) (lf 16577880275))) (node (node (lf 43433863536651) (lf 981877088682983464) (lf 137455329034356) (lf 43433863536651)) (node (lf 11363464596172608667668) (lf 8043492070646436053020) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16443416787) (lf 1135020364251758670) (lf 16443416787) (lf 16443416787)) (node (lf 1135045111048913114) (lf 93467615510536) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 5838725139) (lf 1117010366271782998) (lf 5838725139) (lf 5838725139)) (node (lf 8389107765) (lf 1134993975972691998) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 945844441829752844) (lf 1810525) (lf 1810525)) (node (lf 3227927) (lf 9002920912068589207564) (lf 3227927) (lf 3227927))) (node (node (lf 1319057) (lf 7896134284241535614992) (lf 1319057) (lf 1319057)) (node (lf 1468220762757849094) (lf 9150485875051465343020) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16577847527) (lf 141298250874916) (lf 16577847527) (lf 16577847527)) (node (lf 3490125) (lf 7748398204264028389396) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40134926016521) (lf 783715955561054232) (lf 1071947978162110502) (lf 40134926016521)) (node (lf 61026184060967) (lf 7379517368183718068248) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125265038) (lf 9150485882748046737466) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028021) (lf 1157555960211685458) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9346855575561) (lf 900815593925050414) (lf 1108016358136594536) (lf 9346855575561)) (node (lf 7986421815) (lf 7379517370382741323804) (lf 7986421815) (lf 7986421815)) (node (lf 7986733143) (lf 1117024657439916144) (lf 7986733143) (lf 7986733143)) (node (lf 69827243729007) (lf 945830695518486536) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 972865490711117960) (lf 7895891089861657165840) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228341807) (lf 9150395800859894513704) (lf 4228341807) (lf 4228341807)) (node (lf 16980353237) (lf 9530515470) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 9002749776382260445198) (lf 3522847) (lf 3522847))) (node (node (lf 1324083581899038726) (lf 7600761203478323494936) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 14564270279) (lf 9150404811357684154414) (lf 14564270279) (lf 14564270279)) (node (lf 1958123) (lf 1157540564095877158) (lf 1958123) (lf 1958123)) (node (lf 3408225) (lf 8781596016378737475604) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2885787659) (lf 783715955829489692) (lf 9076707904856236048426) (lf 2885787659)) (node (lf 131404458746023) (lf 7822320290746845429784) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432137) (lf 9150512912042392404040) (lf 14027432137) (lf 14027432137)) (node (lf 136905775538391) (lf 5460866824533992112136) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5570207763) (lf 837769597188259894) (lf 5570207763) (lf 5570207763)) (node (lf 8120639543) (lf 6641584558137745408030) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 765700456466169864) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 7305577262904345001996) (lf 3227907) (lf 3227907))) (node (node (lf 119859250970780) (lf 6346391609265000529936) (lf 119859250970780) (lf 119859250970780)) (node (lf 1056831) (lf 7527172394363048755240) (lf 1056831) (lf 1056831)) (node (lf 14967038159) (lf 747686058761961492) (lf 14967038159) (lf 14967038159)) (node (lf 3457327) (lf 115458251046926) (lf 3457327) (lf 3457327))) (node (node (lf 31338833174537) (lf 8043492068447412797464) (lf 31338833174537) (lf 31338833174537)) (node (lf 128656686547147) (lf 9150548926545760272430) (lf 128656686547147) (lf 128656686547147)) (node (lf 138554573144268) (lf 945849391041364010) (lf 138554573144268) (lf 138554573144268)) (node (lf 3211639) (lf 9224119724561060380708) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 155655) (lf 3383707) (lf 8781559996377811468324) (lf 155655)) (node (lf 1342097980676988938) (lf 6420241640352802766872) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 61028331806791) (lf 8043744285419708792884) (lf 61028331806791) (lf 61028331806791)) (node (lf 1076488969238724782) (lf 16510099574) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 94568470151309) (lf 1134996726899245086) (lf 14093713490) (lf 94568470151309)) (node (lf 11879702697) (lf 9150566928849641881624) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970954121427) (lf 8043744299713359953998) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9445854497302812229816) (lf 7305649318299359805448) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117110136348821) (lf 963882481382768716) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414197357364871227) (lf 9297978755151535980574) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 121510733439179) (lf 666609719321985036) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293453) (lf 765688909446594572) (lf 3293453) (lf 3293453))) (node (node (lf 12819095695) (lf 8855220860888101011472) (lf 12819095695) (lf 12819095695)) (node (lf 9445588753034933305504) (lf 9298140890235679752232) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1712289) (lf 1157562553120800788) (lf 1712289) (lf 1712289)) (node (lf 3408201) (lf 7748371182666264117268) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617368583) (lf 918823943845543952) (lf 11140923430) (lf 2617368583)) (node (lf 11879686315) (lf 8043564126041450856472) (lf 11879686315) (lf 11879686315)) (node (lf 113813078204559) (lf 8855401025763917086774) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 1157540566511796298) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 81605370723237347941498886) (lf 92369916510248) (lf 1126008766681907270) (lf 81605370723237347941498886)) (node (lf 134702591025317) (lf 7379454319987958022172) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368533) (lf 1135023662786642004) (lf 14564368533) (lf 14564368533)) (node (lf 1130536563082215610) (lf 111059801817096) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10256632915856673882118) (lf 1117024659922944112) (lf 10256632915856673882118) (lf 10256632915856673882118)) (node (lf 12685107381) (lf 6715398561528040243240) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 1071945231396356108) (lf 6241869853) (lf 6241869853)) (node (lf 3473689) (lf 9076870017950147264524) (lf 3473689) (lf 3473689))) (node (node (lf 1351717) (lf 1080943083862753296) (lf 1351717) (lf 1351717)) (node (lf 117661570236615) (lf 927836089694666796) (lf 117661570236615) (lf 117661570236615)) (node (lf 16577781927) (lf 1157560355171254308) (lf 16577781927) (lf 16577781927)) (node (lf 3162451) (lf 111060607123476) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79791760605864921497911300) (lf 900809545872900120) (lf 9076870032243798425638) (lf 79791760605864921497911300)) (node (lf 61027123585067) (lf 7896026202248525037592) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436465225) (lf 7896134307331279798330) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982863540) (lf 1157562557281550418) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 82209907429036952849072140) (lf 1080959579020197934) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11437512784544570728486) (lf 9150485866255372320796) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804116164807) (lf 91270270689318) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711701987074490430) (lf 1107960283043528712) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10671595667) (lf 5829873768000938803216) (lf 10671595667) (lf 10671595667)) (node (lf 4228309023) (lf 7822239234749645635624) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 945844441963970574) (lf 6376087639) (lf 6376087639)) (node (lf 3309863) (lf 747675610448707598) (lf 3309863) (lf 3309863))) (node (node (lf 127005338443943) (lf 702645113209454616) (lf 127005338443943) (lf 127005338443943)) (node (lf 972891882211819656) (lf 7600959373956556062766) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846282987) (lf 1071947981584711718) (lf 16846282987) (lf 16846282987)) (node (lf 3514795) (lf 1107966880113295380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033517067) (lf 927831143905607708) (lf 1107978974741200938) (lf 5033517067)) (node (lf 8781442908838841073806) (lf 9298059816646293913624) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027399313) (lf 8855401035659521736776) (lf 14027399313) (lf 14027399313)) (node (lf 1117028513516142774) (lf 7453115184498247565320) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1728659) (lf 954863187500105782) (lf 1728659) (lf 1728659)) (node (lf 3825541145) (lf 7600815249972386922526) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 891801246032773128) (lf 8120901657) (lf 8120901657)) (node (lf 3318163) (lf 9002677717688710758412) (lf 3318163) (lf 3318163))) (node (node (lf 33537050976269) (lf 7526983229984559317008) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788214909369626001440) (lf 8043681228427855724584) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056861) (lf 10805739540) (lf 1056861) (lf 1056861)) (node (lf 3359035) (lf 135249460641806) (lf 3359035) (lf 3359035))) (node (node (lf 89462576903014139050622984) (lf 711652312464211992) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12249052440094493458444) (lf 981880384734838830) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 138554572898476) (lf 1157555957527330858) (lf 138554572898476) (lf 138554572898476)) (node (lf 3408249) (lf 8781415881189735350308) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1327250) (lf 3506559) (lf 9076743930354720194596) (lf 1327250)) (node (lf 129204361732267) (lf 7895981166252251250712) (lf 129204361732267) (lf 129204361732267)) (node (lf 61028197556239) (lf 8043618185729653817398) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161131920359472) (lf 909835987185123398) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 918828892453732493) (lf 810740302842593320) (lf 15972810856) (lf 918828892453732493)) (node (lf 11879686289) (lf 1134990677437808664) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 963883578411368526) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 9002749773083725561864) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 954862087519248530) (lf 1117005968225271886) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1126004373065261226) (lf 7896125284738862252062) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 138003676356811) (lf 747686058225090572) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375377) (lf 115458116829196) (lf 3375377) (lf 3375377))) (node (node (lf 1318945) (lf 819734305474789392) (lf 1318945) (lf 1318945)) (node (lf 1736904) (lf 1116985075021316136) (lf 1736904) (lf 1736904)) (node (lf 1892515) (lf 11006910500) (lf 1892515) (lf 1892515)) (node (lf 3539273) (lf 9076536755975767752724) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4765048839) (lf 1080953530431176720) (lf 137450094542886) (lf 4765048839)) (node (lf 11611234445) (lf 6715425574329711493144) (lf 11611234445) (lf 11611234445)) (node (lf 131406606491847) (lf 9298140897932261146678) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389566517) (lf 1157555959674814538) (lf 8389566517) (lf 8389566517))) (node (node (lf 113811198713999) (lf 918828892922937388) (lf 945866979402203210) (lf 113811198713999)) (node (lf 846777897163456660) (lf 9297915703657241051164) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16443416725) (lf 1080981566769725526) (lf 16443416725) (lf 16443416725)) (node (lf 114852675792889672658288700) (lf 134149546344456) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 138549404876924) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 8043564134837543878696) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1157562552583929868) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 7453151216593801478158) (lf 3440925) (lf 3440925))) (node (node (lf 2751766533) (lf 6198808653873847435288) (lf 2751766533) (lf 2751766533)) (node (lf 1646665) (lf 1116987274044571692) (lf 1646665) (lf 1646665)) (node (lf 7584161833) (lf 1157518573862993958) (lf 7584161833) (lf 7584161833)) (node (lf 3293523) (lf 134150351650836) (lf 3293523) (lf 3293523)))) (node (node (node (lf 110512261177481) (lf 963859940656201752) (lf 11409358890) (lf 110512261177481)) (node (lf 97318524477583) (lf 819738703521300504) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965261) (lf 927843786276061242) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 141304022384744) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015049) (lf 900818892459933748) (lf 97316511015049) (lf 97316511015049)) (node (lf 135252682408119) (lf 927827293601644572) (lf 135252682408119) (lf 135252682408119)) (node (lf 1108007568621101266) (lf 1157502079175065608) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1056889) (lf 7453124193896525578252) (lf 1056889) (lf 1056889))) (node (node (lf 14698127507) (lf 6641530507245635469328) (lf 14698127507) (lf 14698127507)) (node (lf 8523341855) (lf 819747499614322728) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 1157555955648282638) (lf 8523604055) (lf 8523604055)) (node (lf 3195179) (lf 93468018163726) (lf 3195179) (lf 3195179))) (node (node (lf 1035923583082487970) (lf 6641539518842936737816) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1486230763086635018) (lf 900815591442022446) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16846250155) (lf 1157562554328760358) (lf 16846250155) (lf 16846250155)) (node (lf 3309935) (lf 6272640672762163413028) (lf 3309935) (lf 3309935)))) (node (node (node (lf 15944059559941) (lf 774708756708950046) (lf 115462009143366) (lf 15944059559941)) (node (lf 1450033) (lf 918817895323631640) (lf 1450033) (lf 1450033)) (node (lf 50033618231379) (lf 9150566955237920948296) (lf 50033618231379) (lf 50033618231379)) (node (lf 1112522164304265398) (lf 6124958618387998687240) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 46731190542357) (lf 1116992774085738550) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639145) (lf 9150341752166807830558) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 945844441561317384) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 7453223273088327909388) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020239958036) (lf 7527028265980833103888) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564833) (lf 918826691416653864) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 909815645347594260) (lf 1827033) (lf 1827033)) (node (lf 3440961) (lf 909805197034340366) (lf 3440961) (lf 3440961))) (node (node (lf 92919941079177) (lf 6715371531134182948888) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679563) (lf 9298276001523035996206) (lf 1679563) (lf 1679563)) (node (lf 62129856700463) (lf 13288874054) (lf 62129856700463) (lf 62129856700463)) (node (lf 3506553) (lf 108862657576996) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1409392645) (lf 734173610343907344) (lf 9224443983734231646244) (lf 1409392645)) (node (lf 1053937981860438178) (lf 6641611576436974796824) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114912858300615) (lf 8043681236124437119030) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 108862456528966) (lf 16577896691) (lf 16577896691))) (node (node (lf 25840603766799) (lf 918826693899681832) (lf 134156391448686) (lf 25840603766799)) (node (lf 16174686353) (lf 6715326497336932417564) (lf 16174686353) (lf 16174686353)) (node (lf 14564368595) (lf 9150666037728258162766) (lf 14564368595) (lf 14564368595)) (node (lf 1702428837122097210) (lf 7305658325498614562824) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 5838725145) (lf 1117009266760155220) (lf 5838725145) (lf 5838725145)) (node (lf 4094124061) (lf 9298122870339612098590) (lf 4094124061) (lf 4094124061)) (node (lf 14698569931) (lf 17248124940) (lf 14698569931) (lf 14698569931)) (node (lf 3490065) (lf 135249326424076) (lf 3490065) (lf 3490065))) (node (node (lf 270353) (lf 7600977371862391160848) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 819749698637578284) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 133056612319394) (lf 1157536165915082788) (lf 133056612319394) (lf 133056612319394)) (node (lf 3293515) (lf 747678908983590932) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133315338245) (lf 734172511369134104) (lf 9076689888258703278118) (lf 40133315338245)) (node (lf 6936768500368374268044) (lf 8043591147639215128600) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 1135007170112225334) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641320629) (lf 1126010968322555978) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 113261375783055) (lf 1116987276527599660) (lf 9076897073632771997770) (lf 113261375783055)) (node (lf 1098981675319459988) (lf 774704906270769180) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6376054867) (lf 1080983765792981082) (lf 6376054867) (lf 6376054867)) (node (lf 139105067245757) (lf 9002902895471056437256) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107194376) (lf 6346364587667236257808) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091053) (lf 7600869298665473605672) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 1157515273717448718) (lf 14832853197) (lf 14832853197)) (node (lf 3408159) (lf 6272631653468280750094) (lf 3408159) (lf 3408159))) (node (node (lf 98967322140834) (lf 6715317487938654404632) (lf 98967322140834) (lf 98967322140834)) (node (lf 12101532535098593321030) (lf 810743598894448686) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66528037642313) (lf 1157533967026012198) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359067) (lf 909808495569223700) (lf 3359067) (lf 3359067)))) (node (node (node (lf 109962438246537) (lf 89620399243288) (lf 137450362978346) (lf 109962438246537)) (node (lf 131403384971431) (lf 9150422813661565763608) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027448525) (lf 9298276008120105762874) (lf 14027448525) (lf 14027448525)) (node (lf 69826975031351) (lf 1157562559160598638) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674638256168252850312) (lf 963869287243235380) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1515577) (lf 1116978477951549468) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1157506477221642248) (lf 1777753) (lf 1777753)) (node (lf 2105585) (lf 6051198665889813790732) (lf 2105585) (lf 2105585))) (node (node (lf 14698373279) (lf 7895909104260166680592) (lf 14698373279) (lf 14698373279)) (node (lf 12819292335) (lf 7896044225443127574568) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 1125988427059118094) (lf 8523603999) (lf 8523603999)) (node (lf 3391789) (lf 9002776797980024717326) (lf 3391789) (lf 3391789))) (node (node (lf 31338833174565) (lf 7526983234382605828120) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314784459) (lf 8855364992568851546158) (lf 129207314784459) (lf 129207314784459)) (node (lf 16980517069) (lf 891806195512819754) (lf 16980517069) (lf 16980517069)) (node (lf 3457393) (lf 747687705076613156) (lf 3457393) (lf 3457393)))) (node (node (node (lf 42334217707533) (lf 837759151492251678) (lf 135253218738246) (lf 42334217707533)) (node (lf 7583703087) (lf 9150512885654113337368) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157712302098) (lf 1080973870188331080) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 113643749955258445950812216) (lf 6051198663690790535176) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801122309) (lf 963872585778118714) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416622745) (lf 7600842271570151194654) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 1071945231127920648) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 6272640659568023879692) (lf 3383707) (lf 3383707))) (node (node (lf 12684861589) (lf 7527046280379342618640) (lf 12684861589) (lf 12684861589)) (node (lf 1548449) (lf 9150512894450206359592) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 88520618999828) (lf 1810649) (lf 1810649)) (node (lf 3547567) (lf 9076743918260092289038) (lf 3547567) (lf 3547567))) (node (node (lf 828759099802173604) (lf 7600815246673852039192) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1712333) (lf 819754096684089396) (lf 1712333) (lf 1712333)) (node (lf 132507191861423) (lf 14094180434) (lf 132507191861423) (lf 132507191861423)) (node (lf 3375485) (lf 130852890460196) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 8781541981979301953572) (lf 90117)) (node (lf 1400875) (lf 9150341748868272947224) (lf 1400875) (lf 1400875)) (node (lf 14832738445) (lf 918833288486420532) (lf 14832738445) (lf 14832738445)) (node (lf 8855513644349823500462) (lf 17248927854) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112710479126669) (lf 963859941058854942) (lf 134153975529546) (lf 112710479126669)) (node (lf 7583703081) (lf 9150548914451132366872) (lf 7583703081) (lf 7583703081)) (node (lf 133605361361107) (lf 1080976069211586636) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775325369) (lf 8781316786604770230280) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99516339658901) (lf 1117002669690388552) (lf 99516339658901) (lf 99516339658901)) (node (lf 9150418326558640242840) (lf 6863008537417445982238) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 67626072694859) (lf 1157562552315494408) (lf 67626072694859) (lf 67626072694859)) (node (lf 3391755) (lf 9076545758776975998988) (lf 3391755) (lf 3391755))) (node (node (lf 4228112399) (lf 7379481334988652527632) (lf 4228112399) (lf 4228112399)) (node (lf 1450145) (lf 9150548923247225389096) (lf 1450145) (lf 1450145)) (node (lf 2105561) (lf 1157559254585868308) (lf 2105561) (lf 2105561)) (node (lf 3293511) (lf 9076870019049658892302) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 819744752043212816) (lf 108862791794726) (lf 2617319431)) (node (lf 24741897609229) (lf 7600842268271616311320) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967695) (lf 8855392018564662329398) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315731) (lf 1157560357452955718) (lf 16846315731) (lf 16846315731))) (node (node (lf 25840603750407) (lf 1080956280485314600) (lf 137455463252086) (lf 25840603750407)) (node (lf 11363716799950966136852) (lf 6420223628153316507676) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14295916693) (lf 963886876946251860) (lf 14295916693) (lf 14295916693)) (node (lf 1135045111048913082) (lf 7748398197666958622728) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 5838725127) (lf 1135024764781297750) (lf 5838725127) (lf 5838725127)) (node (lf 4094009373) (lf 7379472340983537303592) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 1157540562351046668) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 9076707888363561631756) (lf 3277079) (lf 3277079))) (node (node (lf 1351843) (lf 927820696531877904) (lf 1351843) (lf 1351843)) (node (lf 118211393167559) (lf 900814491930394668) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911047) (lf 1157555957124677668) (lf 16040911047) (lf 16040911047)) (node (lf 3408207) (lf 765693307493105684) (lf 3408207) (lf 3408207)))) (node (node (node (lf 40134926082057) (lf 810737553325326360) (lf 1098969576328986662) (lf 40134926082057)) (node (lf 25841409253391) (lf 7527091320773662916632) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 9298059835337991585850) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641074869) (lf 1157559258746617938) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 26939175854089) (lf 918829992434565166) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228309031) (lf 7896026204447548293148) (lf 4228309031) (lf 4228309031)) (node (lf 7986667591) (lf 1135039055949430896) (lf 7986667591) (lf 7986667591)) (node (lf 115457138711704186634747998) (lf 9002956938666584981512) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 972878685320454292) (lf 8043465042451602014224) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 4228341791) (lf 810740300359565352) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 891801246435426318) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 91268994875406) (lf 3211559) (lf 3211559))) (node (node (lf 1324087979945549830) (lf 7895909108658213191704) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 13490512009) (lf 9297978763947629002798) (lf 13490512009) (lf 13490512009)) (node (lf 2056427) (lf 91270270484518) (lf 2056427) (lf 2056427)) (node (lf 3440993) (lf 9002956945263654748180) (lf 3440993) (lf 3440993)))) (node (node (node (lf 5033271307) (lf 810737553593761820) (lf 945849387216158762) (lf 5033271307)) (node (lf 131403384938639) (lf 7896107267041817853976) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 927851482857455688) (lf 16174948557) (lf 16174948557)) (node (lf 136905775308983) (lf 6051162634893771505672) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 679955) (lf 900819991971561526) (lf 679955) (lf 679955)) (node (lf 3825639465) (lf 6715371534432717832222) (lf 3825639465) (lf 3825639465)) (node (lf 5973385241) (lf 1157518571849728008) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 7748299120674179547148) (lf 3252619) (lf 3252619))) (node (node (lf 119859250954386) (lf 6420178585559972954128) (lf 119859250954386) (lf 119859250954386)) (node (lf 499769) (lf 7600959370658021179432) (lf 499769) (lf 499769)) (node (lf 14967038111) (lf 1157516373631746068) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 9530310670) (lf 3391797) (lf 3391797))) (node (node (lf 57727112241161) (lf 8855148807692109463576) (lf 57727112241161) (lf 57727112241161)) (node (lf 128657491853515) (lf 963865986225324078) (lf 128657491853515) (lf 128657491853515)) (node (lf 138554573144236) (lf 1157540564364312618) (lf 138554573144236) (lf 138554573144236)) (node (lf 3252619) (lf 93469494558756) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 9002920925262728740900) (lf 155659)) (node (lf 1342104577746755594) (lf 7379472332187444281368) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 52232104534087) (lf 963869284760207412) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974385) (lf 17248993398) (lf 1974385) (lf 1974385))) (node (node (lf 112160656195725) (lf 89620801896478) (lf 130855977467986) (lf 112160656195725)) (node (lf 11879702673) (lf 981868290106933272) (lf 11879702673) (lf 11879702673)) (node (lf 1089988771796639890) (lf 8855401038958056620110) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1153058410315055288) (lf 7453223270889304653832) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 810733705035423890) (lf 112161125810252) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16845873339) (lf 7896044219945569435678) (lf 16845873339) (lf 16845873339)) (node (lf 14832853195) (lf 1157506477490077708) (lf 14832853195) (lf 14832853195)) (node (lf 3211535) (lf 9076563773175485513740) (lf 3211535) (lf 3211535))) (node (node (lf 14966579343) (lf 810727106220032016) (lf 14966579343) (lf 14966579343)) (node (lf 14295867593) (lf 981877086199955496) (lf 14295867593) (lf 14295867593)) (node (lf 9445732885817342951584) (lf 747687708901818404) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424585) (lf 738671709728833556) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764852231) (lf 927831143100301328) (lf 130853024677926) (lf 4764852231)) (node (lf 103915460059301) (lf 9150368770466037219352) (lf 103915460059301) (lf 103915460059301)) (node (lf 131406606491851) (lf 9150548930943806783542) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727597867061) (lf 111061479784522) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 81605370723245044522893318) (lf 783720904101576748) (lf 9003083073541012045894) (lf 81605370723245044522893318)) (node (lf 103915996881045) (lf 7600815248872875294748) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771093) (lf 9298140915524447191126) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727732084797) (lf 115457848393736) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10256777031044749737990) (lf 131952335110256) (lf 10256777031044749737990) (lf 10256777031044749737990)) (node (lf 12685107373) (lf 7379481348182792060968) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 1157559254048997388) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 6124985643284297842702) (lf 3490073) (lf 3490073))) (node (node (lf 29140078370853) (lf 1116971880881782800) (lf 29140078370853) (lf 29140078370853)) (node (lf 126457663258823) (lf 954857687458938924) (lf 126457663258823) (lf 126457663258823)) (node (lf 15503777959) (lf 1125990077601628196) (lf 15503777959) (lf 15503777959)) (node (lf 3195219) (lf 115458653700116) (lf 3195219) (lf 3195219)))) (node (node (node (lf 79791760605869319544422404) (lf 918823944382414872) (lf 108863060230186) (lf 79791760605869319544422404)) (node (lf 61026049810447) (lf 8043600154838469885976) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965263) (lf 8043708259921224646714) (lf 7583965263) (lf 7583965263)) (node (lf 1117027414004367540) (lf 141303216980072) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 82209907429036952849072136) (lf 1116988376039227438) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802505322663) (lf 900805695837372444) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 17247830049) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105473) (lf 5460875833932270125068) (lf 2105473) (lf 2105473))) (node (node (lf 12550660253) (lf 6198808649475800924176) (lf 12550660253) (lf 12550660253)) (node (lf 8523341879) (lf 7896026211044618059816) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 141296774479886) (lf 6376087631) (lf 6376087631)) (node (lf 3326247) (lf 8781397854696597929998) (lf 3326247) (lf 3326247))) (node (node (lf 127005875314855) (lf 6198817661073102192664) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 7822320302841473335342) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1157555957258895398) (lf 16040943819) (lf 16040943819)) (node (lf 3539297) (lf 1125981278891212820) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9814001136676590682123) (lf 954852741669879836) (lf 1125993373519118378) (lf 9814001136676590682123)) (node (lf 8781505959783715651726) (lf 900803496814116888) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948497) (lf 9298122893429356281928) (lf 16174948497) (lf 16174948497)) (node (lf 1117028513516011702) (lf 8781280757807751200776) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1220629) (lf 963870386754863158) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 7822176178857304195102) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 1157533965012746248) (lf 14564384981) (lf 14564384981)) (node (lf 3326211) (lf 9076464693983683182604) (lf 3326211) (lf 3326211))) (node (node (lf 51129237020685) (lf 7600770206279531741200) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564861) (lf 9150485872852442087464) (lf 1564861) (lf 1564861)) (node (lf 729169) (lf 17248190484) (lf 729169) (lf 729169)) (node (lf 3350935) (lf 137448483930126) (lf 3350935) (lf 3350935))) (node (node (lf 89464347826477860678565896) (lf 6346436649659320827928) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1495245659191222284) (lf 9150666020136072118318) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1957999) (lf 1157559256062263338) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 9002776810074652622884) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 872488965) (lf 3539327) (lf 1071946878650482724) (lf 872488965)) (node (lf 129205167038635) (lf 8043555118842196099096) (lf 129205167038635) (lf 129205167038635)) (node (lf 61029271330887) (lf 9297996782744185028662) (lf 61029271330887) (lf 61029271330887)) (node (lf 16175194321) (lf 1157536168196784198) (lf 16175194321) (lf 16175194321))) (node (node (lf 1171471) (lf 819747502097350696) (lf 16375513192) (lf 1171471)) (node (lf 16174686381) (lf 6198817663272125448220) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158293) (lf 8855419053356566134862) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979451) (lf 9076536749378697986056) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 954862087519273109) (lf 1135020366734786638) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1548349) (lf 7896134291938117009438) (lf 1548349) (lf 1548349)) (node (lf 14967070923) (lf 765700456734605324) (lf 14967070923) (lf 14967070923)) (node (lf 3408145) (lf 9396092940) (lf 3408145) (lf 3408145))) (node (node (lf 270367) (lf 7896044212248988041232) (lf 270367) (lf 270367)) (node (lf 1736908) (lf 1134999473530830888) (lf 1736908) (lf 1736908)) (node (lf 1990891) (lf 17248321572) (lf 1990891) (lf 1990891)) (node (lf 3195211) (lf 6272640663966070390804) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 1116982327450206224) (lf 7748524314949199642662) (lf 1122313)) (node (lf 11879686309) (lf 7379508360984463310872) (lf 11879686309) (lf 11879686309)) (node (lf 122609439662223) (lf 9298239977124063477814) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727329169461) (lf 1157559258209747018) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198828687) (lf 927836092177694764) (lf 9002956974950468698186) (lf 113811198828687)) (node (lf 1098981675520925860) (lf 756690507761254428) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9003002018649834406036) (lf 1117010363788755030) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14020102025499227422780) (lf 135249057988616) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1677893641) (lf 5756068777307456864272) (lf 1677893641) (lf 1677893641)) (node (lf 12685058205) (lf 783718702595293224) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 725160913396727822) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 666610817155891214) (lf 3473693) (lf 3473693))) (node (node (lf 3020201989) (lf 6346382606463792283672) (lf 3020201989) (lf 3020201989)) (node (lf 44535120453641) (lf 1135001672554086444) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032777) (lf 11141390374) (lf 8121032777) (lf 8121032777)) (node (lf 3342675) (lf 135249863294996) (lf 3342675) (lf 3342675)))) (node (node (node (lf 110512261243017) (lf 1080953530968047640) (lf 130853293113386) (lf 110512261243017)) (node (lf 131403519221927) (lf 7379535382582227583000) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965257) (lf 8855419042361449857082) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511255) (lf 1157559260625666158) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6493974569610265067656) (lf 918833290969448500) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135252279746726) (lf 8043744272225569259548) (lf 135252279746726) (lf 135252279746726)) (node (lf 1108004270019068102) (lf 725157614459142152) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1056881) (lf 639588119879991308) (lf 1056881) (lf 1056881))) (node (node (lf 14698373277) (lf 6715317483540607893520) (lf 14698373277) (lf 14698373277)) (node (lf 12819325111) (lf 7379535391378320605224) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 1157559254183215118) (lf 6376054815) (lf 6376054815)) (node (lf 3244331) (lf 7453250295785603809294) (lf 3244331) (lf 3244331))) (node (node (lf 1035927981128999074) (lf 6715326495137909162008) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1486237360156401674) (lf 7600977388355065577518) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 15772246187) (lf 11408850977) (lf 15772246187) (lf 15772246187)) (node (lf 3342703) (lf 91270471270436) (lf 3342703) (lf 3342703)))) (node (node (node (lf 42332338626565) (lf 783715955963707422) (lf 13288407110) (lf 42332338626565)) (node (lf 3288719405) (lf 7822347312344609701912) (lf 3288719405) (lf 3288719405)) (node (lf 1522266157846528083) (lf 9298140907827865796680) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440393833) (lf 78074452492296) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46730922074117) (lf 1135007172595253302) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416639129) (lf 7527046288075924013086) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 1157540562082611208) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 8781388846397831544844) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020239958028) (lf 756683910691487760) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105535) (lf 7822347321140702724136) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 1157536164841340948) (lf 1827025) (lf 1827025)) (node (lf 3473729) (lf 9076707889463073259534) (lf 3473729) (lf 3473729))) (node (node (lf 97318121808009) (lf 6862945483724127797272) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980237) (lf 1116988373556199470) (lf 13758980237) (lf 13758980237)) (node (lf 69826438094895) (lf 17248600134) (lf 69826438094895) (lf 69826438094895)) (node (lf 3187075) (lf 111061680865316) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 2483134469) (lf 756694357259911184) (lf 9224480012531250675748) (lf 2483134469)) (node (lf 1053944578930204834) (lf 6715398552731947221016) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 131405666967755) (lf 900819989488533558) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 141300532576326) (lf 16846332147) (lf 16846332147))) (node (node (lf 43432789811215) (lf 927833893154439208) (lf 135255903092846) (lf 43432789811215)) (node (lf 8855234388183685070992) (lf 7526983236581629083676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134704738771155) (lf 9298239990318203011150) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067229371) (lf 7453232278088559411208) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 5838675975) (lf 1135023665269669972) (lf 5838675975) (lf 5838675975)) (node (lf 8389107771) (lf 963857190132301854) (lf 8389107771) (lf 8389107771)) (node (lf 16846119123) (lf 891801246301208588) (lf 16846119123) (lf 16846119123)) (node (lf 3522833) (lf 137448349712396) (lf 3522833) (lf 3522833))) (node (node (lf 1319071) (lf 7896125277042280857616) (lf 1319071) (lf 1319071)) (node (lf 12027664488512367419398) (lf 7379535393577343860780) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 958569) (lf 1157540563961659428) (lf 958569) (lf 958569)) (node (lf 3342667) (lf 8781397857995132813332) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40133852209157) (lf 734173610880778264) (lf 909818391173873702) (lf 40133852209157)) (node (lf 1433647) (lf 9150395792063801491480) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 7822320309438543102010) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664576213) (lf 1157562556744679498) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927837191354318991) (lf 810743601377476654) (lf 9076870056433054236754) (lf 927837191354318991)) (node (lf 9002857885867424645268) (lf 7379481341585722294300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 9298276025712291807322) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599005) (lf 9224263824355973709832) (lf 16980599005) (lf 16980599005))) (node (node (lf 119307280490633) (lf 6420151563962208682000) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091037) (lf 7822230227550390878248) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 747686058359308302) (lf 16980353243) (lf 16980353243)) (node (lf 3440927) (lf 90169483231246) (lf 3440927) (lf 3440927))) (node (node (lf 98967590576290) (lf 6862891440528599253016) (lf 98967590576290) (lf 98967590576290)) (node (lf 99135754527527676485877768) (lf 7600878309163263246382) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 909818394999078950) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391835) (lf 8781559987581718446100) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109962438312073) (lf 734173611149213724) (lf 891806191687614506) (lf 109962438312073)) (node (lf 105015105904783) (lf 9297996766251510611992) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448521) (lf 1116994970625966138) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537923154006) (lf 1157560360539963508) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7674638256168252833928) (lf 1116991674574110772) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655861) (lf 1134992876461064220) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 738678858701897736) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 6124985642184786214924) (lf 3162371) (lf 3162371))) (node (node (lf 14698373267) (lf 9150287701274697891856) (lf 14698373267) (lf 14698373267)) (node (lf 12819292319) (lf 8043618178033072422952) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 1157562552718147598) (lf 14967070935) (lf 14967070935)) (node (lf 3440941) (lf 9076563774274997141518) (lf 3440941) (lf 3440941))) (node (node (lf 22542605918217) (lf 7600770210677578252312) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 9150512897748741242926) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517037) (lf 1157533967294447658) (lf 16980517037) (lf 16980517037)) (node (lf 3482023) (lf 8781397866791225835556) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42333143932933) (lf 900809546275553310) (lf 137452242026566) (lf 42333143932933)) (node (lf 3288703017) (lf 9298086838244058185752) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157846519826) (lf 9298276015816687157320) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 113643749955258445145505848) (lf 6124985639985762959368) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 83418980732527781374738436) (lf 1116994973108994106) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622837) (lf 8855220868584682405918) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 1157555955245629448) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 91268860657676) (lf 3178761) (lf 3178761))) (node (node (lf 12684861581) (lf 7600833256674315042832) (lf 12684861581) (lf 12684861581)) (node (lf 2105533) (lf 927833890671411240) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 141297177133076) (lf 1810641) (lf 1810641)) (node (lf 3162439) (lf 1071934784022577166) (lf 3162439) (lf 3162439))) (node (node (lf 792726454291169416) (lf 7822176175558769311768) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027432077) (lf 7822320306140008218676) (lf 14027432077) (lf 14027432077)) (node (lf 131407411798191) (lf 17248698450) (lf 131407411798191) (lf 131407411798191)) (node (lf 3391869) (lf 134151425392676) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 9076689887159191650340) (lf 155653)) (node (lf 32438747504683) (lf 9297915701458217795608) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 8855364995867386429492) (lf 1695823) (lf 1695823)) (node (lf 1080995317913600174) (lf 16375881844) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 112711552868493) (lf 981874339568369694) (lf 135253487173706) (lf 112711552868493)) (node (lf 7583703057) (lf 963853891597418520) (lf 7583703057) (lf 7583703057)) (node (lf 120410819158163) (lf 1117004866230616140) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641107641) (lf 9076464691784659927048) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117108525703317) (lf 1135017068199903304) (lf 117108525703317) (lf 117108525703317)) (node (lf 1531963) (lf 7896026205547059920926) (lf 1531963) (lf 1531963)) (node (lf 12765696389844770185298) (lf 725157614727577612) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3178765) (lf 93467883945996) (lf 3178765) (lf 3178765))) (node (node (lf 6375596047) (lf 7527055287578597376016) (lf 6375596047) (lf 6375596047)) (node (lf 2105521) (lf 963862687690440744) (lf 2105521) (lf 2105521)) (node (lf 1777825) (lf 1107974028952256532) (lf 1777825) (lf 1777825)) (node (lf 3342663) (lf 6125057704176870785044) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 837759150552727568) (lf 111061815083046) (lf 4764803079)) (node (lf 90671650296583557193433100) (lf 7822203197156533583896) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609439695047) (lf 954863185017077814) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 1157562556476244038) (lf 2007157) (lf 2007157))) (node (node (lf 43433863667727) (lf 1116985077504344104) (lf 945864780378947654) (lf 43433863667727)) (node (lf 93091568025198314593222676) (lf 6641584557038233780252) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319253) (lf 1080980467258097748) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135045110511911098) (lf 9076563770976462258184) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 5838921759) (lf 117658683949142) (lf 5838921759) (lf 5838921759)) (node (lf 8389107757) (lf 7600833269868454576168) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 88520082128908) (lf 6241869901) (lf 6241869901)) (node (lf 3408153) (lf 9002956940865608237068) (lf 3408153) (lf 3408153))) (node (node (lf 1368227) (lf 8855401004873196158992) (lf 1368227) (lf 1368227)) (node (lf 127007486189767) (lf 7600977387255553949740) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911015) (lf 1098968479837356068) (lf 16040911015) (lf 16040911015)) (node (lf 3457359) (lf 8781415872393642328084) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79790579942186610048679940) (lf 819744752580083736) (lf 1107976775717945382) (lf 79790579942186610048679940)) (node (lf 61026049810471) (lf 7600878297068635340824) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 900822188511789114) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 1108000967859552338) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361898505) (lf 927837191689322542) (lf 44531361898505) (lf 44531361898505)) (node (lf 7986470967) (lf 819740902544556060) (lf 7986470967) (lf 7986470967)) (node (lf 135804250415303) (lf 1135043453995942008) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457138711704186634616894) (lf 1071931485487693832) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 972878685320454280) (lf 8855121781696298680336) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341883) (lf 7379517376979811090472) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 909815644944941070) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 7305658328797149446158) (lf 3227943) (lf 3227943))) (node (node (lf 1324087980348203014) (lf 8043483061248158040088) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 119310502125705) (lf 819750798149206062) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925323) (lf 141298385092646) (lf 1925323) (lf 1925323)) (node (lf 3473761) (lf 1071938082557460500) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2885804043) (lf 819744752848519196) (lf 9002956957358282653738) (lf 2885804043)) (node (lf 7010555477762724118670) (lf 8043681219631762702360) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432081) (lf 9150539933640156676168) (lf 14027432081) (lf 14027432081)) (node (lf 135805995245751) (lf 6272523563778688778248) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1220755) (lf 918834390481076278) (lf 1220755) (lf 1220755)) (node (lf 3825639449) (lf 6862945487022662680606) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 10805641224) (lf 8120901705) (lf 8120901705)) (node (lf 3260675) (lf 666609717644263436) (lf 3260675) (lf 3260675))) (node (node (lf 119859250970770) (lf 6715326490739862650896) (lf 119859250970770) (lf 119859250970770)) (node (lf 499761) (lf 7822320299542938452008) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 765700457271476244) (lf 14966972575) (lf 14966972575)) (node (lf 3424565) (lf 130851414065166) (lf 3424565) (lf 3424565))) (node (node (lf 57727112224777) (lf 9150296712871999160344) (lf 57727112224777) (lf 57727112224777)) (node (lf 128657491869899) (lf 8855419035764380090414) (lf 128657491869899) (lf 128657491869899)) (node (lf 131957100478636) (lf 141298653528106) (lf 131957100478636) (lf 131957100478636)) (node (lf 3277175) (lf 7453250307880231714852) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1161938600137375748) (lf 3441023) (lf 945846088681275428) (lf 1161938600137375748)) (node (lf 1342104577880973322) (lf 7527046284777389129752) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 61028197556295) (lf 1080962875072053300) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323012656) (lf 16778535034) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 112161729937549) (lf 774711505823563816) (lf 134154512400466) (lf 112161729937549)) (node (lf 16174686383) (lf 1080947481909264408) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970819895442) (lf 9150548944137946316878) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1153058410180837560) (lf 738665112659066888) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 954848893111279762) (lf 963883580894396494) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16845889723) (lf 7600959365160463040542) (lf 16845889723) (lf 16845889723)) (node (lf 122610245066955) (lf 738678858970333196) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 108861046964236) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 7527091316375616405520) (lf 14966841503) (lf 14966841503)) (node (lf 14228750536) (lf 9150666016837537234984) (lf 14228750536) (lf 14228750536)) (node (lf 1925351) (lf 11006148641) (lf 1925351) (lf 1925351)) (node (lf 3457353) (lf 8781388850795878055956) (lf 3457353) (lf 3457353)))) (node (node (node (lf 319495) (lf 954852740864573456) (lf 134151559610406) (lf 319495)) (node (lf 95119232770189) (lf 9297942723055982067736) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439694991) (lf 963870384271835190) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131061) (lf 141300801011786) (lf 8121131061) (lf 8121131061))) (node (node (lf 96217938927759) (lf 810742501865848876) (lf 9076870049835984470086) (lf 96217938927759)) (node (lf 134702859460773) (lf 7895963154052764991516) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443482325) (lf 981902374967394390) (lf 16443482325) (lf 16443482325)) (node (lf 68727329235005) (lf 9127657480) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10256777044238889271302) (lf 1135043456478969976) (lf 10256777044238889271302) (lf 10256777044238889271302)) (node (lf 12685107357) (lf 7600842277067709333544) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 1157560353560641548) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 6272559595874242691086) (lf 3375389) (lf 3375389))) (node (node (lf 3020234789) (lf 1134986279391297552) (lf 3020234789) (lf 3020234789)) (node (lf 126458200129735) (lf 963864886713696300) (lf 126458200129735) (lf 126458200129735)) (node (lf 8121098345) (lf 1157562554194542628) (lf 8121098345) (lf 8121098345)) (node (lf 3227987) (lf 9932963860) (lf 3227987) (lf 3227987)))) (node (node (node (lf 92919001391241) (lf 927831143637172248) (lf 111062083518506) (lf 92919001391241)) (node (lf 61026049777679) (lf 9150404799263056248856) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 8855364999165921312826) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513849524) (lf 141303619682408) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 82209907429036952849055752) (lf 95668451393582) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 104465954168998) (lf 7600977378459460927516) (lf 104465954168998) (lf 104465954168998)) (node (lf 9076798002144061571270) (lf 141303619682337) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056895) (lf 6272532573176966791180) (lf 1056895) (lf 1056895))) (node (node (lf 14698143901) (lf 6346382602065745772560) (lf 14698143901) (lf 14698143901)) (node (lf 4228243487) (lf 8043600163634562908200) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 1071934784021995534) (lf 8523604059) (lf 8523604059)) (node (lf 3457321) (lf 9002758783581515202574) (lf 3457321) (lf 3457321))) (node (node (lf 127005875364007) (lf 6346391613663047041048) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 8855337970971087274030) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 1157559255793827878) (lf 16040943787) (lf 16040943787)) (node (lf 3211631) (lf 9076897043945958047764) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1155085) (lf 963859940924637212) (lf 9076870034442821681194) (lf 1155085)) (node (lf 8781505959783715618958) (lf 7600977376260437671960) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855378520966094717072) (lf 963880279876485192) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9150697582724241866934) (lf 9076428662987640897544) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944596496389) (lf 981884785264377910) (lf 15944596496389) (lf 15944596496389)) (node (lf 8120639513) (lf 7895963155152276619294) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 909815644542287880) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 6125057699778824273932) (lf 3350935) (lf 3350935))) (node (node (lf 10478020867438799912972) (lf 7895918111459421437968) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564857) (lf 9298059825442386935848) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 891801246838079508) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375425) (lf 9076689875064563744782) (lf 3375425) (lf 3375425))) (node (node (lf 97318121824421) (lf 6420223625954293252120) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432139) (lf 9298239972726016966702) (lf 14027432139) (lf 14027432139)) (node (lf 69826572574799) (lf 1157560355573907498) (lf 69826572574799) (lf 69826572574799)) (node (lf 3449251) (lf 9076563786369625047076) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1409359877) (lf 734170311808974864) (lf 1125990074984235044) (lf 1409359877)) (node (lf 129205167055019) (lf 8855211858086892765208) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197523471) (lf 7822320307239519846454) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194289) (lf 945864784204152902) (lf 16175194289) (lf 16175194289))) (node (node (lf 17043571204107) (lf 837761900606865448) (lf 16509747304) (lf 17043571204107)) (node (lf 11879653521) (lf 6346391615862070296604) (lf 11879653521) (lf 11879653521)) (node (lf 12544200349672429731860) (lf 9298140911126400680014) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 68727731871803) (lf 9224110701968642834440) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 2080579603) (lf 113260637438030) (lf 2080579603) (lf 2080579603)) (node (lf 4094124085) (lf 8043735266125826129950) (lf 4094124085) (lf 4094124085)) (node (lf 16846151899) (lf 1157518572118163468) (lf 16846151899) (lf 16846151899)) (node (lf 3440913) (lf 130851279847436) (lf 3440913) (lf 3440913))) (node (node (lf 270365) (lf 7600959357463881646096) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 7527055302971760164908) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 891802896977936420) (lf 1925283) (lf 1925283)) (node (lf 3244363) (lf 91269397528596) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13745036271621) (lf 1134996725959720976) (lf 891803992664358950) (lf 13745036271621)) (node (lf 12684992677) (lf 7600869289869380583448) (lf 12684992677) (lf 12684992677)) (node (lf 131405532684431) (lf 1080963974583681078) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028083) (lf 1107996569813041226) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95668115996815) (lf 954857689941966892) (lf 9076743951245441122378) (lf 95668115996815)) (node (lf 1098981675520925844) (lf 7379472334386467536924) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1761367) (lf 1135024762298269782) (lf 1761367) (lf 1761367)) (node (lf 14020102025498824769596) (lf 137448081276936) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 3825410069) (lf 5829855753602429288464) (lf 3825410069) (lf 3825410069)) (node (lf 16980091061) (lf 6715425583125804515368) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 1157506477624295438) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 8781316789903305113614) (lf 3490077) (lf 3490077))) (node (node (lf 99517413531813) (lf 6420169582758764707864) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964745) (lf 9150395804158429397038) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032745) (lf 17248337958) (lf 8121032745) (lf 8121032745)) (node (lf 3391829) (lf 137448886583316) (lf 3391829) (lf 3391829)))) (node (node (node (lf 92369178460297) (lf 1116982327987077144) (lf 134151828045866) (lf 92369178460297)) (node (lf 131403519221903) (lf 7600896311467144855576) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436416017) (lf 9150566947541339553850) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 1108016361022341230) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674566190327676371080) (lf 927840490224205876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974287311014) (lf 963856090620674076) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101254) (lf 1157503178686709768) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2105597) (lf 8781289767206029213708) (lf 2105597) (lf 2105597))) (node (node (lf 12550660243) (lf 7526974222785304559632) (lf 12550660243) (lf 12550660243)) (node (lf 12819325103) (lf 7600896320263237877800) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 1107974028549603342) (lf 8523604047) (lf 8523604047)) (node (lf 3309867) (lf 7748398200965493506062) (lf 3309867) (lf 3309867))) (node (node (lf 1035927981531652258) (lf 6862900447727854010392) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1486237360290619402) (lf 7896134300734210031662) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16980517099) (lf 11409825834) (lf 16980517099) (lf 16980517099)) (node (lf 3408241) (lf 7305658340891777351716) (lf 3408241) (lf 3408241)))) (node (node (node (lf 24740957921293) (lf 810737553727979550) (lf 130855172161606) (lf 24740957921293)) (node (lf 3288719401) (lf 7896134288639582126104) (lf 3288719401) (lf 3288719401)) (node (lf 12470404365078758055954) (lf 981894678385999944) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 66528306077785) (lf 639585920856735752) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46732801155093) (lf 100066497904694) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622839) (lf 7600833264370896437278) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 88519813693448) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 9076536751577721241612) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736230924) (lf 6420241635954756255760) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548473) (lf 7896134297435675148328) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 945844442366623764) (lf 2105567) (lf 2105567)) (node (lf 3506497) (lf 945833994053369870) (lf 3506497) (lf 3506497))) (node (node (lf 101716168319113) (lf 7379454317788934766616) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738507) (lf 1135002772065714222) (lf 14832738507) (lf 14832738507)) (node (lf 1648379043718479918) (lf 13557309514) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3219847) (lf 115459727441956) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 2483200005) (lf 774708755769425936) (lf 93469628776486) (lf 2483200005)) (node (lf 1053944579064422562) (lf 6862972505321892069400) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912858300559) (lf 918834387998048310) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 1071965573770756166) (lf 16443662547) (lf 16443662547))) (node (node (lf 43433863553039) (lf 954855490918711336) (lf 137454926381166) (lf 43433863553039)) (node (lf 1482805) (lf 7600770212876601507868) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 1080977168723214414) (lf 119311307530389) (lf 119311307530389)) (node (lf 139105067032763) (lf 8781397851398063046664) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 5838921753) (lf 981902377450422358) (lf 5838921753) (lf 5838921753)) (node (lf 4094074925) (lf 1080950780444147742) (lf 4094074925) (lf 4094074925)) (node (lf 16846119115) (lf 909815644810723340) (lf 16846119115) (lf 16846119115)) (node (lf 3178773) (lf 9076689873965052117004) (lf 3178773) (lf 3178773))) (node (node (lf 1319069) (lf 9150503874056812068880) (lf 1319069) (lf 1319069)) (node (lf 1468216364308684806) (lf 7822320301741961707564) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 860197) (lf 90170758856740) (lf 860197) (lf 860197)) (node (lf 3391821) (lf 93468420816916) (lf 3391821) (lf 3391821)))) (node (node (node (lf 22541666230281) (lf 756694357796782104) (lf 945847188192903206) (lf 22541666230281)) (node (lf 26941189349391) (lf 810731504266543128) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781587041621250719886) (lf 7896107285733515526202) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 134706483601589) (lf 115459526295634) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 113261375897743) (lf 819750800632234030) (lf 9076897078030818508882) (lf 113261375897743)) (node (lf 1499191) (lf 7527055294175667142684) (lf 1499191) (lf 1499191)) (node (lf 5839151175) (lf 1117012562812010586) (lf 5839151175) (lf 5839151175)) (node (lf 16980598973) (lf 909801898499457032) (lf 16980598973) (lf 16980598973))) (node (node (lf 119309428007049) (lf 7526956208386795044880) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564735) (lf 7896017203845363302440) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 765700456868823054) (lf 14832853149) (lf 14832853149)) (node (lf 3473695) (lf 738668411193950222) (lf 3473695) (lf 3473695))) (node (node (lf 1368103) (lf 7379400274593406222360) (lf 1368103) (lf 1368103)) (node (lf 12101532535098593320968) (lf 7822239238048180518958) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 62129453998121) (lf 1157536166049300518) (lf 62129453998121) (lf 62129453998121)) (node (lf 3318163) (lf 9002920916466635718676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652559497) (lf 756694358065217564) (lf 9002902914162754109482) (lf 900812294652559497)) (node (lf 131403384971407) (lf 837753102030815256) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948559) (lf 918844283602698312) (lf 16174948559) (lf 16174948559)) (node (lf 1684412239320891446) (lf 1157562559563251828) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1204243) (lf 1135006073083625524) (lf 1204243) (lf 1204243)) (node (lf 3825655849) (lf 6346436652957855711262) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 747686057956655112) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 6272559594774731063308) (lf 3195139) (lf 3195139))) (node (node (lf 102265185861778) (lf 702640715162943504) (lf 102265185861778) (lf 102265185861778)) (node (lf 12819226783) (lf 9297996775047603634216) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 738678859507204116) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 108861181181966) (lf 3457325) (lf 3457325))) (node (node (lf 57727112241189) (lf 7822131139562495524888) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398221003) (lf 9298086850338686091310) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16174915757) (lf 909820594022334506) (lf 16174915757) (lf 16174915757)) (node (lf 3506545) (lf 9002758795676143108132) (lf 3506545) (lf 3506545)))) (node (node (node (lf 42334217805837) (lf 918823944785068062) (lf 115462277578826) (lf 42334217805837)) (node (lf 3288702993) (lf 927825094578389016) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 1117002667207360584) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955257345633878072) (lf 6272559592575707807752) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 83418980840614172431630340) (lf 102265521160250) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416524441) (lf 6715425577628246376478) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 1098966828892192776) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 7453232280287582666764) (lf 3211529) (lf 3211529))) (node (node (lf 14832345229) (lf 7895981161854204739600) (lf 14832345229) (lf 14832345229)) (node (lf 1515697) (lf 7896161319033439420456) (lf 1515697) (lf 1515697)) (node (lf 2105565) (lf 1071945231933227028) (lf 2105565) (lf 2105565)) (node (lf 3211591) (lf 1107963581578412046) (lf 3211591) (lf 3211591))) (node (node (lf 828755251310133384) (lf 7895963151853741735960) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027432077) (lf 7896107282434980642868) (lf 14027432077) (lf 14027432077)) (node (lf 131407143362735) (lf 1319016) (lf 131407143362735) (lf 131407143362735)) (node (lf 3416479) (lf 135250937036836) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 909817291662245924) (lf 90119)) (node (lf 10994520702001000833034) (lf 756688308737998872) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535523139655) (lf 927840487741177908) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080995317645164718) (lf 17248977012) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552966797) (lf 1116982328389730334) (lf 137452510462026) (lf 112711552966797)) (node (lf 11879702701) (lf 8855419023669752184856) (lf 11879702701) (lf 11879702701)) (node (lf 133605361377491) (lf 1135019264740130892) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315284696) (lf 90169080578056) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 117110136316053) (lf 109962102554696) (lf 117110136316053) (lf 117110136316053)) (node (lf 67624193450027) (lf 9150404802561591132190) (lf 67624193450027) (lf 67624193450027)) (node (lf 12765696389844770185290) (lf 725160913262510092) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3244301) (lf 7453250294686092181516) (lf 3244301) (lf 3244301))) (node (node (lf 10551960982613844549646) (lf 7600842263873569800208) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105505) (lf 8855419032465845207080) (lf 2105505) (lf 2105505)) (node (lf 2105553) (lf 1157560354097512468) (lf 2105553) (lf 2105553)) (node (lf 3375433) (lf 90169885884436) (lf 3375433) (lf 3375433)))) (node (node (node (lf 122887) (lf 900809545336029200) (lf 115459861659686) (lf 122887)) (node (lf 11068316686594672459788) (lf 7895990173451506008088) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 131405532717255) (lf 8043744286519220420662) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389599349) (lf 945866983227408458) (lf 8389599349) (lf 8389599349))) (node (node (lf 81605370651179753903570950) (lf 1134999476013858856) (lf 1071965570348154950) (lf 81605370651179753903570950)) (node (lf 101716973625493) (lf 6715371533333206204444) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443449557) (lf 1117009264277127252) (lf 16443449557) (lf 16443449557)) (node (lf 9298289549712696230074) (lf 108860778528776) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921735) (lf 119857707204698) (lf 5838921735) (lf 5838921735)) (node (lf 8389107741) (lf 6641611585233067819048) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 141296640262156) (lf 8389369947) (lf 8389369947)) (node (lf 3424537) (lf 1107962482066784268) (lf 3424537) (lf 3424537))) (node (node (lf 1400995) (lf 963849493550907408) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 8855364991469339918380) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1157559255659610148) (lf 16577781959) (lf 16577781959)) (node (lf 3539279) (lf 108861583835156) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79791760533807327459983364) (lf 837759151089598488) (lf 1125991174495862822) (lf 79791760533807327459983364)) (node (lf 34637770743823) (lf 7822239225953552613400) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436465229) (lf 918836587021303866) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982863572) (lf 1157560358258262098) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 44531361882121) (lf 963865988708352046) (lf 44531361882121) (lf 44531361882121)) (node (lf 7986405415) (lf 7379535384781250838556) (lf 7986405415) (lf 7986405415)) (node (lf 135804653068499) (lf 88520082333708) (lf 135804653068499) (lf 135804653068499)) (node (lf 115457138711704186097745982) (lf 1098953083654569992) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7969822190145161560200) (lf 684626316653428752) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228309039) (lf 7600878305864728363048) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1157536164438687758) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 7453232281387094294542) (lf 3260711) (lf 3260711))) (node (node (lf 100617059377319) (lf 8855139800492854706200) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399305) (lf 837765196658720814) (lf 14027399305) (lf 14027399305)) (node (lf 1925291) (lf 1071947978161569825) (lf 1925291) (lf 1925291)) (node (lf 3490145) (lf 1098959680724336660) (lf 3490145) (lf 3490145)))) (node (node (node (lf 5033287691) (lf 918823944650850332) (lf 1071950177185366058) (lf 5033287691)) (node (lf 8781505959783715651750) (lf 9150485864056349065240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948553) (lf 8043744296414825070664) (lf 16174948553) (lf 16174948553)) (node (lf 1117028513516142806) (lf 76974940848136) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 14161191059) (lf 927841589735833654) (lf 14161191059) (lf 14161191059)) (node (lf 8120639541) (lf 7379454321087469649950) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 17248092168) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 8781316788803793485836) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 7379409277394614468624) (lf 1286173) (lf 1286173)) (node (lf 466993) (lf 7896107275837910876200) (lf 466993) (lf 466993)) (node (lf 761945) (lf 1157518572655034388) (lf 761945) (lf 761945)) (node (lf 3424567) (lf 134149948997646) (lf 3424567) (lf 3424567))) (node (node (lf 57727649128457) (lf 9297870665461944008728) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 9150566940944269787182) (lf 1679437) (lf 1679437)) (node (lf 138554170245292) (lf 1071950180607967274) (lf 138554170245292) (lf 138554170245292)) (node (lf 3309943) (lf 765702103586127908) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 9002956954059747770404) (lf 1335443)) (node (lf 102816082665643) (lf 7600833261072361553944) (lf 102816082665643) (lf 102816082665643)) (node (lf 43435743043599) (lf 1135006070600597556) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991730552880) (lf 17249026170) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 112161730035853) (lf 783718705078321192) (lf 135254024044626) (lf 112161730035853)) (node (lf 11879686313) (lf 1116976278928293912) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970954113170) (lf 9298122896727891165262) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2056315) (lf 8781388844198808289288) (lf 2056315) (lf 2056315))) (node (node (lf 954862087250813074) (lf 1080977171206242382) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16845856939) (lf 7600977379558972555294) (lf 16845856939) (lf 16845856939)) (node (lf 14967070931) (lf 1157515273583230988) (lf 14967070931) (lf 14967070931)) (node (lf 3293455) (lf 111060070252556) (lf 3293455) (lf 3293455))) (node (node (lf 999903581619609742) (lf 7896026197850478526480) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1671368) (lf 1080956278002286632) (lf 1671368) (lf 1671368)) (node (lf 1990887) (lf 11007172644) (lf 1990887) (lf 1990887)) (node (lf 3490121) (lf 9002749779680795328532) (lf 3490121) (lf 3490121)))) (node (node (node (lf 581639) (lf 963859940119330832) (lf 135251071254566) (lf 581639)) (node (lf 11611234469) (lf 783709906502271000) (lf 11611234469) (lf 11611234469)) (node (lf 131405532717199) (lf 8855419040162426601526) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528305913909) (lf 1071967772794011722) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113810124972175) (lf 819749701120606252) (lf 9076897071433748742214) (lf 113810124972175)) (node (lf 134702322458773) (lf 9150341751067296202780) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832803989) (lf 9150666042126304673878) (lf 14832803989) (lf 14832803989)) (node (lf 14020102025499227619388) (lf 130851011411976) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10256777044239291924486) (lf 136350381621368) (lf 10256777044239291924486) (lf 10256777044239291924486)) (node (lf 16980091067) (lf 7895990182247599030312) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 1125988426924900364) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 81373390077966) (lf 3391773) (lf 3391773))) (node (node (lf 3557105701) (lf 5829873772398985314328) (lf 3557105701) (lf 3557105701)) (node (lf 126458200178887) (lf 1080958477025542188) (lf 126458200178887) (lf 126458200178887)) (node (lf 7584161865) (lf 765703206922960934) (lf 7584161865) (lf 7584161865)) (node (lf 3277139) (lf 130851816718356) (lf 3277139) (lf 3277139)))) (node (node (node (lf 110511187435657) (lf 954852741401444376) (lf 115460130095146) (lf 110511187435657)) (node (lf 91277957943850287122169870) (lf 9297978751853001097240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448841) (lf 9298086856935755857978) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982617780) (lf 141303753916520) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 79724190736521) (lf 819754099167117364) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287311014) (lf 918820094346887196) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999917878962176198) (lf 725156514947497992) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1056893) (lf 78074720927756) (lf 1056893) (lf 1056893))) (node (node (lf 12550643859) (lf 6420169578360718196752) (lf 12550643859) (lf 12550643859)) (node (lf 8523341871) (lf 9150404808059149271080) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 1071945231530573838) (lf 6376087583) (lf 6376087583)) (node (lf 3522857) (lf 9076545759876487626766) (lf 3522857) (lf 3522857))) (node (node (lf 819750800968704162) (lf 6420178589958019465240) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1486237360290627659) (lf 9298059828740921819182) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846250187) (lf 1157560355305472038) (lf 16846250187) (lf 16846250187)) (node (lf 3285391) (lf 9224470996535902896148) (lf 3285391) (lf 3285391)))) (node (node (node (lf 15944059559947) (lf 756694358199435294) (lf 111063962566726) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 7896125281440327368728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 8855419050058031251528) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 6051171642093026263048) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 29139004497941) (lf 1080963977066709046) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 8043537107742221467678) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 1157536164036034568) (lf 16711885015) (lf 16711885015)) (node (lf 3416479) (lf 90169349013516) (lf 3416479) (lf 3416479))) (node (node (lf 10478164982626875768844) (lf 8043492064049366286352) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564849) (lf 900812292907139112) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 1157533965818052628) (lf 1827037) (lf 1827037)) (node (lf 3408193) (lf 7748542316153569624078) (lf 3408193) (lf 3408193))) (node (node (lf 101716168335525) (lf 6641584554839210524696) (lf 101716168335525) (lf 101716168335525)) (node (lf 14832738507) (lf 1080959576537169966) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574767) (lf 1157562554597195818) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473785) (lf 9224137738959569895460) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 2483101701) (lf 734172510832263184) (lf 9076870031144286797860) (lf 2483101701)) (node (lf 837765199746654370) (lf 774702707247513624) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 100949364644900102929465358) (lf 7896107283534492270646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731607728) (lf 1157540566243360838) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 25839664226311) (lf 900812295390167080) (lf 16778215528) (lf 25839664226311)) (node (lf 16174686377) (lf 6420178592157042720796) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230484) (lf 981897976920883278) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69827243499579) (lf 91268592222216) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 3691241497) (lf 963886879429279828) (lf 3691241497) (lf 3691241497)) (node (lf 4094124077) (lf 8043744273325080887326) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855819) (lf 10805673996) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457297) (lf 134149814779916) (lf 3457297) (lf 3457297))) (node (node (lf 270361) (lf 900799098767605776) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 783720901618548780) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 1157533966891794468) (lf 1990819) (lf 1990819)) (node (lf 3260747) (lf 7453232284685629177876) (lf 3260747) (lf 3260747)))) (node (node (node (lf 22541129293829) (lf 89619862372368) (lf 9002902911963730853926) (lf 22541129293829)) (node (lf 11611185293) (lf 7896017195049270280216) (lf 11611185293) (lf 11611185293)) (node (lf 131406606491791) (lf 1116992771602710582) (lf 131406606491791) (lf 131406606491791)) (node (lf 136905641320661) (lf 1157560357721391178) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113260302041231) (lf 963864889196724268) (lf 9076870052035007725642) (lf 113260302041231)) (node (lf 1098979476296204436) (lf 7600833263271384809500) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973401683) (lf 9298239996915272777818) (lf 5973401683) (lf 5973401683)) (node (lf 16980599029) (lf 891787499989942280) (lf 16980599029) (lf 16980599029))) (node (node (lf 5972893717) (lf 6198790635077291409424) (lf 5972893717) (lf 5972893717)) (node (lf 12684992669) (lf 7379508369780556333096) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 738668412871671822) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 6125057700878335901710) (lf 3359007) (lf 3359007))) (node (node (lf 94569275629730) (lf 6641530511643681980440) (lf 94569275629730) (lf 94569275629730)) (node (lf 57729259986953) (lf 9297969756748374245422) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047028777) (lf 891803996489564198) (lf 7047028777) (lf 7047028777)) (node (lf 3424597) (lf 9002902902068126203924) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109961364504713) (lf 1134996726496591896) (lf 135251339690026) (lf 109961364504713)) (node (lf 96218744414351) (lf 7896044216647034552344) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965201) (lf 9298239979323086733370) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 1157560360137310318) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252850316) (lf 954862087988478004) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135252682399910) (lf 1080949680932519964) (lf 135252682399910) (lf 135252682399910)) (node (lf 1108007568553951430) (lf 725160912994074632) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105593) (lf 9076437672385918910476) (lf 2105593) (lf 2105593))) (node (node (lf 14698143891) (lf 7600761199080276983824) (lf 14698143891) (lf 14698143891)) (node (lf 12819325087) (lf 7822257249148155150376) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 1157560353694859278) (lf 6375989279) (lf 6375989279)) (node (lf 3326251) (lf 8781415869095107444750) (lf 3326251) (lf 3326251))) (node (node (lf 1384489) (lf 7379409281792660979736) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 8043708253324154880046) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772262573) (lf 17248370730) (lf 15772262573) (lf 15772262573)) (node (lf 3441009) (lf 7453232293481722200100) (lf 3441009) (lf 3441009)))) (node (node (node (lf 42333143965709) (lf 819744752982736926) (lf 134153707094086) (lf 42333143965709)) (node (lf 3288719377) (lf 8043708241229526974488) (lf 3288719377) (lf 3288719377)) (node (lf 1522263958689046546) (lf 9298239987019668127816) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 113643749955258445950943288) (lf 8781289765007005958152) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46732801187861) (lf 927843788759089210) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622761) (lf 7379481342685233922078) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 141296371826696) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 9224110704167666089996) (lf 3547567) (lf 3547567))) (node (node (lf 10537312397) (lf 6715389541134645952528) (lf 10537312397) (lf 10537312397)) (node (lf 1548465) (lf 8855364989270316662824) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 1157540562887917588) (lf 1826977) (lf 1826977)) (node (lf 3522881) (lf 9002956941965119864846) (lf 3522881) (lf 3522881))) (node (node (lf 6789194545579406164104) (lf 7527028270378879615000) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980237) (lf 7896026217641687826484) (lf 13758980237) (lf 13758980237)) (node (lf 1648386740299874350) (lf 17248632906) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3244411) (lf 11006705700) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 1006706695) (lf 783715955024183312) (lf 7453250308979743342630) (lf 1006706695)) (node (lf 1417261) (lf 7379481339386699038744) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 7896134305132256542774) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846348531) (lf 1157555959406379078) (lf 16846348531) (lf 16846348531))) (node (node (lf 43432789794827) (lf 963862690173468712) (lf 135256305746036) (lf 43432789794827)) (node (lf 64324987297813) (lf 7895918118056491204636) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832804051) (lf 1117005965742243918) (lf 14832804051) (lf 14832804051)) (node (lf 138005018534075) (lf 9076545756577952743432) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 3691241491) (lf 1080981569252753494) (lf 3691241491) (lf 3691241491)) (node (lf 4094074909) (lf 1116979577463177246) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029675210) (lf 1157536164304470028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 909804097522712588) (lf 3211543) (lf 3211543))) (node (node (lf 1319065) (lf 918813497277120528) (lf 1319065) (lf 1319065)) (node (lf 1468220762355195910) (lf 7896107278036934131756) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 958501) (lf 90168611373092) (lf 958501) (lf 958501)) (node (lf 3457357) (lf 7453250299084138692628) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852274697) (lf 774708756306296856) (lf 9076743931454231822374) (lf 40133852274697)) (node (lf 61026184060971) (lf 6863008534118911098904) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297806) (lf 8043681238323460374586) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028053) (lf 141301337882706) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1187857) (lf 837765199141748782) (lf 9224480037820018114642) (lf 1187857)) (node (lf 3825655847) (lf 7600842270470639566876) (lf 3825655847) (lf 3825655847)) (node (lf 7986667603) (lf 1135026961321525338) (lf 7986667603) (lf 7986667603)) (node (lf 9445872513900345000124) (lf 9002920909869565952008) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 828750302635262088) (lf 7600743184681767469072) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4228341815) (lf 8043591156435308150824) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 10805690382) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 8781388847497343172622) (lf 3490079) (lf 3490079))) (node (node (lf 30239724216359) (lf 7526974227183351070744) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 7896026214343152943150) (lf 14027399367) (lf 14027399367)) (node (lf 66527500509225) (lf 945847192018108454) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375457) (lf 945837292588253204) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1006739467) (lf 774708756574732316) (lf 909820590197129258) (lf 1006739467)) (node (lf 105015105872015) (lf 7600959361861928157208) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448465) (lf 8855365006862502707272) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537855774774) (lf 1157562559697469558) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 172051) (lf 98966986276916) (lf 172051) (lf 172051)) (node (lf 3825655833) (lf 6420223629252828135454) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 1157516372826439688) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 81373255860236) (lf 3219847) (lf 3219847))) (node (node (lf 119857371906194) (lf 6198817656675055681552) (lf 119857371906194) (lf 119857371906194)) (node (lf 516157) (lf 837761898123837480) (lf 516157) (lf 516157)) (node (lf 14967070879) (lf 1157515274120101908) (lf 14967070879) (lf 14967070879)) (node (lf 3506477) (lf 111060204470286) (lf 3506477) (lf 3506477))) (node (node (lf 26940786663433) (lf 7895918115857467949080) (lf 26940786663433) (lf 26940786663433)) (node (lf 119860593524939) (lf 927837189206294574) (lf 119860593524939) (lf 119860593524939)) (node (lf 16980222125) (lf 1157536166317735978) (lf 16980222125) (lf 16980222125)) (node (lf 3539313) (lf 9076545771971115532324) (lf 3539313) (lf 3539313)))) (node (node (node (lf 81000834017446539126980612) (lf 927831144039825438) (lf 13556842570) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 7896161310237346398232) (lf 7583703085) (lf 7583703085)) (node (lf 133605092925651) (lf 1135017065716875336) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775554777) (lf 81372987424776) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 117108257235091) (lf 927851485340483656) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622825) (lf 7600869293167915466782) (lf 16711622825) (lf 16711622825)) (node (lf 9150562459341049888920) (lf 1157559253780561928) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3227913) (lf 747674510937079820) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615890572) (lf 9150359758868735950864) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515681) (lf 8043744278822639026216) (lf 1515681) (lf 1515681)) (node (lf 1810593) (lf 1157555956050935828) (lf 1810593) (lf 1810593)) (node (lf 3227975) (lf 1125977980356329486) (lf 3227975) (lf 3227975))) (node (node (lf 828759099802173576) (lf 8043537104443686584344) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1810637) (lf 8043681235024925491252) (lf 1810637) (lf 1810637)) (node (lf 1080995317913796814) (lf 2105448) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3441021) (lf 137449960325156) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p34799 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9940e48ac9875e0f22558c0930336063c2b1855f0aea15bc2a38199156227bc4d88a0713fe27f418f816d0d9a14a4396872f156a1be437789fb0f721f0425b85050d1e1a5c34889f3140a0cbc559c63f0d7d2ac6049819b031e15942b185750ae615c40cc80bf15462a9c8d48a6b155a2abe3668aa4955b071c1664aa7879245043454aa5948228cc8e38a529547066c0aa8363051e0cac1c44363821602248c381a31db10a860cd8039006e030c062819901260054009801700660d8c16c836d06ea0df41c082f905fa0bcc180818f0a8e15bc2b8855f0ac615940a080e515460a840a58105154a2a9c8e38b4d16962ad45a44aa796b22d6c55a8b56954b2cfc59d8ab516790a8601b8aa30542058a551c6cd0da22e42150c037018603140cc8093002a004c00b8aa315920a840b68ab3155a2a945538aaf09ba0d2c162862b236a189455885eb0d7e0c3c13542a1802a005c39787310dde1bc43b7876506d20a845a1834b16692b26564885d00212c9e37887ea95930c7c59f8b41167a14a426e8ac782de2aee2b6872f0ffa1f02551c19915762a8c560c31f02da1cc4378876505412a8e555809d15452aee593809d16710d8e0cd813f22a613642b884f709f613f4278818f01ca0cf41ab835b06ba0d8c0a6810315762b0456386cd0da231f2563cac70a4647045fe9199182d2b1e5ff919918312b066328bfb182a1b448cc4abb98821b4461d8c3d187e2ad629191c086c70cf41b18b5316d62d1455483190da20b8424ad16502d90d8e088836f067a0d8c55d8ac115962b2456386cd05c208040da8ab5062e08141b482250ede1ff43ac436386de0d8c0b6872f0e621ccc37786f10de61f043db875d040206d45cd852f092a089c5cf8ba10da212da5cdcb9d18762f2c102822486c70dac1b18319064630ec61e8c41173614bc8cb81b50c4a0aca8e5c5210a7a150c4f089dd238315248e051c9871602328e3c33f23310b1636882a50ec61bbc3b787e906d20b1433c51c588c2470e1f9843aa383136c238856d092a46fe3e087b58ffa1ed23e3c6f50f8e15b28dec35513aa0cf41ac89d313d240463669198a00b401425e9010a37715c421d475b8daa1b5c4f389e50a5a0c9431484e1092e089c3db87ed0eb546e68c291b7810e0e4a3d0c337037608023afc531044e0fac3af87c90f4146d616d865923670da489f91b18eda46be40488068e3f1fd438f51ad8d961b5436b89e913ce27941a791ab86420b9c8cdc62b233546a650f809d14bd469e32a86591505466618a82db06d2466415051a5945e027453e51a39436027452251a1834600428cfca19013a28d28cec9b5013a27028cdc2a506d246663b187fd0edd465e36884970f6a1bbc3e087e90ada130433c519589f21a2a8c9c2e7227946462e185e6a31f12c4159518d8e661bcc3ae8226a317003c0dd51898b8617928c3c10b03763b628c2c28f066206d46878d0d0711460e1478331036a08e28b9c31f22e536ae6d58dad071146060cf91530b060e228bfc1b5040145f60ba82a50e621fb43b2517b8c3e16628bcc5d10b3145de0da917586620aca8b9c33f225f44bc15051718b5616628b7c33122db0a3c1c4516b833e04fa8b4c5c30b31459e52a809d14392b9657282fd13a9459639a83690dea1dd28b1c5a504c218226b1cd611ac60e228b0ca0522aa2db28afc19b033e272a6d8cdd71baa0e226d7cdaf1b620e22153c1a3054e07bc0dc515d95ee45544e7510b88f6442c38f515b87ce0f4a8accd651ace0e228abc00321cf0f44873820aa2ab067c27d8144a2a7067c0a24743a2161d0a8a8c7950f59453e886847aa29b174c2cc514b8b9a451a8a4c7e30e1912e62e983e4896f12e425b856ca28f16842cc46df8efa1b7c3c983d0a28b1684338514390121da28a0c5a7075d0fa61e683e88d931b342aa86c8a27f1b34364513d8d9e14d41b481750ede44ee3fe872ea2730da43ec87db0ee51fde3d687e30fed44de1168088a26b439c8755133a1de1d42898c2af037544be3b187650dde1bc43b7873106d215a40ba512d8e8e1c8e3e78722a2571b6436a8ca10bde326a894c587070e0e1404280d6a1f7188487d47838f7a1e0a893c3d5224b439c106512380ca090c106512187920e42887c6d90dae443a3abc785041a1bb63768756a23f1d54374c00d0dcf1ba437350dfa1be0e7288ec74b0742446e37687848e171fd43855119873a07043c187bd0e91445e1d8838ea22b1df436f879307a9444e23d9111a21a0e82887c5bd0b7e32ba886c77d22171fd43d547958fc61e5287fc6d90daa43fa884c3f30725440e36c86d522051c763f9871ca20f16b461a47b18f7a1ec2882c7cf0f5d440e11785e2a203091410450ff87e2178287ec029049a071272bce57081a388a87dc6d707020dcc1668668a1f303d46c150f78fea00b43a181c28e0b1fcc38244a58dae1b542528646a1eb00343ca90f38fc61b82878c0cf017143be86781c0a1db19645f950eb80d20f4a874c657193d439e3aa90e58f7a1e62871c3d521c30e8486fd0d70f25437636b84c90ccd436e36c8be517d217b41ea50d98eaa083286bc7f50ef943563f18752a1a7133c33350d1838a1d44867c7f50e85433620683a0a1971b6412c8600a1930e141b990c7834a069c13250c588a60a0c2de860ea1870e141c081c703f1) (ReplayFast.packedGroup 6 0x3b7a5fec55d18c92d6604980bf02f62bdc60b8363001e03a401980170026005451c8035007244bc60a914106e60dc40458b5902c2157429c8b0d87ae2c325acc0bf06c6024c0bd8af7182e003c0748033002e004c00a8a39006a00e48978c1522820a3c1a9803322ca2d645fe5165806615c45ce514188b60a3c00a80132282342c6838389065605848abc55d183231966328b0ca283116c1478033011644f40b085390aba0f5c21d843f0a3e17241d2828f0b32187c1e082d1173944f61f3821f002a005c182832b187644dc8ac9157227a0e241f98d72a27b0fcc6b8512f813a026c8ae4c6597423106279858a86c72bdc00a8013002e00cc1b14c3d85122e6a60cc5370a720e4a1b1c0bf18320d8a61dcd5f1aba0e2260cc28f1735305e072810a955f0d541ac8aae982b276c04c8a2297f70d541ac8bfb155d2f2e0ff8261087d0b060928a44844b0a24191816d0e5a1cbc39986f90dde1bcc403876f0eba0894101826504d6071c2f58a4114d61b3489f82c106d12c3622d8bcb0b15286e4e9809914352bde0198a5da2a628f627d876989ee0e42150c2a1013a026c57b42a1961a02645e4417b807200d401b80c3018a066404980150026005c019819b054205ec16c836d031e151c2af85630aca1da40a58149147a27d450389ff13fa27cc36683450d2e297417a82ef140627bc329831516771b14559d1b106d1297650386cd13fa2ad44fd8697068a27c432c91c70d8a27bc40382fb0df2280c3df84dd071615b429289f6947b0df41b6809305ee0bc417f8a3b147a431c0084a3d8332467c8d191c722cd1da6049819b06da063c2b1855f0ade151c1c0837503321da44d88a0713fe27f43668529156a05bc4fd872d0e5e1be437787b90f8215b425b84dd0a0a280c3478691156628123b4c09303360db40c785650ac6157c2b9857105b2066405f82f705e21da451e8849155e05540084a3d85e20bfc3358a3b05ee0df41b68c1501ca055451c8a3d14ba469c5248653149929767c88eeb045a2cea51eca3d14ba471c5284c1585ee0df41b6816306c6083c55182648ed306648d2919d233e468c18f834b225d05ee1508035006e1da40bd883d029200420bdc17b00660dbc3b4814917370044553c1a3034a07da4ddc9bb1f223bac0da808c937704241c9476982f60d741ad835706e60cf4150819b007200d401b80c30332005400989bb13ea26c450389f313e227b43668319013a05b44fc872d0e5e159422d86f90dde1da43b7836905c2280c18484f90d2e1a4c2c589ff0a7628124ddc17b06ba0d6c1ab837306de0dac19e82a1033600e401a80c30332024c00a801300662a9c5fd8b9b0aca26ea5cdc35d06b60d5c1b9836f067a2e6a5fdc9bd14d6294c52086cd063205b4396872f0df21bbc3b4876f06d20b8453383090d1e1a5c3498a6514d2190429d86be937702fc00a801313762fec07283c117fa3b7a4ddc45b1376162a5cfc6190cd126ee05f80150026005c0198b9f1376058c29b810c9737066405f91a3235246948b3919d0d9a0c640b6872f0dde1dbc1b482e1173608040da808909f21a341578ede973729e404e8a2a954f05ec1ae835b06ae0dcc1b782a1007200d40618199012600540098017154e2abc2b28b9a955f2abc5354b9b8336116c5cd8bfb02ae0f0421d84410b962ffe1f883e297fb47140454bfb89e6116c0b18ba117970f0421d4ba187ae0e4a5cdc45b017e005400980170066162c5cd8b9f801e2e7622d8b5907912e6e08589ba96b30e940ea81fe9377058c29c808b13752a9e0cc91a322ce46748cf89b785b645ca0bdc2a1033600e401a8037018603140cc80bf0126005400980170066063c2b785710ae615d42af85630aca26dc0a4814b02f60ccc1c48aa713ea281c4ff89fd13f21b3455a809d13f627b40848287168347240bf4aa786660e2414491a916822a9a5abc40101192a9e14491a50666468c52d91a7154e05dc78c866b8cd6163c3374aa7a3420ac20bdc17b107a00420bdc17b0d9a28ec5538a6a82f706640bd8289233e459c8e391a316830b34551c1a5002105ee1c4817b02f226ee8d08ed8936f024c0cd818f0ac6157c2ba856f0a8e0a8401a8037018a066400a8013136e26ec4d88a0713fe27f43668529156a05bc4fd872d0e5e1be437787b90f8215b425b84dd0a0a280c34786970d22190c4f98a0506521afa4ddc017002600540618035054226dc05f80930336063c2ba916f011215940cc8aa3051246744dd8323231a05b2551c03307122a8c564c0151563004c76f4aa38556080252dc68d07921a2c31c8a598b4e19c2507c61f0ccd26ee504809d141d26de049819b031e158c2af8547054200e401a8037018603140cc80150026005c0198ab1147626dc4f789b1140627fc4fe831f16ad26de01a82a10126066c0c78033002e004c00a80c5018600dc01c8ab11476158c2af85750a8e066405f8aa3168203944dd89b694771b343688a8e9377024c0cd818f0aca158c2b98571054200e401a8033155a0b4416691a90b522b224dbca3922da0c4c4db83391376471c5288a4d1372293c1a29192937726ec52c8a3f14ba296c173834b227928e6044918b1db126de51c89b7146e28ec5abc52902da137455d4b438dee1f2a5a0c0170026005405f82a10126066c0c7857515462cfe2af81629677)) (q (ReplayFast.packedGroup 6 0x293452386d105ce1d8c3178ab50712465c525852b1796290a160ca7516760b023d0c28914321e8422d89c10e422cec0ce8a1d14922a0c36891c714ae0cb41aa83890cd62a1432a8a20943b04945268763143a29443358a2f8ca628866c381771a5928760ce838906aa294451f86531556292c3b7c53d22cd1d8e17386d106260cec1b48a4f0ede18ac377876305491e861448aa7033a2cec52282db143a1e8453c86d1238e295419683890daa28bc53d4a1d86aa29f48088a54943328d43908a09946e049459d8a309383116c1448aa70dae1a343d089c10d160f2430c835914b1149e04c819d0332024c8978a190a4e13642b885790b0613b427c84f3144e28ac51286d105ce18bc55a9197145214ac5868a208a4f116c04c8185030606642938a2b0da20b9c3908a27024a286c50e8a090daa28b4517c321233528260ce8a090b15287629e854314522ad45124a0985ce1b442ae8a29145e194c5558a1d15520a3c504831d0eb30da43b786ef0eb2089a555c2e70da22aaa390c45b07460f22293c099030a060c0ce819901261b5c34689c10d1618945138651228228a451786cd156a289431f852714590d3e0198017002a03140618035007205ec0b789b5033220ec4e8834f04760a248de8b3b13a61c843d089e48e4305bc0ce817b006a030c0cc8015002e001400180010da20b9c8e38ac113aa02ac196870d07121b8c36a872113ce04ac190862b09ba0b1259dc289038e07fa560c2e70da206748e389d5065a0e2436a86d913d2279c4f1834b0caa0c842f68a0195661b223d0c19d0dae1e841c4434f90760664049912f22ba0d3c27684f909e6277c4f289dd0da22ad44f0854d82a200421a7c9d1235a116c0ce89c113be2b041a789e50da228021a7c68d0d161894328914113d22784366854d069e2ad44ee863f13ce149e19085270d222bde36286b10ff3201c40487f8958320ec560414f829e0042560c45b07920e945ce81d5051e06ec0fe4a019402472c2c54a0185ce1b442a3855d13c227a4329834f14022aa44ea8aab862a1a5c59d4aa9833a0cb41a9838894030d3c17386d1051e0a5c4e689e3063a17bc8d949c188b606742b0858b0a8615141c949bd8962039408749b5833a04fc8aa8495820a0e42112c359155905be0bd8039006a00dc0618199002a004c0b782d9044a12544fa8ae715520be41808183166e27045b5449585b20bdc17e82ff1466275c4de8a0114cd08960b7837d06da0b640bd8035006e030c0cc8093002a004c00b8033044a26d44e5883d136202640c189ed1416125418c831f064627cc4f789eb05de083c132826b0b4a074a505c6cd140d26d61c0837f05b2066404984fb05f20c040a089b50306026c50580e52282057a549c37d06da431a505cb3916f2270455549b595262b04570422582de0e041bf837d06da0b640bd80350186066404980150026005c17b82f105fa0bfc11289b515ee3b640d181ef0376282c1324af7817e2b1e200808a9417083c5fe49b58332286c4da8099068e26bc4e889c113c926d64e789b5143228ac500c18313830c7c36884948457027404d89ce844b05bc17e82f7182d05be0bd8039006a00dc0628199002a004c019822502de27d45738aa922a6061426c84f709fa2d945b5852f0da22b1a0b7c22502f600d401b80c3018a066405f8093002a004c00b803322aa272c41e80990306061404d89ed13f205bc1158d0b1db2341c0dc81b722820cc41438161136f0d541c4422b806645544e589f908b620f4045822b13de26dc1b8837306aa0d640b089f10aba14e4092858b09da27f24dbc08906620a1c0458015002e44f461d8a3902c2057489b853907ae03a413582b50a3e17f42fd83638c361662115c9b1002a004c00b831f02da1cb437c880704560d541ac89f3136e27c2115c089050e022c4fc89b1002a004c00b913d02c227cc0ae855d0a720f5c4db80e9087e27c428f85f905a21a3c5008a070ca21b4c362416fa2aa26c4072810d071627dc299816f0e661bcc3cf83ea844b05ec01c80350186066405f8093002a004c00b8af706c6275c4de80990306061450f915718ca342c6848ed91a0e08941b58bfa844b0a2411289c10712282c115832b04ca071c5524c65802a005c0448c6522da2aba632c9bd002a004c00b8b5918ca2ab45198a53136e29028abc8491593039400849c1844a4614505436386c6270405f915722da2b228b7c77d073d45b61b58089036a0ac28b3c55d0b15455e1b180171382004c00a80bf16b2455a8b2c4f3096544be8978c1496b30a3c5ac515781123b7a8a0c45b22ad3106279839296b306d41988c3a93832bdc0bd8039006a00cc5ac89c09737156c2c54b598066039461e49c1a25e305407289c1021928e62ba85770711270622d84f301ca057c29b855d17360e0c1c2858a86c72bdc0bd80350186066405f8093002a004c00b8033182e0d8c51c828f16b245941b8837306aa0d640b091410136270422d855d17960e4c60c8c409797157422d83d7179545965ac80170026005405f8af7182e0d8c51c828f02f600d4061819901262ab48b28d0b1a0e0e241958bfd82c2450460c809b1382116c5fe5165851e00cc11b82009383270451a8a55136e29128a0c9af13a627544db89d098cb0a3c00a8017065608dc61d4b598026005457b8c1716b2) (ReplayFast.packedGroup 6 0x295a3adca9305fe0bc417b8a35148a29e436891c7029e29522a6c4f315260bfc17882f7070204945228a31149a116c3b78a4b14a2194c555814f147d149e0498a9305fe0bc417b819913a2274c4f286d1238e053c572431385e20b041158a1b182a0c4c04c8125143e289c18dc4ed0e410c4e16082f114360bfc17b819913a2279436891c715ca20ec0a742c187020df41ba82d9033a066404982f905fa0bcc18082c115260c6c0c2809b0a4e2cdc5a28b6b024a1b445b391c709e22d4c0a0810516ca138431782c5063a0c4c591452786020bcc17e82f907020b640ce84fb028204142a6845b0ede1d6c2938b3d17062df45bf86d109c218bc29188068eb704945a68b3516922d3c29184e10c5e465a2a6ca9306fa0dd416c8b7916722d1c5b986d109c218bc8e382c516aa0c741898b2486372a4c18082f305fa0be41be837505b206745738ae115c62bc427d86d10282471c0828ae515d6138431782c5063a2b74189c20f02ee06e411c42c185822b9c04c8b2a85830b040ce819909f60504082831301322ca40928527165d0c4e22d876f15e22bac57785270da22ad457642c18582026404d8b2c85832b7c04e8ae8827f05bc0bd8039006a00dc06180c5033202fc04980150026005c01982c1027e272c4fa80990306061404d89ed13f20c4c18d86cb0daa1b5c8b08a030a9a26dc4fd454d907a04246858d5f046e06da18dc83d14160c6c4fd875909da27f455a854d13fd0c6e199845b033a150c27981090b1605fc2b089fd024a27c41ac8389050e4722189c9ef06261b2c36a86d722c246ac501431393de27d422d819d14160c4c4fd875909b215c427684f913fa280c0928ab505ce18bc4f889ff232e0d64296852b140a0c6c4fb475993f6116c3b7852713fe2ad44fe431393ea13cc189452788b606742b08526862727bc4fa845b033a150c2c58561140e27f4366812513e20d641898389050e27ac18e875b14060b9c3ac475b8a8606745a084b10d190c4e4fa8313066e0cec4f591610ebe0e2c4fb413f833a0664049813f22a64554081810509b215c42c0858309fa13c45738b3716ca2dac5b38099013618bc36882e7024a2ad45958b63232e2d145b4852d0a560d645b68b6106370cec1eb8389087e094c16642c182de06740bd8039006a030c0628199017e00540098017006626d416089d7109202640c181850136287c52f828906360ccc3b183890eb60d541ac84d914d6294c520812514c613ac2778a6114ce19543df854d14c91d8e36586d50dae29a45338763021226dc530476386e6342c5ac8b568eb70ccc144819d07120d64520812514c615841c8819d0a86162c1a7c459071d0c6e144819d14662abc18d83890d961b5436b8a692356299a18dc32d067629a4367822515490b0601980170026005406280c3006a00e40bd816f136a06740cc80bf01260d3c199875b0306061404d831b09b2160c27684f909e61d8c14482c107120d541ac866b13821e845248a8514ae469c3df8a81179626ea3d0c3590cd628ec14481250c7229445268bcb0ca626ea3b1c099033221045138a2b144a1b4455a854d14510c6e04d81850306066405f876306361b2c36a86d70f4228243908a7914f629cc4dbc4e1136d282659d86d70cd628245248a85234e2882504c6d7024a29445178a4c9383291c0928a7e8f430dcc08487a11a150c6e1448333033a0e241aa8359063628ec4e0872114fa29545228a790caa282453984e10f7e29dc29e855b0b161184536852b0ada1f04377879d07d52706199819d05120e241aa8359063628ec160845b0ede282431c8a4915062a1452b8a7f150213848d387be8c7304945238ab514950c6e34686430c721a2c31286410e42194453d8a7d14aa29cc367831a8ec7061404c8199017e44bc3908a271412289426d87630d961b5436b8a2d145626de314852d100f15b48df84968ec7116c3b78a29156a1b3c3688a2d14561904346475b833202fc3ad876309da13e427989df13ca27743688a1c8ec72cec4e9880713b61c844ef876313ca195c4db89d313be279432b86d108b61dbc4f0866b156a27044ee48079676274c1448a190d961b5436b86d913d2279c4f289e30aaa0d2c17086550bda44fc40386f90eda0da4192917f1399286659d89d305120ccc0ce8389067a0d544f489d50aaa296452d89e50caa28244ee84e114321efc4f0853d17351efe36685230d2e15b43df86c494b71b3434686430d16189432089dd0ca2279c18dc31b0d2614b457b4a5993d21b3459d89d313be196431c866b1382277450ecab513c2054461e4a198aaa1b34230846713b2278c29585ed0ada44fc3dfd1af0f7d27061c589ba8c730a2434686390d1607fc0e486708eb7066405f912f0eb613b427c84f313be27944ee86d1156a27840a8883b00211d6e22d872113be27044f286d11412277455a89e10ede0dcc3ad91b913992826199819d0a8604240bf82b1036a47224e0c45b0dae1a34321876f0c8227744f089e70d9e2ad24dbc66b14411e865ac91c88edf06743b7476388b61b5c52d4527872615142c5434f8066005c0098015018a030c01a803902f605bc4da819901260d3c0c181850136149c3d084d90b0613b427c84f314120b0459d8289033a1d8c5248a8314fe0b6c368862f238e0b1452b8313136d1d8e144819d024a))) (q (q (ReplayFast.packedGroup 6 0x1b6436b86d50d9603c46528ca9194e16e44db46ab87020dec15886d90dae1b542c1857d0aea0e1c1bd86470b26186430e84d115aa05fc11b85e28773089c0758117023a14141dc852d87620e42282c6d90aea0e1c1b9845308aa112458e89a9193a02bc0c743b98b0615f425982df0aea0e1c1b983b90a0a063c29645058b0615f425985050a5b222c58d8481002114162c1857d09661b6436b80e90a5a0ef43c686f30fde14146608279050a2fcc05689aa8a0b160c2be84b301d21b64365867d0e9e1b5413c827f05060a14282862b135a02b45fa450587020dec28280ad1316260415189728a0b0e041bd8bb9172e0a8c59943b98aea0e1c1b985050772063a282c6d90dae1b2c58e8b1f0b720ef4308878b0fda1f5a1dcc09308de0b7c0cb86d90dae1b5436580e90a5a0ef43c3878b0f1a1be437886f30f721c543eb87ef019618444d48cc3198232c41dc80af0cfa11f435586ad193a32e42a585048a5b1b6429685b90e9f24ac008452d8dae24bc00843b981260b7c0cb86d90d961c543b880cb06d226a41a380ad17dd0d9e37b874e854706d415d4227844e1b5c61b86d90daa17843f987650db21b5411385e105461b5c61b8c39137603ac1b386290c5630945fc810702120e2c5288ac51836065c29a832707721bbc397817087731b6461a84530dae30dc17686cb0b0615d43c487e9077219ec261865109a230b21b3c9bb01d60a8c36b8c370db230d436a8c390d96161c1c383850a5a2b140ca8535064e26dc35a836705d60bb43fd880316a2294437786f50faa1cd4308817508a6115c0368c1b1322014c06d452d937603ac36c86d5044e17842f182a30dae30dc61a86cb138219f43f487eb0fe21bbc37886f50ff61f5c395852d14a2065c09c80330f7e26444f2c28508ae1842296c6d518721b2c0828103184a2fe429689cb86421ad24e0c2ed05ce29440818bf893771d9436c86d5044e17842f1857d070e0dec4dd89c1158a021c0bf49c185461b5c61b86d9186a1b5461c86cb0b060e1c1c08535064e1ad44db87fb06ce0bac17686ef16a229443ea81470c22014c2298c1a93771b5c61b86d51872160c2be86250c5212cc61249b7864e14d433e86b5136b1fa43ffc7fd0ff51fce27084e5184a0e2c60d47bf8b0e0e1c1c2808501b51d9636a86d70eca1e8630e84a10c8d1d9636b8c370daa0a8c61c87638c4e3932151c6d7186e1b6488342278dae1b541c0837b0b260a8c11387a105621922113c6d7186e1b5461c8627044d1d4e6c386731af5089e11386d90daa1efa113c2270546164c36b8c370db230d436a8c390d9615f41c3837b02fe2b1429a83270d6a1fec37787d5054a191c3f9838b0bd230740da845116a20a0c2dd8610854b0dec1c082b4844f0a8c2c986d7186e1b5461c8bf90c9218ac113876285471b5c61b86d5187223d436580eb054606a43a98bf9037618ac19082e70bae0a9460e87650a621bc43ff86b48ea70a8c3a986d7186e1b6461a86d51872381c3148c250fe60e2c2f481b516a2201e2dd8dfe8fe71b5c61b86d9186a306c3aec5b91bfd1d4e2c986d70daa0abc32442a381d61b5c61b86d518721b2c3ae8bf90c560c8417387530bae307429886b50ffe1bc43b282a28ea71b543a986d90f5d1d4e2c986d70daa1d4c25886468ea7171c3f987528ebb164c36b86d507020dec3ae864705651fce36b8c370daa30e4314862b184a2fe43aec10111ea0042113c7f301d601b436b8c370db230d436a8c3911ea06a411b8b99037609fc19282270eba1bcc3998e070c523094083810914a22b140cb853502e91fce36c86d50f421efe11b87af880217a23d0c6d7186e1b5461c838106f60aec5fc876f8c56381a303d13b0fd11816303858d0c091d8e1bd857d070e05fc5628d8307021d8c52880ef056a2fe23b1c583070e0e040a1475f8afa0e1c1bd80e502fd1d4e6f58d2b070a0dec3a98da68eb714d4193875982e21cd437a88030d691d4e11c822317311c8603383d085830b0437dc6d90daa17042f046e38622059231cc47b0a9b00343d787cf0dc915260ad80108a4f16842ff45218b460eba18dc7f30df50c4e3a5911b073d0b060b78e3105820c4c06f8d7e86270e4c25180e31c810b0636c86d50bc2170c72c85931bd201a42f4821f04121d4c37187ad05820c4c1c98491094605ec72043138daa1b642f085950b0615f41c984b3058b03a400842c18dae1b543238491096212846bf8e4101c205ee281847882df1b6436a85c70bc104fe36884dd0a9215b2062cabb02e9030e01c8035006e030c06281990126005400b803302f605bc0ce813f05b20e0416082c5139627d40c18185013627e4505831313f61d6426c85710af213b427c89fd1406049455a89f113fe0bbc4f7862f232e14ac58689f68627116c41e8381033a150c279858b0ede15844ff8a0713fa04944f882f505de280c4f786531556053c4f942c58582066404982f705e20bfc1898a930a4e060c0c2809b058a299c368814f15490b1617f82f105ee0e0416c854d0a421d6c18d89c1149228dc54184e10c5e0b1418e8a110c720c541078a568c730df41ba836d04ca07bc8db82388a43067425a8125138229145188a4d09c218bc8cb86d10a4214ac31c8a430aba2c322a6ca9305fe0bc417b84f30a9a1d6c3908a49146e2a0c36891c7029e) (ReplayFast.packedGroup 6 0xdcc4c886470c32296e1688a5a94c31b643038b1d14322a341c0837b05620ad40da8625175e1dc63b88a5a94bf1b5c5cf47a18dae1b543d047718daa1b6466183250c0e2c743b786d71982286454682ed09d2065c365838106e6071c5f7834d04e60da43b886f10fd619e432882d08e4f1fb4393460787020dcc52a82d10db224ac00886d912562b2432886d71982286454682ed09d2065c03686d519861b2c0a480e915ae26ec29a83270c4a05cc303867894ab1dbc36c8a19151a24ac36b8a550b5219a430c8621159226ee36a86d919861b5c66085830afa0e041bd82b5096626ea52ac2270db224ac00886d914322a342c1857501d2134452f476f8db22864546892b07020dec00880e50ede0ad436c86d70daa160c2ba838106e629541668647044e04746588481099e2884268476f8db21b5c36a8c0d14c21b5436c8cc30dae1dbc6604a618c92295636c85830aea0e041b986190c3a0b542688a5494bf04746584a5b822e089a4ddcca51376303252cc5310ad9295e0cb8139019a1c9c3f6871494ab32c408e8226948f05dc0864a418daa1b6466186d7198218a43158ca5020e303250cc6d9125600441c383810b0603940a1454f832a153c55d8172940f0bb433c81390fe21f2439549cb84f218420dcc6d90dae161c2c18575070e0e141c083c9071e0e441f8840101b606e46608c7d135619d45c881ff140e272c6758a1919f617042d289a7087617fa50cc6d70b0e15d42f58a550872327a4e5c6d7125e272a503c3850dae161c2c183c918fa0e1c06d89ab125e33dc4e5c03f151e262e07f80108ceb16f450341b98b0e160c1e4839109460e3c20083f114821b6436a8575070a0e0433a843b087217042f189a703fe28241c08385134e07fc2c3838701b6160c1e486d919ee393431581b918f2265c5b78c011316041c53549a78db21694131860083731b641c2837b134e1684300825d0472068c08081b8934f38fc70d85830aea133472784bb134d19d62c38385070e160c1e4838f0802036c1c884a30db215d41c086750b8217fc2d085a5099a07fc5048e1b19ee38fc72784bb18da269e4d38041170919d652085870b060f241c88385070e0e3c20080db148e0fc436c86d70daa0e044e5820103fe294c52b8c79132e066414286750be22f440e481c714b21034710862b0ce6300450c8e2294b31b6436b86d51c6618ac3398c011c6e28660da8a190cd119d636c8c7908961b2c7298e1f1c621834315867508161f6460086f302121f1456585350ad9295e36c85b91352295c1db8a5519f5295e36c8e2119d618ac01f8c0d020e2a3252ac3b7081a33ba529ce1b1c5a10347254a478db2318c64e89a30b7233dc726803f0c5629f40838c069397161c2c183c91412386c67b8e2d1c9610346318b7b0082268a2b3c62b05ce272c2b3867c948b0c9c0ba4a438db211442238c9c939718ac4e54a418b0e160c258912094771b6436b86d50c8e28662c985e294131b6450485b91431282636c8a0918f128d61c2838122fd262e2dd898a94671b6436a85e2945f03940864a2d8de61c5a515c8090e6d289e24883928fc31fd43f04a2583e2282a510c6d70b4e19a250fc1a7002128761c083730599286e36b86d50b2e192250cc5bf171d282e0d181b8941316ec5b74a07808233da502ca8f0cae2a12501c5b9007e33da4fdc1090c8d27e617689b693ef1b6436b8cc1151a2e3c63c85bf008633da4f9c31102b927be258839293830e041b982d0937718ac87c499187020dec8c782b0931700f467b47f3832a45f23c4c5cd21951abe2c38387070a014406d456b861e1a8a183c6d7190a1b6464186d50bd20c1c2b5816f2306201c5b8456b9216160c2be89730726004407280e90965141636a86d90a0a17a2183c6d50db217a448586d7190a321c64186cb00da08dc118856b00661fcc3c48c0306420b9c4b98deb1c9a33342dc85bb18ba2dc4028899f050a115c06687130e2e1bbc37987fb0ee61ad435783690a6a0c1c567814f188d25ce36c86d70daa19242c985e08f1301b436a86d90bd208dc2b580330fe61b5c1c0837b12e617842c986470f122b3c08482b092e71b5436c85e9046e0e041bd82b28fe71b5c64286d5190e0e041bd86250c5618a46018c81057603ac0848107159e29c40ca8535064e05d427482ed02721ab639787fd0e4915ae36b8c850daa321c2b5862b0d5a300a2b5c6d50db217a411b86d7190a320c1c2838104022dc42dd8e4d0bc2164c2b586488f131b5464386cb032a14d419386b510061bd439a81728ad71b5436c85e90dae32146438c830d960bac14185bb0f1202045678535064e26dc35a856b100218443dfc6f30fb11e2636b8c850db2320c2dd828305d61b2c2c183870702267c04584570c221f5c37887eb0cfa13842748c8114e204240a3410182020042356c6d5190e1b5c642862919020e0436c85e9046e0dec31282bb0202242c00846ab89d226da282c38506f605bc11c43b98772189411381170a0a047407582df0d561ab431e86d70b0615d41c0837b0562068c3c486690cd6169c3dcc2c5099d1e2616286d90dae1b2c2c1857509a232c465985b90f0f19f43b2c3bd0df31fbc3ed878c8d5b1b6436b86d50b0615d432486190c3a1344658875d19651aae3128227023a03ac16f86d70daa1ab4355864e8d5b)) (q (ReplayFast.packedGroup 6 0x19244c881b703e2036c6b585830286189435586f30dea01d4377803f17451bd606386d715b2280c56546f393021d644ae46ef85460dec2be838702fe044c06386d717622ae40788bab07162e8c2dc8cf68d57285c4e48075128d14161e1838e87731e8415e83b9070e0e042c1814306f615f40bf82a30c4a15d426885050d56047456a46ab857a0ee42c1857509a21894151837b0afa0e1c0bf83810286141437786d70d56047465946ef8daa047465a46ab89d20b7c0cb80c70d961d6c29a83270d5603c435a85bb0b721fec40186ef0dea1fa439a867902e6195c5d68ca3170a31b403a807d0d5e0e2c4cf45058dae1b543658a1713922a3c5488a850a0a0c9429a82e109ba1bcc35a42a38c4a1b5c36a86cb0b0615f42ba8387070a0e041bd82a30472068c4d4817f002203a40a189b513922a3c5488535064e1ad43fd86ef0fd226ac11383b905c21344542850509ba19e24d5c38707020dec1c282a3047226a42c181a3028615f40bf89b51392065436a8a910a6a0c9c31286cb0d6a200c37a873502e6161c1b982d10e9a26ac30c80330b32036c2eb894700ee0c1a4dac13106f60e1415182391352068c00880e91ad615f41c3817f0c4a031c36b86d50d96160c2ba81331356089c1dc811d09a232d46598ad50d5603bc2dd8c0b23062e124d5c6d70daa0e041b982d10c3219248c1876f19cd26a60d18ac88547069c56482a2932f200c3dbc7c90e691aae17686aa8ee318642cc42a3845e0a8a3b7c3c300b5141636b8a0485470dec0d386d70daa160c2ba83810a0a175c3b785ab0b32187430c82b10546193a3b7c6d70daa160c2ba838106f6287415883b90c9e19242c7861d05470e2c1514213834e084c2cc47418daa072a37bc6f70e811d6606386d70daa1b2c2c1838707021d640a38075135626b44cb89470b7213944fc47598b060e1c3a7c3810286015a308d1390c211bc61e180588d5b031c36b8c5b0b762d7a1dcc61914410a96152895d00fa2602152c07700f22ae2151c4d1075907a621f83aa8397170c35240c78db207a40638ad70ebe1d3a089c6d90daa17a2063c1e90daa1b6466186d71982161c1c3838507020dec1b981cb01b646044d48a8d018e0c1c03b8cd1026600f46858b8f13de34ac3158c0d0bd205bc8c140c78dae1b64660838506e60dec1c081cb23022a3417684e90b0e0e1c0f480db13521b5466183270a6a031c08986290c563294606838b18f227dc01f8cd102e201d407582a3175d044e063858703d21b641c2837306f60e040e59181151a0e1c06d89a902ce33fc6958133007e00f403a8d8318f22e3c5d7838b146a044a063c58703d21b5c36c8cc1070a0dcc1bd83810396460454682ed09d20e1c06d89a90daa330c1938535032a1b2c2c185750c4a1e8435a87fb0dde1f043f486790ca2134465884bf0982348c67980c70ad9072e36a86d919860c9c29a86d719821b2c2c1857507020dcc01986ad194a1bc454684e905da05c415286250eb20c1c1c58c7909420ee435a89b70ff6282437787e90cf2194426882d51962072c25f84c3075a385a3acc1e90db2065436a8cc30a6a0c9c019875902e601f45d783e70de22a3436b8cc109d20bb40b880ef181a0a94312892b0d960e041b985050bc21ad40da858d0ff61bbc3f486790ca20b4411381d3058e36d2152c6d50db2330c29a832700661bc454686d7198213a4176817101de303407582a48eb31b6401986f1151a1b546618535064e1b5c66084e905da05c40778c0d01d60e041bd87590c4a0ad23acc7350dea200c36c86d5198614d419386cb0d6905c60ca81708de31b5436c8cc3064e14d40ca86cb0b060e1c1c08143148203ac3ac46ad8dae1b6466084e10daa330c31483270a6a06542c1838707021ab4546814301d61bc2356c4e1032a0bb4078817182721ab40b846f182e21cc437887b7092d1d4e11c85e28e9b0e041b982cd0b520b42397c3270a6a1ac4379c9b50cf1181e0ca8170894b187425241e98daa1b6466186d7198207a4606862b0c0e2c7450c8a8d05da13a4036892b0d960e041b98119022e32c411382d10ca2199433c87e90dde1cbc3798ad702ee0044074864913751bce0cb853501de2912116c7531b0507a636c87710c0e2c7450c8a8d12560e041bd81e9056a0acc0db8a6114b507a63b786d912561dc42c38a670b0607a41e485ab03a6181c58e86d71982286454682ed09d2065c36a8cc30d960e041b9862505a2194430c86670cf2191c1d187eb0716327437883070aae111c3e18a5883d31dc450c803300aa07a40678a630f421dc436c876f12560e041b981b7045a02048948ad7060e0e4c31e86f30b520b4452a46f38daa1b6466183270a6a181c58e876f0dae330450c8a8d09d201b449586cb0afa15d41c2837303a2166413585cb0b9217ec28f8a430a9e32e20f4c6d90ee22e3c3038b1d0ede06f436b8cc114322a3417684e9032e0e041bd82b5056603ac0d4813914b61ca453086f3175e1d3413d81e894cf286402d89f694c31b6432880eb171e1b5c6608a19151a13a40cb86d519861b2c5348ca50c52281c01e89a9010a0e4a3b8c6d90702299c8bb8baf14c2181c58e8a19151a1b5466186d7198229a465286290ee129a636c892b0201296e1c0837314b5299e53082af14c71b643038b1d14322a3436b86d50702) (q (ReplayFast.packedGroup 6 0x18bc09c8ca913162a42098c1491c9a368436a838106f60aea089c6d518fe04041c38587070a0e0401980d9135a01041008b928203044c36a8587070a0e1c08080d9135a05b42c1857507020dcc0a2818f15222c8401f803d18fe2e4c09883a30dde045c5568c3882631b5408c8cb48227040436a83870b060e040a28a91018e1b542c38385070e040406c89ad050a044c075837302621c642f5867504d61bce2e391028ceb17ac66a86d50b0e0e141c380d9135a15d45fa86ef049610fc67183e98ba643fa080c1a9006605b41ca86d50dae331406386cb070a0dcc63f84530b7213941dd878f0f921f746a58101135a016414281f10c1e37142f5824d0de9040636a811312620e1c2c3838501ae0e441c78085020206ea089c16d02921b5449883870b0e0e141c0837b022626b406c80d707860e3c04282b50375044e0b6811307860e1c08980bf0b061d3a0d4c3c302d9044e0b68113035208b60a48d830daa1b5c66285830afa0e041bd822d0b4e0ad4607862f195212cc1afc62121b906a636a806d03521cd463f41a98daa0e1c1c08583028e2a4436b8cc50eca031a089c6d5070e0e042c18147152206a4063857d06f605fc1af8adb01e203bc6548c0f022601d403b8bb3190e06d41c5867482271b5436b8cc5018e0e041b98cd10eca00f463f8b9307164614089416d8b0e0fa42c183c902da1b542c38385070e0fa406c89ad0dae33140638c7f0b72352c67b80c11a4d0d7e6858cd9018234d20b6c6d5070e15d41b986f306be161c1c2838707d203643c8878701d61b541af8adb00da031c2c38385070e0fa406c89ad08ae0a142ba843b02da32823c8c3f301151e1e36a806d0b0e0e141c383e901b226b436b8cc5018e160c1c0814715221d941e48c7e8ecb13a422b8285033216e401f80cd077a1c6c3bc879086bf1b54498835f00211d661c3857506e6063a1afc6d50eb231fc2c38385070e0fa406c89ad06be052436a83870b0615f42ba8381028e2a440748151007e12cc2678cbf19e632a42388cb48eb30fa42c1858707911cd60a486d512620e1c2c1857d07020dec0758147152200440749165056a1cae65480f5181d0fa636a86d7198a24c406383870b0615d41b983e90b7216ec63f8b9300a62a440c78b2102321ee465a4719818e115c36a86d7198a2a4427482ed032e1b2c09c872b0f921f7430643e98e321d6c06386d50d960e1c2c38575070a352c70d875907d2183c22b844b08a226b46508c872386035a1f4c6d50fb21f6c1f4873515210aee6bd82bb053e303a1f4c7ef1c361b5436b8cc50d96160c2ba82ed09d20fa23adc0c70daa0a0c1428b9300a226b23acc6d50b0e15d42f584150882328238cc6d518fe00cc1c3857506e6063c59087350e322a4239ac3870b060e041af814287d30fa433d47198daa1b5c66284e5018e16e422986cb0b0615d41768119196a135432887650cf50fa632884c307d11bd61368bf48ddf1b5465080c717ea17c436a8ca10db22fd4302809d1aa119de3ee84c18f921c6225bc28508ae03221f4c4d5196905261af86d50dae331406383870b060e0426081471522052463f85b90ced052636a86d7198a0e1c1c0835f0b0613040a38a9109d20bb41bd857d096e05fc03686251262031c365858707921e84008814902a22c8465f86ef0ca218642d386790c8e199c3f4838b07461ff46438ca10f3a114429283e889830d7c1c384b70c4a1b5436b8cc51262031c36585830aea0e04019801101d20524590814315220bb439a8c7f02320f0c3ad44b78daa0d7c31286d7198a031c36583870b060e0425b8c7f098200cc39a82ed02862a42260c0c70daa1b5c66285b91af60e1c2c18381028e33dc0998a90896f1b5437a8c0f15b60d7c36b8cc5018e0e1c2c38583070212dc0a383c915220a8c260808f146a2e4c2dd86779af604cc67b44c18f420d7c36b86d50afa15d41c583f31952191c078861b1aee36246b9851f0a0632fa25bc6d50dae331425b82eb05da2e4c0298a90896f0f0c01987a106be189436a86d7198a031c36585830aea19dc54884e9096e16ec5c98051135a0a1422b87870cf219442668cb50982321c1c58ca901e235dc3ac8d6e898306542998077019a1c6c3bc87cb098215b23c3c0c708ae0a1436a86d7198a13a40ca87eb0fe21fb43e487150e56033409c807701e2321c1c58ca8896f1b5436b8cc50cee2a4427483c30f4206541af8625018e1b2c2c185751af638fc33e80f10fd632a43f6838b0f86321c2288533096e1d6e2678cb48cef0f0c01987a1032a189436a86d7198a031c365804f00a626b45c9828508ae16ec71f8e1b0eb2393c33b86190fd6191c3f6838b0e2a321c03b80cc8eb31b542c185750ca212ec2668cb48deb1b5456d835f0c4a1b5c66280c70d960e1c2c18381053a0b9c32786f51522051c019873518fe0e2c4b9473588a616e427287868deb1b5c36a835f198a031c07785ad1af51bce0c78b2086bf1b544988ac882db066404d855701921c4438b88090fb61cdc399818706be05b233acb930cea31fa377c6d50b0615d41c0837309a20b4465a8125044d1aae0ca875a85471b5c36a82a301ca12c4323859700210ee61c0837b03460ac450d42a39a3215f42c382a306f60e1c0bf81130772089c1c0837305a2186450e81a50dae1b54323838b070a) (ReplayFast.packedGroup 6 0x1334701837307020b3c535875b14d129ae6f985830aea13347018aaf135a29aa557c1bd06e60e0416785830aea133436c8405130226b454782270bde30a2556c0c101512aae8818d96954b166c2ce91031b4d19be3a686d70b0615d41c08373059a133c3374a918b36381a53fc74d0db21734300825d0b0e17fc2ba8a7f08752a3e4c089ad0fe12a363a6859894ff173487f470f8f7a1c3a3a5c74b07aa1dac3cd4a7b960a026c4c74a798dae29e4874822694f3194c32c8c208dc31b840064a7387e60f8232ec6730cb91e7636c879d14e616fc2dd8c5e94e71b6436b8c990b7a3182538c51907c91f9628b86a08f9f1f3c3f24a6d8db21b5c5968bdb0b762f624fcc9f9192129ae4038e028f3b1b6436b879c94d31c647054a6394c637b252cce2514b2397a533ca671b9d296e118821a94ab296c52a8e1e94cf36e425d8dc094c7378c25d8dda94c3435c3a84a5b882210547094a598976392252ac40f1c6129162ce8da294871b5c0638cbd0b762e2a520c57d0aea03a428f47ef8fde1a5436a82270fde1a4c6184a218db21b540638cb70d26314a50dc3e7071d262636c86d51405257636b895d131128662cd8e208e6b1b6439a4a178daa323c64886911911282636a8c6d18ce1a446354a05a1ea0f524e4c2270bda30a24aec5ad0b6225723a6c74d139237fa501c20f0bc51b9e00686e70e9127262c691030b3a364a3f8c0310fe126b64d689c91c4526b626189ac900f1b644038bd493f3307c32a8c8c93ef1b6436b8caf0caa30a24e4c4bf1c2d262636c8988936b12f401789948e9b26d43a649bb8b3637324dac58f0b1a1b5435086a30b2215224c0c9811b6926b625e8e4693132e048878c688e9b26243a649ab898626524c4c3f1131126561d0898b801a1df43fa86dc9313163436c86d50bc126163fa916e93030b1c705495d8b5e2daa3a6c74d128f0e141b9838106f636c23a6c74d1bed1e2e71b8e130b0615d426a84c317c51d363a6878a926301a436a8bdf17ba1fa63498691224d1d362ba85a70dae160c3a6866b0fd2133a3fdc40d1be51e765bb8b790b722d8a3ccc2451b691e2e3cc879d0b561e2c3fd8e0a8bef1b042fb47fb8b0615d426a8e0f1c061b046f9840d0ff51c6636b871890131b6436b8bdb17b216e45e44807992217bc64547198e32201c32a8653177d201e36b8719044e195c5f147fb898632423cece0f0ff6382c1c283730f32099c2c8857d0aea0dec1888e030d821e74162851e8f9b1fd43e647fb8f3236d41228e028fe344740e247c38b3a36aa3cccdf70f8608ec2d185a100d2383c3fd87f1041a1d543de87990b1a1b6436a85e107ce43ac2818dfb0b1e160c2ba80e909aa123a401ce5b0f42391a3f8c6d50b0615d434a87f11be6382c6fd84cd097632ac3498cac8ff715f42ba87f10a3d0b0687583e705811fc66ff87eb8b361e8470347c39bee1b6430284050b4616842d280690f861fac2c686d90daa17842f183e7043e1ee23f7c6d5044e30443488c128fd701a42d185a10b4a36d46f98e0b00621a541ea87930fea1df41d087e9097637ea34ac6970d2a04023f4c0e90b2200423ecc6d7018e16c42d68b908f87163436c86d50f860f441f385e08f871e4c3fa877d0f851f463e58c970d2632523e5c6d5189631443488c4e8f87394472f8e251ba2166c01883a11cba12ec3d08e488f7301a4873479d82022fa434a8bc68f1b17b44c4809b15f51e2e2c385750b4a16ac21c47878b3638ca3b2d13504151d6e2f985f1018d1d3e4c28999014a25a239bc4010bc11cd65e48c630bde317a396c2a113291c36055800d21e61c32395c63b0b311ca614880d68e3717d41e890e50fa11c665e090ed17c11c5e235829901b10d960c3873710121c4439680c906ca05ca37ac4610a72162a307c6d30c1d1bbe23480d68c8b19142a086be82ff06740bf46b3864e1aca33ac2f304590e1e276856108b6162a1afc5c10c110c4e2ef839285770a7c7d3422d89e2050a0d4c0d103e601620a4c61f0d45051672582451b8904fe18981c28203040404981490daa1b5c66280c70b0e160c1c0837b028a04fc65484e11bfe16e42dd8c7f17260f24028805300661d6c4d68a910332115c06582ed0e2e1f6c394813901d603d415a8c0e827f37fc0a281010126052436a86d7198a24c406385870b0615f42dc85bb18fe2e4c1e4838b00a200cc3ad8053190e00444d68a9108a2066417684e901961c6c38b87790fb61f2c394813901d612cc2408485196a32fc292813e828b031c36a86d7198a05143ae8c7e82db095c10e41458daa24c41e181450022052436a83870b0615f41c0837b135203a40a1822d056a12cc3958a90828b1b5436b8cc5018e0e141c08201100e2e4a089c5a706bd040608081131a7205242cf8d5282630f0c100411382261b5436b8cc5018e04c42dd8b9302020e141c081a9040104c60a48e4d0202167c6d04113820205b41ca86d50dae33140638c7f08a616e4272811307761e343ed8729199604c4075814515220bb409c41458daa05146078101018e1b5c6628c7f0b72044c0988ccb08a613940b6839507761e2c3f687c30d960e1c2ba8373020e040c0c78ca915b62c840c2852f0ad9051608980c70daa1b5c6628c7f0b72040409880eb19960524726845309ca05b41ca83bb0f1a1f6c394893105ce))))) (q (q (q (ReplayFast.packedGroup 6 0x454423c4b3d804a0e7a59dc5c906c52ce63cb83d082fb057c0ce817d0b152cde24984768e1f1c3c3aa4b358a9a11da597c02d025d2cae18a876c96530a2c1334b25858e00b40e24b238dda0822590c3c307212c361df83aa8f2f2c343cb4b1f818602a258ec24b04112c368828476960b10341cc4afb880a060405e4af7848600a40e24af1a1a20822577c031073d2bae0708ede8adb1e7c2b64ae987220e3c275853f0b152b96277868895c30ec456fc49107212b7628083d295b7090c1044473872612442394ad9876e0e7a56bc1d7036d2b56015840f21c20f42567c133002a008409687230dc92b2e00a86ea958b0bc41684ac18b4a17240d2836294c70c2c5314abb855207bc5054aaf88ca0362531c30d0711295627e810e85570aac0dd42538b4a094c50dc1ed03a1281e060807e93ef12d420283ae9397098c0e849b789d60e42383c01f0182004c370870700fd26162e485a30fc51f1e3e388108ffb0f443fac3b114351fce017839e8fdb261436e47c980561f223f1c1a306c51f6e1e180568f93103c1d047c588f614043544365832a0d92062c19501891e362f9878c84271d34109472f8d9e1cba3e0c31f0fe51ef636789b68a9f1b4450345298a52153a112c2f104491eee2f58a548acf1b442b3422b845630523d2c3e914c51e3e4fb80c68d671b3c35941b98da6272a080c1b9020119f6368867c8cf71b4433d4173832a05ca0bac19502e91b1636686c48d8f1b3436346c38d9a1b0a33cc6d10cf103360cc80cc819306640644139832e04e2358c6cf0d611ad636786b48c1b1b4c306476b8f921e3a39fc7c90e7d1bae3b586ea8e031dac38047098f7a1c223cfc7db0f491dd63ed879e8ec31f6c3b047678fda1d9a035c7fd00d51dce3fe87ba8e0f1f8c38346fd8fea1bf22b6c7c50ad91c0e3e0856c86d31dd41b446db8ee60da2035c70300d5003636d800c8dd71bac00646dd8dba00320c3c193030d032e0cc80ca8c8b1b543224aab8dae4652394c1a10e511bbe0d086ee845b067c11644b7833212da4f2c6d313c92a3617b917694ff1d6c89540db8342036a06ac1a101a9034e0d080d281b3068406c40d78342035a0c7c19b031d085e0d382168c2f1b6430b4a798da643120a3c19f028d05060cf81408287067c0a141cf834a073a0e8c1a503a129c62e290fe8d1b1b5c34641d3834a074a0eac1a503a91a2e36b868a8d131b5c34446878dae1a1a0dbc1a3036d06ee0d181ba8437069c10d421d834e087210cc1a704311afe36a86be8e2f068438b4675833e19d252fc74d14bd1e261f48dda8eef16943c4476d86d215b45a1877686130da418491430ed929663b683688ef30da43bc8776944f168c21a83ae93f3033c04649c988f226ee1f38a268fcb00b40e1443d8976140c21e800700121f2e1ea8443a2a211ea21ec4bb0a0610f40059112887b12ec28190e284df110c2b9843c84d309a41b7826e8f1710343e5413f806204fa3bece37097638a21f4c5c707d2386c2ce8aaa87d3171c1f446a584ae02f21f4c74d034e0fa435286210b3105b60d3816c8d4b0fa43a686d70b0615d4352859321a51a961f4874d0dae160c2ba84cf0cce18645528dfe8cdf0f940ac80bc87d31b5435285d30efa0fa431187e487d31df435283e90cde29c46e8477d8d4a174c1f48a7f0f160f944e489bb0a3a1df472c49bb87d219bc4dd8dd093930fa433789f9139226ee35285d30cde069c3a68dc50b32186c4dd49f9939237423c5c57514fe161c22089c90cde36d23becd5b082a2962352c3e90cde29fc0d3874d0b0e15d421c8a79155e1a944e48a550efa394471d8d5b00562a323bec5d113f11a96557866f07d229e42c38a7f0aea10e436a8583099a272452a8a590ba20c3c352850113821e2c7278e371aae019c015877d07a929662c18575099a1b6436b8e5f1ca229643c58c8d100e322c2dd81c716e929e62c38a7f0aea10e40d3874d0b060e041b98dcb1b9e36f46e8840d0ba20b3c3c584cd13f3188c2cc478b94f21b5c4fc43e987d21e2a55ac6d7018e327c2dc8c62942f00ac871478b8aea160c26a8a7f156a19bc3c585870aea10e455d89c914aa285c1c0837305a237fc5608a7900562a3471b4a1799221b0471b8d5700ce00ac50b4a5b834e171c52d4ac18986355a52aca55081a351a55dc6d71b8a373c6de86c1081a327c33987a11b992ad63c5866f14fe372c7258a7115692ae6243859893272c2c624809b132529c62e98a7f0b0e15d453889c908812ad653f8e310b0e15d421c89c91aa200ac52a8a8d8efa1c841f3816e8efb1b6436b87930fea1df41ce85b30b5e326250bca170742140488a49ad834e2a323c5c68f0cde29fc2c385830afa15d42668aaf135a174c3c549ada1fe26b24e4c74d138227224d6caaf0b0615d4266868f0cde29fc2c3857d0f1710e428f8ab5135a161c53f85750872285c52a875b081a351c71b82570d821e2a55ac57d0aea1a3c28f8583099a299c6de840d142d2abe53f8e028dcb1b9400649c9834e095c0ea466f837a27243a690fb0cdd1f4618781498daa05223e5c7cb0d2a1f42547c5c70b3129ae06386d90daa29aa3e8c6d50fa129ae6268693193527264e48a6981d2287a4e4c5830aea13340de8a7f0db20e041b982cf1be6380c534823b130226b44e48a8e94d306f453f85830aea) (ReplayFast.packedGroup 6 0x139603483d0844f167c2cd84e51b4101fe3138631143a186430e861b00fe08fc36c86d50b26178c2f083f10ace260411345678afa15d428f86d90daa160c2f785b50ace30cc617869109a2397c25f878e8acf17bc36c83850702383c3608dcf1c6e09140df85030ace2e1c11781f88c631d340ea86191381189e11f807f0eb61b5436c85930bc20f9c2cb80cb0e9a0fc42008e331c9a34ac03183d10f2a189c6e681d50c6234ac1e18cff00260b1472180e316ad189e1228453954a37aa03fc6270e9a114c0ea838106e601fc30c82d080ff032c3a6845303aa01fc318c701075901fe36a86d90b2617841f88e33080234ac03180cb0e9a114c0e885e3043e0f9c1c2838107861abc67f820100261bcc6f582090eaa1c24872807f07a2030420280b91aa5189e31286d50db2164c3a6845303a2178c54686d70daa189c5f8862d176d189e31386d70c622ed238cc6d717e6031c1c283810e31114e36b845317e6031c0658385070237fc38cc5bb0b722ccc5bb8bd088a7114c30f86230c36381c1c08373059e160c2ba872709a21c6239ac30f04391c9e2cd8e4e88a70e041b982cd047e1b5436c85930bc2032c36b857d0aea114c08986190cd6381c707872717da1a445f283f10a3d1c9e70786d70daa17b43938bf117ba0e8c3ae8bce8e4f17b436b857d0aea1a443138be717b611fe1eb851e88a71b6436b86d50b0615d44c08bc11786382c360871909a211fc3d08453184617bc5de47158d221cba383c05f140d1c0633289c08d97017c38345b59c8e1b0472445679bde1b046f644e58de63792229c6291cb90ef63808784819729c42c38baf0aea10e41f4874d0db21b5c36a838506f6032c7168e131bbe38c41de8d1f00c2114c2f1821f047213940a28dbd048a00c41048751219e07042da85b117d513967098e2d0b0e160c67783c9076e1cd2229ca7101962ebc7188e2d0b0e15d421c8453177e1cd2229ca710196114c2eb8e2d071628ec3c3445394e20fa406585931bbe0ef468f8061175e38c47168e130b0e15d421c874d0db21b5c36a85e9043e0e3c1d8845303a236f4122803114da08245e3875121ae433c1cf81c5096a195c3338e3688a71b6436a85e9230625cc3c343bd975e29c41f480cb1c62377c70985870aea10e436c86d50b0610042f0838f0b860f2471d90f11a8e1eec12583bc864b1b6436a85950e6e06e2065c0cb047d09261e4838e847f2ebc70140cb8ff6032a0dcc6d90daa0e141bd81a30b2a1d4a080c74d0b860d8c50c40cb8b0e160c5d7857514e210e4080873507920fa43a686d90daa0e141bd81b90196170c2f085e3080208e40d185990c46187c26688070f4a0914533814583e20742065c1b90b0e2ebc2ba8a7108720fa40658def1bca1b5c19280c70b5a327a065c587175e15d45388439037229fc2c181010e6a0f2401983e90dae092411f824b028a01440298453064a031c64f80cb0b5a43c46a5432594fe1b642f78691121e0c946494145848a29fc3a686d90afa15d40e881451ba2166c3ec8dcd0bde1a443d0851f1925032e36b86cb0afa0dec0638c9f134629f40cc845701960bb4274871509821c9c1b48139064e03ac0bf8ad088a709141258033070a0dec5d38d5b1ba217bc87881f11a6208e46d68223175106e62c38baf0aea29c421c86d90dae2f645ed85ad03710ef636a8bdd17be23143488bd7064b290400841b98dae161c5d7857514e210e45ed86d517ba23141f4874d037104065388587175e15d421c83e90e9a1b5c36a83b1179610340808809118a2f745ed81b99bca24c472885c306c61d8a080cbcb081a161c5d7857514e210e41f4874d14fe2f246f2814503a204040638bcd14d504061f48de5047e09246658a7f0dae1b2c2c1838108a617bc0dc8c9f0fba1f7c3ea87d709ca1dac3ff8b27077a159c0198c07020228d40a38ba914fa0c94176877894d739441bd8373062229aa5d3c6d9070a0dec6f78d03049609146ad8dd121e207c469882391b5a088c5d34bcd8dae1b6464c890f07d21d3436a85830aea170c2f085e306c6166420086230c3e460c2668c05191618ac3298e5a9797386c5e4c587175e15d45388439177d2f1e3ad86d90dae2fac2f68bf2977f1b6436b85af0b662fac3ad8c989773171453947358db21cd43ad8bcd0bda2f425d9c06104112ec65d88cf703ba337a5d8c1db03ca37125d7c74d0db217043004bad8b8217fa5d5c5c507c12e8e1e08390973f262c1ce4b9d85e60b3a5cdc0bd016e2e6614580da972f10341e84b938312097c05e4b91a23e082a5c7c51b01d22d1a5c5c1a30b312b5e10f8ad6970b00643734b838a361aa25c0c331050e0e225bfc5a307552df66918d2107112dee2e482610c012de688f820896ef0f0c0ff4b7589ee050a5b9c29d14151f3e3e78746891300ac2444b2f81c612fc1638b2e96e312ec5774acb81c22b2a5b7c45d07552b2e0118aca96db158c2684b6b95661b1a5b4c4bf058e2b3a5b2c60316c70a6405c4b618552282a5afc4650e512d66591879a96af00843704b55883e2c32567c0df159d2d4e1d8839e8ffb0bd43444489881e1ff216bc489096a0e441d88aee85a70b5c1b682d28ffb1ff41ce4b518a020f9c8754b4f89420e425a6c5410d4d2d262508392968f188c2474b45804200543724b43881a1b7c8664b4187aa)) (q (ReplayFast.packedGroup 6 0xec41d681310b8e069c2cc816f07ce080c2ce82271c96393418386191c9d05261c2838106f60dcc3e18e508263171c3a681a70b32160c2ba861f0c461342080c1dd038103fe06583b10e9a0eaa063c0ff034a04c470d80c702023892063c1311c3603fc0f484a51c3e0fa406586d90dae166c2d985af1c42031c64c81490d821aba098c0ff03d2129406583b114e204c45298397081a0edc67d838f08020b042eb8a45064b07c40db42c180fe0e141f481e9094a069406583b10e9a1b6436a85830aea0dec2f18599047207c4380895d0cca1352098c07f04761b6436a82c10262178c2f08213843e0f9c38c413181960ec409885d7071d04c62e18593058201a407f81e9094a032c03f823b0e9a1b6436b86d50bd20f9c38c83d10f261f3420083250446084c0db81f1038e19a41dc8e4b026239421dcc3b1076e2ad46818cfb0d823402192c0cb0762349c19283b70f3a343c0f88cd0864b167469342138b86164c25280cb076201fc11d874d0dae368410987530f390b0607f81e9094a0fa406583b100fe08ec6f2838f08020f9c68a80631bd216bc38d41e994e2161c2ba8439087617044d340ff87d2032c1d8807f04761b6436a838507020dec1b9826704ca170425286fb0bc6101405883e7043e1c646f287891b5e0c9420083b700623454671839100c6016402b801103ae03fc06e81c1170a359a0dcca7107a238b2098c5f71c9d032e6ff859b0195044e37983e914e201fc3a685870aea0e141c081f904021ddc12b83c303d1032e1dc87410b8e29c40dc811301960fa437981a70e9a0e141c085990c32397416081310d291d063a083b882270fa4089857d0aea1f4428f4753838e19a2229c069224d0ee60dc8a91029329c403f874d0dae1b541c2837b06e6186452f86670c8e05242e085c304ce071c1888453054715f42ba847d0a3d052636b86d50c32192452f8a7100fe08ec36c857d0aea0ee451985e107ce375c15187530a02147c0a483051bee01a489290ea8ea71b5430c837b06e61a8418884538d2a383a151c1b5218506e603f86d503720a8c2e1875308a6186c51986a3041e375a229c1b905461d4c2e1859b08a51d4e03485c300fe08ec36c86d50b36178c2f0821f07ce08243aa90e521d61404350861b1c0d1c66034871885470a8c70744a58e9a1b645d643b98e9a12941dc85988d5b0c3c52d41b9854629c471d85c30db21b542f185e1080206e43c345ad83ae2dca151c37b06e61a3c15186ad04060c442d647378b8216622d6c59b0b591c665ac83d08b5b29c4101807f04761d3436c86d50b3a1cdc7198e5b00d216b43608e530b8217fc37d840507ce0f442f1879b043e2c8a2d6c0c70b5a1c6239bc68f14e2161c2be85750f421cdc28f86950ea606d48c18a351b3210041e186fb0872365c3c58da28ea71b5c36a89730716193a39bc6d90daa17a41c58a3a8e331a3c538857d0aea1c643f5851e8d2b1cdc34a47278e9a1b641c283730b2a06948648267086a17fa356c947034e1c9c00846958d5a1a5452147418b8e262403f4727928e171c03f86d90daa280c538868f1482251c03f8a5b0ebe1c9c0b047378db21b5c36a87370d2a1a4462b8c590b762d7239bc6d514421cdc2dd8b890d262d6a39bc6d70daa32ec3498c548e4f0e041b9875904ae0b3c4c087ee8e331b5c65e869518b51c261bd837306211c063a6838506e6074c13342c180fe1b6436a85c70582178c107870085831a3c538807f0e9a1b6436a857d0aea069c2e385990bc6083c160851f09060e42380c6950daa1c22160c6d5187e31d43498c7285471c042cd859d054611bc40182c10f42369c3798dea8583166c2ce87190e4e01fc11d8069224a0b02151c59b0b3a1c64393868f14e215f42ba851f0e6e140c15147378db21b5c63885ad18dd0a8e347807f04761d3436a837b06e6366c37983111bc60eac6228c43080a0a8a393c68f14e21b542be857506f60dcc7198d990f421bcc28f8311187e1c26622869118851c063478a710b0615f42ba859b0e121c64538859b0e0201fc11d8069041a1d5487282c10d5e200c28183d48e331b5c36a87190b5a31ec3498c7c8e331b6436a80c70d2631da160ca7100fe08ec36c86d50e3216b406382c118ed1c66538807f04761b5c36a8c7b18fa0b0634886c105811c2671987a10a3e1334504877d1c251c061f4868f0b0615f42ba8deb0f42147c26687a514111abe5388e370e9a1b642028bad1cad084e6d18da90bee36b20dcc74d0daa0e141bd861b0fc61a8c1098238819701fc36c86d514061d0203fc6af0196171403f874d0db21b542cc85e107ee06e2357c0cb0b8a01fc4d64631849a00a40e040cb80fe1d3406581a7151d189e2e38231043116d645188a90bde223a2b3c8cd0bda2322151c0690fd108fe4f28677096d032e3a6838106e616d432886270c620b3c0e8823f0d82159c703807f01961b6436b86d50c8e19241518991036a1eba318c74d175e075470185b50c4e37fc06586c1128e1e6438c462780fe1d3419285990b86383a2dac07f0e9a0c942cc85c31c1e382c065807f0e9a0c942cc85c30afa15d41c2838106f60dcc089851f1b6237dc03f80cb0e9a1b5c33384b502262ebc6fd80690a06380c071847b0f5a1e541ea875b21b50c1e7268e510d820c1c20082a280ff01fc2b3c59b1bfd) (q (ReplayFast.packedGroup 6 0xf641f883e087b306840ce85d307b227d40458b1b9646344c0328d04950b066c0cf8c2d1636045c5424b2380c2017c69e4ae79a2e29a602f8d3e93eb06840cd80b6890b2c8c5348b330b0a15dc1bf81a1033616241c1819f16de017c5ae8b730f4a12140ff83c9170e2e1428c8dbf19e238f426781e316ce27d408c8ae6970b14645c24b878a3238525c2ccf1076e38f2242c1a103362ccc5348b2316de017c5ae87a516e6067c0038b81016a02dc0eb823b080a0f5c50f805707620e4c2428e15223236fa5c0c1a1033e01525b9c1a1033610a405b4b5d8a323522591cb2314d12cce5348b3316b92dbe1bf837907060dc428c8b7c96bb29a428c8de096b706840ce808896b32d6403480671a792d666ee80651a892d5e0d0819d011529a60cd819d06f20dc45348b5700d22d046f04b57833606741bc83711c4e2d0607484b713e52ce65a08b3894d337d45ab8a690aee15fc356851e96af018c68b4b4b86f20dc41884b4180d2018468e4b399a26018c6ee4b3386fe0de41c1837100c214645be8b23834206743c84b0b8ab20d440c34b03864e1ac2574c1e31b392b8e0d0819f03ae00f402e8cce95a302646824ab585e6074a554c2f705de074a552c237037514f60ae853d02fd2a4602a805b08d21ca2547c96d022e2502546c2c71b7529fe015840f132929f602d805509da11a41c444d7850a115c30744d389ae15c42694a7b87e60e3a53ac4f309d60eb2538c23504660ae2533c4210866299c1c48a6d87820eb2322c3350c8929ae21483e094cf0e8c503838f0a7e0e424e5c98116de185a3c3c28d0f0e26043bb464f8b4a272a189c3130c9d298e2d4917a94bf172c21783e094a712f423b4a4581a607b414881b6948316940f88325028a094c5058261148201fa521c46901b1290652082f91415290602a86ef022528d651a8a3b9476104420a906e947742042079074946b3d947ae840d1ebd08663c3822f043128ce11785e4944313e450ec4f507211f462e98989037606dc10d83290fa128662ad8389141313b44db4a07870e15841c884eb0711280e1c983e3071e13cc2ae853708b60e224f8c5d307c212e41d583af0daf156c36b49e588ca036a4efc2f3059927562818b40934f086c10c81b70376262419489a69383173410c49ad8b46180a3e8c5d30fa208644d3c35505120ae22a2c54502fd26462a1817e931306ec17b81b683eb07d4505498188ce185a4b9c3350ed525760f88930928f169413181d4926306dc1988a0a9013140c23d480789de1a32401c5ab03a91ff6099804a8ff7140c3e547e98aba1584247416d84ae17342d287e902d91fbe10e832b04311b5e27686d687df0fbc1e083888fd716ac10e87e983a208641a982f10f851f661ad8563031d1f5e1ab818e8fab159430447d18ba6086a3e1c28f06560ae23ddc46707911ebe0d0819f03e201523d3c1a103361e9612b80b48f430194375479d8f3a34fc02f82311a2d1e760d0819b016a06840cd80b7041e002c00381a1033606742028799226e345c0318df502c2146421485011bf237c425e91128f33363c2ce8dfc8f1f06844d0819b12da1e2c08b8a7b06fe0dc4168478b8342066c0cf8a751282026c4ef4789866a176432283928f0f11742fc877d851a185a3bbc5ab07551dae2c685e70bc61d8e23186168ebf13ac3aec56107111d6e2d086668a2f145c1f147598dce070a3a9c0db0e9b0a2c10c47418b9e0f8a39ac6630ff91cce275847d09a11c9e17f868c8e1f0fc45d5470989fa050a380c4fd0d191bee30f91468def10041c746f58a7214fc24646f3811e022c14880d880ff01fc5c046f180fe2ba20bec07f02f91b6603f8a628daf01fc37a438780fe0e1a36ac07f2281162e03f8aa8871301fc2c542b980fe0e2215bc2b906ea0ada1ccc4bb07311abe30b828d0452086234ac07f043207440ea822905e20e22332c02b0739196e0d3914c8bef105c2ebc1870dee1e9a2d7c3510d8d04a65a287230251164e2ac83510ed9161e54f81171385160e31180ca8afb187c0654575a35e1b1a25bc0e90a36057a252c1530d45121e04d80990e3112062ca85970d42056435143e9819e015a1dcc5d1061e086a1c2c173096e28b43994381873a0dee3fa84e4827f130c163813e86e72b8c5a5811913e10c1e2e88734858305dc04742a3a20a11e2113c0650151084e0c0823b017907a638780aa83732c2c581811d13a905be1d88131881e00ac86f8720822707c402d40ff82fe0572065c1a722f1031e360865a80ff29c46fb807f0262251a03fc07f0226032c36c86d7070a0e04379877703f216dc2d985af171901fe06380ff022610d46a581311bca1ddc6e280290de60e141c081f91b42019c2e0840500fe08ec36c86d50df6178c1f3912903721e4c86781c10de22ec2098c1130b82031c07f840500fe08ec36c86d50df6084c2f1411381960ec4089838f00fe031c393874d026216642e18401075a03fc2c38a710aea10fc059839100220a8c3af870902c1052689284e48263032c1d88113071e10041f3807f018e1c9c3a683ad096a03fc202823b0db21b542c985e3043e1c641c88d1500221244240806301ba2ce46f14113818e1d3406583b100fe0eb453885750db21b542be81a70b8e1bcc08985990bc6083c098814902de368434a84870a3d05be063874d0196) (ReplayFast.packedGroup 6 0x8dc60d4cd9852a036266ac4bf16691ec616387b099a303947d64bc38c9207d45e14ccd85e20b3a065c61b0195332e02d8057198b0a540fc4cc3801e2cea660c00f197f170c1b14cbd8dce43f265dc6b70c9932e601487a0978713d434547b18a062f0c3d8847a996f0084099812c996b171c3b84cb3845e06da658c0611da132be11b8be3195b01440464cab85fa454a654c503168f019c5a34ca781ca3cba652c0e51f85328665086e494d70eac53583ae8e4b01943924ca381ca3eba650c723025d1bce2a186f2828b1ebc0a247eb84b217343f54c9b848a1ba43a487551935302e2e7917a94d72dcc2148c0b14d5327e0728fb4993b091464dc20915ae0702554c0e51f0d257628583de828b25740a281f1064a074c505828706b22aa415c4c99858e070a64bcaa900fd1ff601087fc992b0ab40dd4c9384ae1faa648c5a70af9315e0ee802919211c960148c568df30b1c7d9467b81d23d8216ec2dd0e490eee33d86f90775100e1fe840299231b9c3184433886610841c44c8f899610cc1d74c8d81ca3e725facbf500b1322e28e83e2991301847874c578dd2315a643cd170f3a2d6a642c4110e35314621a82630c9e321462880b8990b10d4131864f017201441d547e7974e097421a815501791ec63d887e69907008473a4c8186b2099263fc3d70eee1b5c60044c5898a0eb263ec02f076e04cc0f1804a98f7078c0e04c79892611e263bc2f50d19285e2078a1698eb03947d44c7381d241f2638c0e901ca3efa637c0e51f152f765938bdc98db00bc635c98b0fe531a686f83d098cf1e6c5cb4c6581d23c42631c7f3221a294a630c0550dde016a337cba704ba10bc3374c5f8926294a62ec05f0dd1316e27984f707d1316628e83e498af1d5456d4c5589763122629c1d505e20742628c2951885313e8968b2e989b033c02a4c4b83e2193a624d11108ed311e25e914f0fe5311625d839e988707440ea82f1040130fe7fb81e31fa530f60ef8a58986b00bc61a4c3b819e0fa45f9cbf300b130e62b7857b087130be617805496f300b45bc4c37897a00bc1d04b79848a2de261ac4bd2222294a3f9c4bd0fe530ce12c81d4986312ec1d04c2fa2d6050c27d8058985b15bc2bc84ce8807100c1c44c29896a3002557c089155e023a612c2b306660432611c4f122a530860718c1f897a00bc8894c1d86520aca2c9c1930b25306e0a8808e96030d4c15c4ac583aa2b140e84a3786a60d54401475d87ca2e143ae4a3197ee2bf408c8a3093a327445808117146d2746092811d13a130561ae818e98270a2c06c47ef84b21fba608c4f100b5294e0718a52981f14dc29f83e28cbb077432e4c0d89ea1a1a32ec02d058e070c3e7865c98171b5c1f24bed851a099234ac5c70d29122603384888b271b342c9413989c604e2308c1990c2129fe0338a7e83d301940f446db867e1b6a392c1990e4929165228a418f5e29021f7c3bf07dd1fae3f588029407280c1f04b4581be2d1256ac06715a9153e0cb854e8cef11645f6460f850a19da13cc2790c1d12161f884848ecb01a43b2470780261c1a37dc5c90df51d4e5d587528d571b3c3554bdd89d22f725e4c45717912c0e29a8b0297ff17145ff41fd89620e420fdc1fd06fa07ea603c5c90a4d1d7e117875e82db05b44a347338ab61cca28bc5cf0a2d1d6e30f875a980b00c40e04b7b8b4a2dea359c5350d65300e2e983e2980316ac1d74bfd8b560eb2393c4f90e4d1c0618087008e6b13bc39a470986021c225fdc5d304392fe60d1913097eb004402b80e517e70bf40a14bf1834a45c25f7c3f10a092fb622d838e97d70dbc1be82cc8cef115c064867717912fa6261839e97cf1afc2bc868c8a7714ec35f4be5850e099234dc32f0d361afa5f1c237036d1b6e18a82db0db5183e2f8860e97c316341f6838f17bf116c1f04bdd85da19ea392c31704fa1de209cc0f10272125c3da87248c230a1422b861097b718645e64bd98bb217fa5ebc5a90b312f5686a8ada97a3066c0ce8160979f16843b84bcd8b421cda3fbc42f0fed2f2e1c1837104ca16941354bc9850a18324cbc99702e52f1e2ea859897871b0432f4b198b8a0fdc1f1444388860f4a584c41104961c624f3c19b033e279c584811d163116be2ac85ae978319a44039144977f0fcc53983e314d61b541c74b05974200c43c2839c8dbf10341c8839307620f9c36f8b04977b29d41c44adb80ca2b6a0a3c2f9020e13dc0a34bb784ae07422fac24b0be92ed62a0833b020a05fa5d8c05b01b12ebe2e983e097570a4406d4ba9894e12b41c44ba78b9a097410e4ba180621baa5c6c3ad08b60eba5c4c33105612e1e19c8287047107a60f4820c970b0f8c22c83e496df170c30d86b70d4d1e2611b8aa5080217943c485e696cf0f0c1d64b47803e10445024a198a720e442308a18934f0fcc1ef414f8462296c0d38401029e023a3afc5c7134d1bd622c86230dea188c5a3875f09191fde2e583e48d33038428184790fee1a62242c70f0aba0f8a003c57f0aee121423780070a3e2c8c59c879d07712c8e0ce81a1158d0f661ec805f00ce34721eccd4500c63412151d1170739001e59184850a020f642028b6709220f5c0058007071e0ec41ce82a30f012d9e5d083d896bb0ec45714b33834206740458d1a964737c41ec83d707b629ac5ab8ae687b3)))) (q (q (ReplayFast.packedGroup 6 0x25ac49f89570486028c6db81c307ce2d5c688807b071e0ec43328785022a1baa0e1c37f033606741bc838306e21ee427283050f2a057406e80e50dc203b46b1413185aa15dc2c4843b06e22f945ac876506fe06840cd819d06f20e0c0cf8ddd1b5e376469e840f026225ac49f8ae31bb2103c0ce81a112ae067c49f819b12d6344c302874f00f60e3c1d88115160904c6511840f033606740cf822b01322a740988d1300ee18145874131881e00c40d0819d033e022c1f3813115aa1c841d8803f0f263384867805d03ae04740e14a23881e06840cd819d033e288c57c8a8d15c7022c1f3811915a92a360d08987033a2afc689807717a618162ee86048ecb0b546ff821f0aee0dfc0d0819d06f216241c183710872099c4fa82370eca37746f38daf1a7a344c701824d157e261c03b8af08ecb37fc11b85770b120b5421c89f516b20e0c1b88267043e06840ce876516ee2a3470e8dc91a9e34a4207824315c52a365bb838306e2099c0d0819d1c062a3469d8d05048a2b8e55f8077130d2a361c1837104ce06840ce819f151a082455f8a23130e1d4403b90d7219e344468d8c0515c60ec433247658aee162421c819b033e38446dd8e2f1a8a10541268a2315f204543b24b779bda350c5848e1c95e30e0c1b882670aee162421c8def1bb91d960cd819f1c2236ec6a28415049a1c945118af9022e2bc234fc3050ec90b5616a8e0106e2382c0498be51bfe0de42d1869f0b822e2c31183110c022f442ee848307251a7e6ff81a31c261bec2d18dff1c2626142c2857706fe0de41c1869f01ca134415a8b770759384e2bb83790afe0dc4188851f17a1382e16a8e0b1a7e383e0d0819b086a02da705c1a103360e0c1b88267016a353a16ac2d507060dc42f582670342066c05a8d3e978b078c715469f8aee066c0ce857f02be147c34f8cde9683066c0ce837906e22d025bbcb7714150b565dd82d50b4e187c5e24e07971637fa5e2ccdf1bfd0b562c485eb0706185c16a4bbb8aee066c0ce83790afe0dc4188878d97a2147c074815c85ab0dc42bb85eb151a1624049843f0706099c1bf819b033e0b543c68a2315f2045c5dd4a8d86fe0de41c183711c0d1e361bf837105aa06840cd84110f1a38d45468bc49c0f092c1268dae9c0710342088d429bff37fc1c1837916ae08e26ffc38306f237ee20082389b1715dc0cd819d0afe057c0ae830f0a3d35ae30f8d6a9a4b07940f18d8a9a1b34342ce8d24854306840cd82a093072d2c5e8472d81c6037c6ba42a185421cb44c180a512cd1cb60d0819b0e5937de2bb81a10336162405a80b704c610e234fc577033606742bf851f0d3e05726f9c5850aee066c2c4817c9bdf37bc70e8d43161237626f7c37f03360de41c18371033e37b46f38daf1a7a10441268ad51446046457c4ded9bda353c69d8245081a1c626f6c40f16121c641218dc895e3000c0008af09bd712a425783889bd30a3c0ff4de58a7e12ca6f1c57b0791377e510868a94ab13d452a4dd79bae07541ae82b89bb713d42454dd783a60a240ea410789ee041a6e8c29501b5373e7a38f4b081a3d126e6c4eb0a820e223fcc2f90206050a358c5510d261b143fc86b0845b04141164773879a149438185078ee6141a6e0c8471b8200426e5c58d0bc137160d282cc9b8320fc1028840908f211c0084dbd82fe15142a18392866f0cdc11c4db9852208e26dac87b002136c6438801090f321e40084dad81021ca26d5c1f3036d31760148c5c9b530fe41c74da7897e11da6d1c5ab02892b7e56f8a5298470bcc6114da185e6454a1a6c34d030d366e03080190db936660f183b7027d2c061778b00946309140e04a1b84a2286a3f3c7e7002127464e88a30820f041c0a14d978ba21aa25decbbd0881364e2d485ab09a5363e14b81b68ebb303c3ae476b8ed61662097d10b025d362626984d109da0eaa3dec62b0f790b8e18a82e29b0f11ac30b42e385c629626c1c61d091935fe27c86869af7186c326864709f20bec3454d778b4610c42ff40fd8266005407e4d738bca178419c85410d7d35be30e84a109151d76275875c9ad717243504d678a6e13ac2ad83889abf191c19a82b09a8f351c1c84d5b86b60b3a6abc4fd06021a2a6a9c1a503463f442ce90209aa30c441ab815e9a97003c0bb815e9a8f0e4c36b848c9a73234446a839711b12cfe59f815c9a6b090c1269052955b45245564d318aca1102696c2af141531f62148c5898a3005463e4a1780ce285a619c5a318a104e629781388c231b4c3084bd7834a2f5a50cc1a722951ff600a87fc8fdf28641c947a78b4a30ca225c5cd0fdd09e62258278890b1714242416d8f4e05b2695c0cf00b1349e1218f3e9a4705dc0ae4d1f85f20aca68cc51307c9298e0d28a629a2b068c3b842198c1208643004d0f8c36170c5f84c938f4e324a65ac1a71969342e35b86a09a07109c2904cdf834645a234dc1a719bd086e117821b0bca178c1fa869a94d710a45354d0188520eba67fc6b723210aa635b85e283eb0aa40fa4cfb806211dc67bd10d073d32ee30d8cba9917173c6454c598b9e3162679d08517723c62677c195032e03ea675c4eb0cd9307e281840d183d339e2e58bce8cdf174c3374ce38ffe1ad266fc61922952f5e30c8bd698371adc2f047b1897e1ec258cc06700be3c3a1fbcb1907ee) (ReplayFast.packedGroup 6 0x6840cd819d00f625240398a9a80f706840cd807b00e225a259ecb07002600640d0819f167a1f6c4d48cd6967b16142bb84cf1667039c6b44b078342066c0ce896d00e22a7a52dc1a1033600b40108b050f4a3372506c05d16b526ce0d0819d02b6022452d805c927301f449c4933834206740cf893d136601e449949bf897a26524b0cb0712c124f60ce819f137e06840cf8a0d00ea24f2583c1a1033606745838a9b00ea25a2583c1a10336067403e807912912c16010802719a52bde25e863895e7083c05a4acd8342066c3758af10f3608ec1ea840501752a5625f863892c306840cd819d15e62a5403b8960957f009c03081a1033a067c052809b15e22afc08a8af7127126660d0819d13322e9403a8acc95c7009c030819d033e083457881e90ea204543858227160a01e45714b05833a067c4d9807714192bfe2e583e095f3140461046ff804e01840d0819d033e1bfc37e914921aa1b74053820b157e045457bc07d12652bc637490d895d306840cd819f014a027449a4ae380ea26fa55fc1a10336067c4b4811512792af6016802f1b6d2ab670683d303360674280850302be03a46fc478d8aee066c0ce857f0f192a5e55686e0951b007431c4a238b8a179a4e0c2591381128e0db8cb300b9039e07384a28c47066c0ce862302bd259e0cd819d02b919ce0748519012d160e02e80888afb15f43f185831b66081c1bf8371059a1614346819b033e37f47028e090ce62c1c5268119185515f62be87e384360e0c1b885ab0b4609b418347998f322ff42d58582807706840cd819f12ce00ec49a45838b0a15dc2be85828f331e64659837f03420e0c0cf805703fd086e0d0819f144627d410d87e3074a015a3f1c1a10336288c05a825d0b120e0c30b87a50ba20dfc5c0898703f208bc1f885e48a2f0fc428b421b951a06840cd8a23016a09742c483830c2e1e942e8837f1702261c0fc87e30436196a546ca230342067c3ed45838b061342524c5a71969288e0d0819b0f4a1e641c1837f03fe32ca4c3c5770342066c2c480b7130e02d24f9cd07018234ca172c2e50091273e68d80191ad9266e20286648dcf00c43738c04930f097421c497d92fa34946e1497d83b62ba24bdc6b70c9125d628086388e9f25644be807d1335070e0d0819b033a070c3a78975172a01d455e497581320274587494f800e14044a749638c2e17924a7d0eb07aa10140e147b9834206741f381c30122344a239c3e708e5188e28e86228f1f1ebc6ca859d1c311d962e585cd17751d163a28cd6894706740cf84a302191d2e1f8838e8e8b004c6834719a1ae2cf2311c19b033a0de41b889f28c0b005400c8cce8bf715dc0d0819b0b1210ec2fd80b4838706840cd81c30c0a188c03e8961014a25d2311c1a1033606744a780a5129118160cd819d00f2026c03b8a9483870a8403b81c2854306840ce897b00fa255a061c61f19bd0176150805d018616a46ff84c119be384a260c6210c3e384a150cdff03460b12061cdff03460b1402e80c31bfe068c10f81a10336384c6fb80b5016e16ac11d84051352004466085850afe12cc150448786fe0de41c183711ae2114c8ac439f897a130c72240ed99da04cc6b840c3977637fc02e821f0b0a15dc1bf857f07060dc416880c30b56200c11d826b0b92261407684d113523004259840505430e4c1f38dd50e3237d2061c371177616142bb8589070610ec26a82a104d62f2c2e480ed1be22d646ff805d0f5e00bc6fa8ce51a7e38246fc840f0986038c3c780c313290a866ff805d0f5e37c469f8ce51bfa16142bb8589072a0edc21d83c905410e765268a490ca629421a0c01505cb1bf436e42d583461bec709823d8c422f32103c2c71c1104c60988e111c063872098c40f082a38ba051c47d072501766d982d500ba37c204bc19b033a057a02ec05d1bea06840cd819d016a02dc11d8405012e028c0af40ed8c46381a051c501033606740ae830508a6375204bc05d0342066c05a8765016e17ec20285fd047637d404b8dff0aee0dfc1bc857f01d2028c5e885010a3e1f8c07282b51416075c3a58c0481470dfc1bc805d0342066c05a8765016e17ec2fe80e9080a08ec0188df5012e37fc10f83051c2603943f182b51416075c60287490e8a1e0c86a83a1040e12f46f0409780d2375202ec0971a8a04c46dd824316b2087c10480971a8a04c46dd824305aa3844015837117ca1d4486b90cf15ee30140eb805d178a33b202ec1a10336067c02e83b1073e047409289ce812f37fc16a8b5906e22f942bb8589087604c469f821f0342066c0ce819f012e103c6db8adb04861d54872823d12c6253c49d82e521d61404051872502be03b40728d6c85cb087c1f38b571a3601ec08a8724847b2b6c3aa90e50486103c0cd819d033e08ac04d8a97047a0f4c1f38077166508f628080a30e4a03b40388d6d1a3603946f940a38a02066c0ce80dd02bd025e10f819b033a028c0e1839d0f721c642728487060a0c641a08243047a025c3c987951b6e435c17280710dc203740ae42e58336067c1158665199206840cd8191033e0ec401f845519ba033402e84c1036a0da41728afe873b070c0cf819b0456087c1f38b5700ee344468d803115b6090c3a890d7219e0e745ae8c048387066c0ce8abf01322a72051c21f0342066c0ce819f130e)) (q (ReplayFast.packedGroup 6 0xdcc0db89d680e706840cd80b7080a12d42c483831c1e185c05a8b730126067c3ed8035033a0dc402e826717fa0ec403981211776048c4e789c7128a285437580750f36046a091c0350dd61b743cd86fd006a0f546768e2b0b62012a08dc3d51a3901ce0cd819f00e6278a048c37f0342066c1b887a5059901ce0d0819b033e24d40ce89af07060dc402e8267139a2ff403a8323070a14bc29989dd07162762038c0390342066c0ce819f0042048c093811b135e278449a89d300e21f6c52d8b0519c22dcc05b80b519da0174202823b08a62734182807512ce26cc6674071804e06840cd80731a862e0411280b4807337c40388039033a06843c88b731636067c3ed8b050ce604fa038c0390ce601c46f88091027f00d45178df881232dcc0ce81a10f222b9a038c1a1033e296c3ed878e807306840cf80390122086c03880ed804e2c143ed8d4280e30244038819b0072067425b830f17a2001c6b4872d0ba2069c01a837f03420de40cf86dd1be21bf43ed87e30f3233941b183b1159e0ad43fe82bd03ae282c0e9897c812300e401a81a10336067404889cf167212dc076872d027e1bac3cd80b7080a05f61ea8df4827f06840cd819f004202dc202813f0fb637dc55e413f99e21f2c67640ed86fe06741bc819f182e039408684b113520aca048c19d033e2d640488b3301da350c6b68e15004e039408684910a9903b60d0819f0fb635a45828b59033a067c072810d092215346fc4091807237c469f8dd5033e06843ed8b0516b20174076830516b60242076c03501be1b7438f8ce5026604ac6fa86eb0f360f540528af0812300d45ac80df033e06843ed8b050dba1bf4375879b0f6601741c1837117a2146c6728133159e0af40488e271a42253c0608bcb04ca01140eb81d2812337d423990ea80730d946f8820101ce00e46b48df501ce03a404b8007033e06843ed85350f2a067c0d087db000e0f541e9840507ce33940038133159e04fc69f8db30f16132410340398402039c6b48b5900ba067c0d087db160a080407480e701be00e46a280ed012205f45ad8d1c82fb067c0d087db19da039c07680350182250436e84c90e661bf42968046812316142bb81a1033606742c4819f02fa27144a18a1300ea347201cc37906e200e41888bd08073037c01a819f03421f6c5828b590dd61e6c02e820107060dc422a8133159e00e469e83d507a610141f387b9027e099201cc20100ba2d6401a819f03421f6c58286eb0f3611540ce838306e243ac1ea83e7080a024409f82650cc213242438745168e00e469d4661834206740cf89c3128228443c5860580ea3412243c5a306bd04fe09f8c010e660e4a22ac19f03421f6c0ce838306e2334c67090eb07aa0f9c2028411012233e466785a3129e09940d28c010b822ae21b2c20101d2039c0d0819b033e025c4b38007060a0d9422a87db01da02dc05a840504760f5422987950a6a121c06f86048a6b00d452d86e109af037c6b4445592ce0c1404b8007006a38446b68df701be2af45668a1f1bb10d966f88201033e0d9442882c486cb06840cd80b701d2025c264873307460e42100c5850aee0dfc0d0819b033a0de42bf838306e2067c28f8bd1060a1ebc2678a0d13c227144a182010126384c05b80b500e20e8c1078a650112284c5458455072201d41a8855906ca12446838d1d1a5e2df429a8698840328340cf81a10aee16143d784cf0fb615fc28f89e9160a08046a28a8116b2018c64342018342067c4a1819b13c21f6c328857706fe16241c181850306026c04c8a7714520e8c21f8a650bd617e45438a8b227e203c3df84d714f216e44ff8a890402198401d454d806a038c2a68474950300d46a48a2f81c618e2506c19f034215dc2c287af099e1f6c2bf851f17a20de41b8831100e235a44fec13319c91ebe2bb857f0a3e2f441bf819b033a0de41b8819f15022c5c5698117184e0c4416680711ad204cc0778c0919ca1ebc15849e98b0a15dc1bf819b06e2067c2688a81162e045c1688c268f1f2af43c78072939f086c5064373939e0dca4ebc97d19ea336c0ee8cdc86e7066c0cf8372939f273c092811d22bd273e0cd819f13fa045c57647458e8a37224c7c19b033e2a14092811d13d11d161638e548c0b00d467080211409128e1f885c50bc104fe2648c0080e700bc0108ce8806b2c8c01a407181ce03946c54039858e355201ac7451a2e006401c803500e62cf201cc13f1a2e1d1401c8070827f345c00c87450346000c00081a1033e039c3028d790fb61ebc2cd89cf1ac236042508b4907220f9c1f883b1094635c40eb8c69027e10346c28bdb1af91d16686819d033e006400d8d5d1b3a166c6d284b1145d181630287448b0f16142bf86210c3212ca038c0190026335c3d7819f03421f6c6b685850aee0dfc1b88d75099e12f42c382cd00e100e6009803906fe0dc416687af19c900e60cf80e7002616142bb81a119ca1f6c2678587007201c60d0819d158601c44c745878342066c0ce819f024a161c0388a8e92d31f6c672407b8922318a01dc1a30b4228642cc85cb05a900d601a8d1719ca2ccc0cf81a10fb616142bb84cf160e00e60cf81a10fb625a201ac19b033e00ec01a803913ad01ce00c801300e60e2c03d8b3312d337c44a4c4bd1bf101ee0d0819d033e1f6c5178cd680e7) (q (ReplayFast.packedGroup 6 0x25b2091c38f076206840cf8115129225040ce819f138601dc5374115800e00d408a81190dd61e141cd403b8b0a15dc0d08191033a16241c1837100ba10ec4b08123038606140c18131013609942f58373022e05f426a84cf0ca2130401d80e7038e25e44a68977088e14cc331897f054a1b4427487c70d91071e328817d12c20dcc08b81a10322067410a8955131a0c8c0e3866312e226744cf82e904f61b4450042158ca20dfc0d08191033a0de403e8953038e198c4a5895b054a0ac4174827b0da21b244a88813063a1de20bec96106e604640d0819d0e9d012603880ed000e00d40cd819d072a00e42808161060a0484150804901c60b5410a839500721404090805d12c200d4076800701c61bac3cd86e90eaa08ec04c80a503860dcc08c8dd5033606741ca80390a0205841828007041637d400381a1033a0f4403e817d12b10b56003803501c61ba43aa819b033a0e5401c850102c20c141bf83711a3a344c2818d2f15e2448c11d824b1a2234a40d288030df60b42024c395007214040cd819d00923484074815e80930a841ca80390a02048402e819b033a0584182819f03421f6c03880ed000e00d42bb837f0b120dc44b0804901ce2d241b28cd719c233f406f8abf0b3e2bc40918cdb0476090c21f82d519ba0b44401436581ce0e5401c8501024201744b082a1033606740b0830500e203b4003803501820dcc08a81331aca0d9457843738342067c49e893912650d96150839500721404090805d0476070c0cd819d02c20de41b8831102fa2e3a024c39500721404090805d12c2066c0ce8161060a067c0d087db01da00d42bb85891bc233c40608abf0dfe048c571843f0476090c2d18dbf03a2075c88b8048854301c469f41219916260a076c1a1033e00bc07640718342066c0ce812102be02d411d80dd02c20c1410d80710342067c010826b12d237da135c021005a06840cf8abd0fb6337210dc007006a08565788dd4840f06840cd80b7080a037400380351369049e0718df8824706744cc82a100f201dc55b4121968215dc03885890a0200e41ca81a1033602dc21c80b50bf2048402e8e130d3a17a2090c3950b0a15dc0d0819b033a16242bf815d0f1a003c07480e5016e02d41c98439096617f42fd836280e3001c01a85850342066c0ce857f07060dc43398c8b14be27d420289830a020f6c01c802f00e2057406e80e50dd602d41c9838f0f0a099c25983b117ae0e7c1cd407199162d2a003c19b033a0de41b8800702c204845ab807116721d041884071800e04845ab80711806261c1ec4121800e048c5ff81208247048c5ac83f31635048e5348c86824301c44c3812080e3066c0ce800702be05840d08123016e02d4707842900e2048434782570122083c10a819f03421f6c07280e90b0a15dc1bf83790b1215fc1c1861703fe178c65986bf0562049c1d38cb509a106e60cf81a10fb603941bf8379070607fc0db82b1024e05f61d1838e8247048c0be879d00b905f60038bfe8247001c0ce81a101122ffc1ec407182420c3c71c806700c601c2090c1a1033a160c59c40718342066c0ce830f1a5e356457980888073066c0ce8071000e057c07280390342067c6f88d690fb627f40038121033606740af80e906fe06841b8819f128627844e28a4b012a01bc166817d02461e9470989cf1671048e0d0819f000e250c0cd89e1012a06744e2806f02fa048c5ac417d834206743c88b731a0904860cd819f024a04744f0407387e20e4a038c071007201cc6f8411b806a43d408d4073896a01cc08c811d0242068408e8119033e1f6c25a837f0342066c1c1837103fe0b344b28373007a3392090c19f03421f6c2d58bfd180204845b98d0302fa06740d087910336287c07281b907ae0e2c550896f162a03c44f98cd683730394339837f033606742bf83710cb60e4c8b285870c4a18ec31e82d115fa2a644f380ef0d5505f65b986730b5606940cf81a10fb60dfc1bc857f07060dc41358803188626a41688c0b06222f441eb83db072634548b24121980210140be407380e604840dc8207080a086c0bec1a5002200d406e86eb0f3605f210dc05d07060dc4132819f03421f6c1bf819d070607fc04481b713ae26c449b89eb13da457c03a8ad0840f01740cf81a10fb612d41c18371180209945ad837f0342066c0ce8383033e07fc0db89d7136224dc4f5822b0c0906e60cd819d040e2ffc0ae800f01ca1c3c25a867307b60f5c10c83ad033e06843ed84b506fe15fc1b8859903720e4c16691650c7a049a10cc3a5071d081e0908bff02b6188a090c073096a048c6818121040e2ffc0d38548840f12d460085d30ce6066c0ce8bd102ba0f5c07281b9896a2ff41bf819b033a15fc1b8819f17e20e4c8b285870c4a18ec31e863705a227440dc89b9147e29341ce8a51149e137417386930e5d06e625a819b033a067c092898f135e27640dc89e70cb20d2c18f85330d6104861c18371024209b45fd420187ae0e3a093c37f070607fc1b98a0b13ad048e0d384b50aee162409187e30ba20c1c1d78363087e09642be4123896a067c0d087db0aee16241c1878d024216ac600843f0eca096410c8c428243069c1bf819b06e2067c166801102b627840928a4a80e7067c0d087db096a0dfc0cd838316e602d4039821b0f4a02443c681ff041e) (ReplayFast.packedGroup 6 0x2dc330858701c6143c84745878062161c2c48f19019e3aca106c5950b2208ec12280bd0faa426a01ac5910cc60ebc83c803103463ff416e865b00d208343a890cf180a075c0ed8eb30cb601a4106875121ae068c7fe8597001e19cc01a908e8ce7038c3f98587076234ac78c466385ba196c03481a30ab6158c05e823b005a3ff43308305041a1d44867810121291986007816488a705941ecc00f034e0d541ec42dd801e06942ca81a70b220b742ad85630cc2114c13446619ed216442ca86090cb6090c462841121350b7616e8591075e41e216ec66105ba069c0d28269001e16542c8855b0ac6114e2ff828d04ca0d540b242dd834e069433082690bd6165c0078f69081e243416e848f07ab12f484742dd881e08ec01885470cb601a40d285010abe114c1ea891510fe0d0c3c9879b0d9a44fc169870b219e1bb440988e70152301416e8ada8cc3196c33082431ed119862ca8591118a103c20686091f0518de2cb800f0c6d12762cb800f093a122a32dc1a703463fb42ce90688c7b23ac1cb88e28c770a24132463789e613b424546238b2e16542c88bd90d4118162648591075a2dfc2b0841f883e04fa2fec401072517ee2cb800f0916156c246458983b6005c37345878446006c88f8bb281ef03dc07a88388b0b24b448d862f11b9160e2cb81a3056e0be46af457f834606940fd457d914622942dc88968a97003c0d3818b02be02f40ae851506aa150e19783108993165426485410a7e152c2a185e68aef12b426445438b2a13242a185410a6e165c19586a10a51152e26485430a6e152a2a6c5410725152e00781628a6b068c0d3832b047114b617e81f88a53003c0d38d5089bb111c1e6841689af06940d3828704cd13261ff83928983003c0d383291aa1121e007815c86d30da43db860688e7014c553445580ea01dc458444f8a96111c3b94443948e0ac2219c1a3034a07ec446883f117222d42cb800f115a192c087862f01ea0f447c781e51f8d100e1bb837d05690fbe2d58c01171a157409f43d982be0cb418843d780d2018477e43d19d0e3ac414f8e7e874f15841c783a588b206121cfc61d0942001a1cec4eb09990e6e2e78a6a800f001c245416f87260e441f3816e87134474602438788b6119c6034007800e351a1c2c007192d0e0e0038dea86ff001c6e64379800e1d721b9c0071acd0dc60038b0086cb001c5de42e9800e375a16ac00708050ae600387ea854b001c63f42a3800e10ca150c007175109ae0038bbe848f001c533421b800e29c210ac0070ebd084e0038a7c841f001c36b4207800e1fba0e3c0070de9070e00387c28373001c50341a1800e1f420cfc00707dd067600389f08337001c5014191800e1a5203fc00700fd061600386f08307001c36c417d800e0e1a0a4c0070da904fe0038388826f001c15c4135877e0fb41c74131800e0ea46b383e4824f179c091c29313010486214870e8237140c221411581c62c943a1847681db2cbc1098b2481cf02145d540978466363a038c18b17350176033840f009300ac4c58664807712ec56a403981ae1ca43a640358a1e123a003c19d03422b1c00384d701ce049a003c03b07ce001c01a8039005e017404b84bd009201c4182897517a101c61ca85770b1211bc4c3843b0b0a133c25e8035005e001c375879b01da0c3c03840ed8342066c4c98d3e809300e404b84bd0076017401a802f000e1bac3cd83e7033606746ea8df521d629fc28080491a7d025e01d83e70072017401a802f000e1bac3cd8df91bea03a404b8501000e0f4a048c405186d00e601d83e70342066c0ce80390a0205841828091004209ac07680b7016a101411d83f10342066c3d28007033e37dc3ed8ced02923382048c039007601740488df08157170c5314091806a001c0cd819d0a021bac3cd816107ce06840cf87db00e20c3c01a8007033606740af86eb0f3603940b08305034237d46ea8d6904363394272823b026602d45748d3e80e3001c5568df480bb0fc401d4049840e057a01dc03b0342066c0ce80710f4a024402480390a02058404b80ab016e02d410781b8809306840cd80710f4a09ac02483950156140402e40ab9806261a038cd3f01da01240cd819d00e202ac01c850102c20c3c08a85031c1904560248df8815700d409380070dd61e1420782a280e301c4055803880e301c4055c501180637d2038c0ed00bb001c6fc84bd027d012600380350ce6039c07480970a0200e401784d70dd601243cd8d3f0072001c6fa840f07a9012607480970a0200e43398395130d00ee0388d3f009201c401a803b1a3601740558d2101c612f40908a7f1a3902ae68d8d13198e03b400380350aee06840cd819d0b12067c33980e708763474683840f01be046c37486eb0a021d543cd816109ca0c14578820b013224fc4ab8115026e0c8c227852880bb012401d8d1b1a26331c03880ed000e00d42bb81a1033606440ce8589033e048c33980e700ba10ec68e8d07081e037c5878af5023625ac54e86e104fa0c8c292914902e602ac4ed87b7048e04d41b44123809200ec68d80710b0a15dc0cd85891a42133c25e8121087634742078b128243012468d84bd01c601c40768007006a25d4090403b809201c407685850aee06840cd819d007619cc09084cf0a0200e43878405024625245888a9f00ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139e420803d103d111682081e51fb509263718139818a04e434382ff05ea0c04277870282731b3c17d82ff11220c0441e80c50346069c17a82d906ea0df434182490272117c22d845d08b2111402a881b112e228c34283d109ce0a1411c80eb00da295a124c6830992149c18082ff0492016c234813f107a0bd437342498a4e1a0c36782fb05fe224406284c9001e068c17a830106fa0f44381810b0e9a04fc06d84cb010609223a6c4650e8b11a41c7452785fe1a0c26482f506020df41b687030a4e1cb42b1813f0e83118c233838e8e5b20f43a288928e071a0441e46cf85fe0c0441e837d06da1c0c367872d0e8211a423385279146206c44d81a50b2a069c45485270bda099c44780b9013a3d923a0c83d112e00fc271881a8e5b288406286868e072884062868706020bd417f8a21099204fc41e86e791261d3436ac5970b2219c209cc13910791b3e22f845b10361ad601f88968d0b16542f240c5818a1a1417a83010cee132409f85650ac204e42c9c845107604944284139899204fc2b085650cf1031617f80c50272226c2aa88a8827304e4291c4df0dc5138e232838e89bf06940d18314864323fc234882a862b30fc0ed81e5205103160d181a706020dd41be84df018a2054426844d062a212c1908dfb107d0fae020884886430c0406284df109a2054226831510960bfc41e82fb108604e42cb859103560c84326838b07561b9c424432185fe0c04062883d05f6210c0d584df109a205422683151096003c1ba863f021e213c2008320868f3e140f18f8a864313240d1817f107203dc03a8ed8862b0c0440a82ff107a0bec42182f5108a04e431284c9001e068c16c837506fa0db41f383210c7e043c42786d5062a20fc04681ab02fe03dc76c4315801e06940d181a70bb61adc4298311108e0cfc18a86e30c22079461f4321902a0a040cc81a3034e0b641ba837d10ae1b3c190853107d620fc11c806d0d6a20044028a2d0ef203241a38093152621021f5c3e70b2a087c2f340c589be04e434286250346069c17f82fb06020b641ba837d0e061cb4448889b103611343a08239111a0c7413e8523113201e4062863f07d5031644884c9001e043c44e817f09c603d4295885d1a120312291c4c90b22118409f83c907160ebc44e820f0ac6138c450886f1152148c2c9474185fe1cb444d84df1036113417a88930e0604e434284c90b221d0444c8461027e0f241d7874d8ac61d1608b886e8e8301b417f881b05f6224417a8893032e18940d382d906ea0db41f3808d07d618fc35b85db113a0c4445184e30a56225436982850e990fae1f588a68e5b1cb438184df02721a1431282fb05ea0b641ba837d06da00f4411882110561d04036874510520234223874f0c7e20d41f5c3210a620faa3a7c821032e165c0d3864d105a1adc2ed84e30a560c4441888250da60a0c3a6c33f16551d1641184c90b22118409f83c9075e158c08b88188e8320840d281a3034e08e440e81ab187d1cbe0ee8e8a8e5b04e40d18ead0b3a3a1a371c1a30dc51c0e26f813903460bfc38188970dda1b8a381c703008600fc40d47038b220eac37386ff8b3a3ab237ac1dd1cf51b8e3718e868d4f145435346f19136225c1cb889e8ddb00f402188268dc7069437146e783463a1c7f883b71fed1b8e74b86d983ba3ab236bc88f035622aa358c8930086238a26fc13909be11941be840101b51a662ad815e89bf137c1c746819126047444f46798cf223ac08b88828cf3046408e88768ce703d4077886a89bf04e434284c90b2e003c2ca81a70b220dd41b68469027e0f241d783930ab6158c31f867882731a04342862509920bfc17d82f50602015402d8469027e151c09c863f0ce61dbc1c584a10962134c34c84df0d62248c08e88568d630dd41be83210d620474425884d0a62111c36a83eb8d6a0fac3ba88008dab13240d181a700da08e40bf883f00fa20e2358c4c90346069c1ba837d121a242429884470d6a20043ba83eb00da08e40bf88b700fa21b226fc84511ca23cc47588e7032e14c422386cf0642137c67187028d33165c0078595034e0dd41b6855d0aca19e234ac0b1152519e635086e28ce7016c42188cf07861284269811d11b104e6342830105fe1a0417d82f502720e4a331c83d037e210232dc8af0102219209cc00f021e132402d805508d204fc2fd80330c4a068c0d382d906ea0df433182390a8a0f0c32d84d30ce619e409c8865023a21b233cc1a3108620fc42880f703563e4425f8f888cc7132402d805508d204fc31282d900da021404185fb00b600cc1e1865b09a6198c339c8e9109e047448b46638cc62194436811d1071198e2978139108620fc07b81ab0f81196e44e883d02722172296c1a5034614b22c4c1a519991566369828314b1154e2a985591249083631782e70cf107a60d18103056100d601a85610aca1574202865b034a069c01682d3041a16243318f6920f21984218830504d207a446381251179198e12182451eda10c47c14589841a165c00780350ac215742478565080a196c0348f690cc2423c12183050eae30da106c597001e00d42b0855d091e1594202865b00d210dc1068661211e426c1828c37048a1d5a2c3c4bd2175083601a857109920a8c83c40358b22198c1d782dd0cb601a40d18ffd20f2083401a83050316) (ReplayFast.packedGroup 6 0x19fc2e185e107fe0fe44b5813e868f1bd42bc834692fb02647bd4979830212d433c8125108925de149861692eb19c46ab49738b861adc30d893b852624ea4b8c28d16c524ee0c186a2926b12fc16388ea845708ac49f8935014a24ea4b7c1a5207e0b7485a415b8b861adc30d86a30c361adc32385c30bc633fc231815b09fa25bc499415b92e2056c499497199fe32ec30d86b70c8e170c2f1832905f60ac44b88615030525c62318d8f0c2d25be29c896d8a2a04fa4b5c5151265056e0ad8153021925a61f88c410e95256e1f8870f090a256a4b3c0e3152925963f583ac92c31884247495b87260e3c22d8382820f0be408349598dee100465743f783460fdc00849578b8e32cc33e8a3292ab090c56d80292265254e2d581d092a305dc0444419884a10641c187db033e0e4a091c6b7071e33fc09185e0929f12ec889457983b607947cc447f8ae215e423f494d83aa07e24a5c30b0d4525162ce8ff08c830cd4320454d8a9a28840628775128903be07780f111ad252614b81f88bab2aac1c8454d8baa153237ace810dea39e2343c6cd16d517562ea8687128b17641c946878c7e30322eac5a10c2e176434385d50c7e0e4a343c5a10bb2185c1be86b70d0d11162cc84451d3916660ed81dd1d8915362cc854d0c3e2f1a2a6c599178e18642ec854d06ea1a1e34684f509f20e3231ac59b1f1d15362ec854d0d7d17561bb837d17cd16662ea85d90b3218d46bf868709ea0e322bac6cd068a15d4171464185f61904159494386a21b12267c5730b02133a263c4c7180e2506231813e927b0fe409f49398032399249bc3ed027d14462e78a7314f6442422d85109267186c2e18d0a9237105461a490981c6307a483c4a11b05107624282a1083a1c3a472c02f17d1045625f81148a4f169c29348dd86da0dd418848b588b611a405b48718a322ffa376c50f0dd921ae1d88ade883f10c420f484b97fa0e9c3bb40b188be02c223bc4bb08ed211e2c78532906b140450b482d8dce0d740ae48278e2e0364412c4650bc920862c091ba900b037c4d54249875e2c341244803826e086c4b981ba86e30ca41b848018aba116409f47ef81c61b723f5c56103091f8e27a8cea8a23173c150838b0a220f8a3efc0df037606dc14e81d701fa2b843fe466582ca057c1968544870b2c7420a8a610cc902c60588c12839b07341c247dd85fa07fa3edc38f072211641c1404b877a012a3e8cc25021d1f2e0af87d702c51f1e1bb837d05651c1e1878ba68e0b1c1438347c381c626d23e0c28b148513862a884e08c1b154430647b999be08e23dbc5c90c011ebe02791548f3b157421f47998bc22e1c2f2479189da04fa3c7c35303851e3619781368f17139403490f48cfb0a5c4c042e785ce19f23bac63f0d190d0e1a1818689c3194c362420d89c20832180c30109fa454a3b9c461027d039e23280e68ecb13f418086888c1b1964362445188a218323aec10516e91c9e393868b0c321932376c621098e123a373c3290d9f0d5409b419184b2173410e85a50f4e0d4c0c846c98b5614ce0e881d3141606dc1c2c359070912663878bff02921d2a17ac499027d09268848373134d04e616384c30259031617a85910b2e031409c82490ae21584338868687d706941f584df8d9e3a5a1f5c67910890d9e27c845b027d092609c84c9144219dc09f41758dda0fac40a41398272137c3718175049204e406284c90346069c2c882ff05f60bd4180837506fa015402d84f91afe04fc32885330c2e17ac1af8a93015a033c11c86e706ce213408b887e86cf0b643648197022e0d9a364c859107e20ec366834b0d920c7413d819315650d9e44588710d9a0d2c1b346e79086045c43a453386fa0db437381a7034a196c13381a30a661d740df8d5304963d0a3aec8c90eba23123afcfd90b363f723aec5ed119914ce7fc8279a0560774848417589be092409c80c5034a069c17f82fb05ea0c041be836d108a233c473819702ea3a5c02a805b1afe14cc477865b04ce22f42f8902a82eb0c0417a8845032e239c17d88cf09be092409c80c5099206940d181a705fe0b641ba837d06da09e402a805b09f235fc09f853311de196c13388bd02ea077437385f11a4e3fa2373c5970b221b9c338465b8b2a16442ff45338ca2239c0d181a70b220b641ba837d0c2e17ac1af88f5152602b436680cf10ee08e41a888af06cf1b2418e827b156509e626f8139018a068c75681dd03d7166c74841758346069c46788ef117a0a0c13c87dd0fbe1edc1b381eb035622bc11c808500da196c472831f01de14cc0ba45ef918a243c2f789148eaf003c6e046cf858e3aca331c6631089137e1248139018a13242c883010066288409f84df0eae205402086cf10911d5e12484c9144204fc26f8033027203142c886ed0d9f1a1c1e4852789960eba26fc37d049200cc06c84df0316182c0d28595034e16441be836d0d9d137e2b8837d049200cc06c809302720314007859105fe0bd4180868709be1944293875700861ac4480861706be17ac48380ad06961b243a78db48eaf024c1be884510a6185c2f5885903160d2c364883b0e9f204439f8b0a8dcf06942ca81a70b220df41b685630d9f17fc13380bc89bf13e43438c8f0791092626f830105fe0924341c05508d2016a26fc4df0271149e426804311fd)) (q (ReplayFast.packedGroup 6 0x14be2c486770a5d16260d290490346405c0d3835d04d2135c04e80932182077440d88a30afa2234230899d113114be05c852e8aa306941ad8b9c8a5f16445c681a50b2a069c7c1906d215a412412188c7118a0e5c20788c111f642da295c52f0a562482190c74d0641113e0d281a706ba2ca2190c5910b2e199c2b9811f0b2a068c19085510afe015c22d85ff013a113c0c7836d06de2532297c52f124a1954475455186b6162204ec1a5034e0d7404e43218d1e1a0c36d845b102e0c84454881b1146227c44d85510ca617b4361872f931a203a190c6830db6116c40b85910b2e199c0d281a3064224ac48f883110a6194c01e88331d26077474f43218d061b6c22d88170b2a16442ff83b10b2e199c2dd8321106621643978829109920ce01e8eac864320dc41783210ca620a62f690c0902f16542c885ff125e24a44198855114a244401e85ed08a91b6e34186db102e207640e89290b7a240a40ec5bb0b7e240240bc6830db605d4756472f90a2216432988548db716442cb86671152229440d889f107a15f444b8653007e3b222ccc1a5034605d422a8599081a3a6475b81dd1d1116660d281a31d7a1cbc74d4455834a068c74785991d39113e0d281a30172116c4c94199914a206c41e8899114213a40cc407d80f201f442f407980f201d422a4079902e01e443341998332113a369c8a31126225444886d30db51156414807d88aa01f440e404d834a068c14a804d03ed0336066828504ee23224cec0790c1d26660d281a305fa264e02b81fa931b1efc5e4456d89ba14942b64979834a068c4a18fdf0b3a41124a1c1a31ffa077484a48fd834a202c47e83d587aa41e247ec1a3126a130c1639001214a07744494819917a0494439409d8512099a04dc09b10e6027440c48fb88c20f8204dc0a50136207a444c0c5111123de0ee8f3e917f11ac233805891173df48348243117922260d281a31291221e7ef81e520892206449812510dd21e605a845f0179216e2ca845908ba1782406c64b0276160a405c80b207212f481f480b897e130c81947ff806a3dca3dbc1a5034e099c134828b016d1ed60d281a319950cf64bc833c8d9b28f409f469d834a068c34e81e303ca3cda34ec1a503463cf40ed8f488aeb1a740d285751e851a760d28243049640aa306c1a70c1a354a32cc1a5034e024c1258269118d183669a8f508aeb09147b245538b2e068c19982b113f60aca171c2c7213d08363fc81050c99081647d8205119506be1e38da8823f0b8c08f820d035e0694169852f0a56355c4bc452f8ca6195c47a452b925e196447844e1818a2aaa171c925023e06bc17181a505a623ac32a8a211241136e03380652099125e0d282c71e850d0e17b898685c706bc08f8925034a0b4c47586551242031434542cf88d617fa08fc1af034a40bc106834305c6049433c88510aa61a3c4928943147a0b3c83c88110e7e047c0d18ffd034e415c5858b8f0126090c032908f118e2a4c8a9849707220ec40298c6d0362227a24bc2e3035e003c33c820d0686049442885530d1e24944a188110e7e2c2c04981a5205e069c82b8243118e2a4c15f8a3d028609a42f582c30326041c08288d902ba21b418f818304e21a1a1a1c1af05c608342c888eb12f22e3c84784bd20f20eb427d82ce867b19e441d420d835e222c10688811106069416988770cb219e441d84f7059e41e425e8b8f06790b3e0d2902f099216445c683af027e00d42129084841b222c44181af0b2e003c0d2849109160b3c106888508e20b4c19ec88310ee196484742cf9116220c0d785970b2a1a3c3518889067a0314167887706961964306880b0ffe0d0c3128633130e21d21a1c2cf10ee222424885970346427c326832916060ac442d8103023a20ea167c1a5059d0cf644484911106165c32388870c52194c84f420d801e220c26d888b035e0694347869d10f20d1419e88870ca61384405880d0f6a2c9c1068875068620ec169867886870cd424881a30b060be407581030566216c312852f092d0cf60d782e30cf2355c41d42e3835e0a0e0d282d2835f164450780c50b2e19c40d783591b890806297852b10cd06be2c881af141e13242ca85970ce2069406282cd06a61aa42ae8367131a0a0c1a78591141e13242ca85970d5215741b383ad040210e2141c5910f6e11742a641af8b22283c06285970ce216540d7898b0d5109d60ed8f4a835f16440d18a0f131a19042cb86710ca2003c0d28595034e1a3c34e8993067a0dbc1ac8609017a06bc43c8883111621fc43a88730aa217cc141886f04ea15d46e98d4d0486371a141c0c504f706940d181f8835f03140d281a303f2154c0c985950b2218240d1864104f623f448a88df1152233413a80a5035e0b8c5158342835f068c0d78d3684f7064c3668943235e23dc13d80a50be63d9213dc8bb111e22fc141827b1192176c45548f791ee235444d88c504ea0b8a4c9c591141e03142cb8dc50ce122fe45f82e3111d263e062868c931b164450780c50b2e19c42ca86a313170d4c6e245ef8bde159e2b385f30be224aa4c3c1a3183925ce211813e8af309ec34342fb8da61b44494415b9976056c2bc861b0d6e191c17d897293070d54351497f900224ca4afc1930332257a167c353059d1bd61aa807e8af31adc2bc8d7b072115e630d86b70c8e) (ReplayFast.packedGroup 6 0x165c27c80ad01ee068c007813d021a2e24325811f034a062416682558a5603d2059c0f700fa070c03c811f0b220eb405984390902177c64540b3823e01f42c883ad069602cc05680f7032b16542c882550c0104f60e184c900f204fc27d82c081ef070c2648079027e164453681950386132403c813f015a165c0d1813d09f613e4279833501ee0adc15886b90c8d03de0d280ad023e0d2c0c482cd171e165c32580f6827b0694056811f032a0d2c0c482cd0386132403c813f0b2e164409e87e3072104f60ca807d023e0d2c05781c3099201e409f8a1d02790d2e03e80790386003c21d851d0f9504f608f80ad05ba14ac1608335032a2e3c0448057027a113c1a58eb2889f20e441f807510290d2e0998fb2827b04f473681331dd50cd60ca81c3099201e409f80ad0b2e003c2ca81a30216043425582b3130e0b8619a86a28583070c26480790e050656297811e827b069442888450d12202a03ec1c3099201e409f8a2100f902761488287017101f608f82c10b22165c0d2811f027a062405682cd0cda0ebc5c785950a56027403e819504aa17fc26b85ef0b0e42b212ac5970b2a176c49d41958b22165c336852b12f2227a04ec1a5023e04f40c480ad059a14ac297868f013a2484475886d124a243445b86d105c206541a5855506461b14409877904e21ad204ec11f027a062405685950d6a02744b885e4813b04f408f852f015a062435a825503461f1c0d282cd0a5616442cb866d18b20ebc0e184c900f204fc2ca8a3d182e03d4279909b0d86056435085d90bde027422787b510d216642c446c38b220ebc09e80ad023e062435a82550b2e0694166866d0a56426c5c785950d4617642f7809d11f91ad62cb8595030604dc35e86a28d130b1c78c40f78b22165c336883710a603da12ac5950b2209545b24659834e09341258d528aa30a646c3413d8b22070c2648079027e04f45108a0e81df19cc0778842827b04f408f81c300f2063c1b7835d0aa1175632580f48aa316542c88609213613d630b85ee85bb06946ad413d823e14bc5c781c300f202b42cb81a50b2a194409e81590d46356c264813f05ba19442c883af001e06942ca81a30a56063c32084f514aa0dbc1ae880f0c1219cc30b85ef1f3624d47e042dd8ca213f42a8852a827b003c3e54079815a047c2cb81a50b2a16442b885650abe20cc1f286a106ae0cbc0a58a3903160b3433880790a561a2431f85d480f306942ca81a70b2201e42ff82690bde1ad203cc2990bb6022409e85d900f104f60d28f0305ba3c8a056c1c3023e13242cb81a50b2a069c2c8836d06fa031405682f30cda2e3c09e84fb027e15940c583af18b21204297852b04ca25bc3ea86b50bde176c2ec86c3155e209c03c8f1d1dae3c2c25e86588d87013c044884e8d6b069482482dd216d04f605682f3018a0df41b681c3023e13240d28595034e164435a86c3027a04fc2b2818b04ca1b6c3ea86168d870314179837d06da132436187038ed204fa361c5910b2e19b40d285950346069c2b2818b0a5609943ea86170bde111480b46b58b220eb45c78597018a02b4179866d05fa0df41b681c3023e13240d28595034e224c452889f0cae1da409f85650316316444d826510161ffc3ea8a3a88ab05d440d86b5107902b608f80ad05831adc24040ad88aa02b4062837d06da070c08f84c90b2e06942ca81a3034e164441482ef056e19b444e84f3021204fc2b2818b0716120429582650e061f5445982c10bb61b0a459c37d034e0db40d2826506ea068c11c86ef18c201e47368f291e163c0c12284e6913b003c41481a3056e047c297810c8c5f06940d18673068e229444e881b10ba18bc03a8ee8905303140568829060522863a5843a912b3a342cf8ec690d3016c433c83d112e15f440d803f1d59217e2cb897a88ab0314056859100b60df41b681c3023e165c0d285950346069c24086670a5e1adc16983030a560adc4338265031e2ec42b287d510be1c0c2f7817508a9219e00781a3018a06942c885970cce0b4c18182b7021a062c1c1485f8bb617644a8884f80f23c62056cb8f018a0db408f84c905e20bdc240852f0a561adc60b80f5096645942b8838f031e17644cc80af015a1b6a07ac5910b2e19b407b80f510aa210c427862f0ce63ec207ac11d11e2233c474862f01ea3f3207bc921122e236431780f71f61214e08e88f1119e23a431780f51f6e130c7e648378b22165c336885110aa210c42788450c5e195c85784bd21791ef606282d9114a224442e88a70afa1ef2419c5970b2a157c354467381ee19cc4274831834a068c1e88133068d20a62cb81a50b22205e33382d2901f069446c88cf058e202a36dc5910b2a180c2cb866d0a561b0e2f7909a83871d040e146538346347a190c44508aa3f6c0f190128387047c24081c30b020c8406287750725070e08f85810642031423084810eea0e4203ec5970b2a070c14786a3067204da03cc07900fa22c22dcc595183514be2cb8595029a052c35443218b22165419086770bfd0c8608f85910b2e199c19085510a5606940d3874d0a5e19dc2f7835d04ce0df42dc83c722a916ee48885bb121d16e608f85910b2e199c19085510a561d3429786770bde02740d3835d034a099c1be858100b2454a2c4c08910d220ac47f8911121e22cc03a85b91e4d))) (q (q (ReplayFast.packedGroup 6 0x8fc051808706da1adc346809b02fa1bda04dc03f00f206940d181a7016e09a42f784d10329021e051823f027a00fc03c800f050a066402c809b010e0336107815e8137028c26b81750bb608fc142813d007e066402c80550bde01b403c84c90b2a022c1f08291027e151c0bb8675078606640198287019a1c44515809b118a21fc04c834c813702d40d281a30136373c47b8f7a850f02d40d2881f050e20aa066c0cd089a115c4874291878e0162143c823037e026c6e7428580f213240be8561069e04fa051c1750bb600fc26481a50b2a069c2c880a304f22f943004279816e10dc4b940a382ea176c03c84c90b2e16542c8836d0c0217fc35b85df06aa0d640be85610d1a1aa433486050146133211fc1750bb604f4036803f034a068c0d3895f1036228c1428279050e1adc2ef823f113217ac228860f0f7e024c5f28a9319020d548ba86d284f3228c22b8285007e21bc347888f0132032438891af0b6a16bc454423f82ea176c451881b007e21bc09e806d00f213240d281a70d6e09e444784d704d20db404980b70d1a08fc0be857c84f3228c40d84c9013208fc30785f1113605f4298857c82eb04f42648481027e05d423184a5011506660d281a7016e09a40d18321088a1a741938e6f03ba39c20bac48102ea04f20cac4c9057605f413c41758b2a0b542f0413d807e13242cb81a50b2a069c2c8813d0bba177c24082fb02ea065409f885b016e180c4c18be4832b05d409e81a70346177c0ca85dd00f213ac27784f102b602242c387c7066d022603c84f100ae13bc04441758346069c1488db903320cdc198817485f704f42ef819500f20bec1d280e7182206621d2c2fb027a177c0ca848100f20e942c442fb834e460c17d4589834a069c01f80b704d204f42ef81950bba01e429780c509de1a340ad864305f514be15d8059016a11142c4888f114617c444d42fb827a177c240852f05f5162640e83268a5f04f42ef84a58b2e165425286a0890301e42cb85950697156c35042fb82ea04f4264893c833304f42ef84c90b2e165414884650a6a1a9c09f408990be02220cac0790b2e165410786a0811306940d181fb10d211540444175834604f42ee8079001e06942c084eb09de13c4276811101de06545d58174832b068c0d387b500ae0dd46dc413d834e068c09e82930a6a0cdc01f8486827b069c0d1803f00f2165c00785950b221a3c2f085b90f320ce409e87b9051e06542b0855b0bde057c2408199176a0e4a13ac09b10fe20ac04c88c4833316442ca860300aa066439a80b5034a068c17d82751e7d0bee04d822b10fe045c473419980aa0bec1908198832b069c2cb8591034616542f083390f720df409e85b900f213240078195027e0dfc27784f109da0d2c3e8817e888b026c32c88c4832b16040d181a70b72165c2c885950bc20ce43dc828f06fa00fc3cc813d016a01e426481a50d1e0654222817d0bde120419082130e0209e4268c09b1ef623dc7a54279834a068c2dd8279202509d613a8e76890317bc437881b1152228c39785ae864306940d18320888b02d402c868d057616d440e83270cb2230440f80411d590c9e34e8e74857701640d281a3057620742229012857702d4437881b111e15f44be4255941201e208fc1a70cc6047a09ec1a3034e0ce46dc403f80f200fc27685630b02061201fc03f00f2158c264874d027d047e3ab8d52807f04f403c85630992165c2c88255007e13c409f83270576047c33484d485770c9c03c803f09e204f42b185970b220aec33484d0866b0dbc0fc4327834601e401f84f10902190438480c5001e14bc3ba81108113207444a403f8a5e095403c85630b2e00fc0458089066a16642c4864d0bba03bc007810b064d162603c84c90b11166601f80890bbe022a19ac03f0112022c2ef80790ac6132419a85870b1313ac1fe813e8b0f165c00781a3021a191c15b4327864e14c60628806889f18bc448432780ae06940d181758afe0d1c434407780f213242ca86b702b633fc2f184eb128100fe01f807909de120435b898e807f095402b868f089e05d42bf8057112e20f440d885d007e0c9c03b888c864f01d473340778bb6177445388990a620c9c3598077132d155647885bf11c505d612a805702e9113e12a838780ae0e1c0bac1750dc50e1e0d28057034607ec433434b834a015c0d1859103f601e42cb800f0b2a069c2f085b90bca1af43dc87c7021621a41a380ef1b520dfa19ac1a30c82120212ac0790ac61324276813f08c209540be836f031e0274233868481df19cc077886284ab01e42b184c909da04fc233817d0b2a164412a84d1057602e42ff81c28333066444d42c1820a050215dc0790ac6165c2ca87d71705095603c8563099213b409f817d0b2e16541c381c301721f5c354851b077e133a0e1c1a5034e0d74133413d80f2158c26481a5034e1f641ad8beb05a604f40be84ed027e0e1c2348267017104f603c8563099226dc6d4813e823f164421083aa81ef41dc15d8ff08167068c15b885110aa210c4248857109a18ac1cb9076815b1ed42bf407d91ce22f42f988f480f3047c29780f70386132403c813f015a047c2cb800f034604f405984f909e604345c4864b00fa1d6c16e825480fb0b040e184c900f204fc059807d07821102160c1c3099201e409f80b309e6) (ReplayFast.packedGroup 6 0xbc40fc4175850e04f62648195027d045e2468d88811300fc0d18089022e0acc4c38333090d045e0448175034604f43e38075010e00fc03c84c9034a16540d3836d018a0be40dc8213049e083c08b88af1126155442286b1035a3a3208bc523022e20f2107c20f10dd093e0be84ed052204fc26a80b708ce09944d6420f85f220ec43d80430dc505d60d187c700ea17ac01f8079034a16540d385910d1e151c2b0855b09020a1c06986090c821b9c1aa82650bb2042e049820f10fa242c066c74f0b5d022603a85eb010e00fc03c84c9034a16540d385910d1e02240be80cd0ae6151c2ad8481050e042c069860906aa0a342ec813704ca153416c8093041e05d4469420f849e083c0c3873d0e7e1e7c40886c7122a1374493424f90fe221429284dd079a141c3d1420f83260d841a88349122a24bc49388f5088e15b417984e910b105d643e88b1121622640c9831d06a215e2066c079011213b426480870b2a04fc2308272814b18cc2c2408980ea033430a808900ea01e42ca85910149034e2b085fe811303341be80890ae616040ba40cd841e0334069807909e201d4085860501121c040dc84cd007e146c330420f81a60dd40c141c78c02117430440d38112034c066419580ea021c2ca85910c2617fc22c85e481a701d403c84f10c0a034c06281b909aa134c24081950bf61bdc5da41b98b2e16443344195807e01e4007869881a701d403c85950b2205d409b8561050e0d5430440cd811201d403c800f0b2a068c2c880d3019a1f4427581750ac20a1c08586cf0c110336066839082eb01d403c85970b2218145e084d482171204197828681a7031418140cd80ea01e4264800f09d612cc1c7847d038e188a044c07500f2165c2ca859101120d641a986010c121aa422e83730721022603c800f0112034c61180cd021d034e0d289df00b5033603c84eb0112003c6d0810b00f201d42ca8591071e12942ec83f9014b1fac2ff408980f201d4264800f034a0e4427584b3071e11f40e384c705a501d603c84c90b2e003c0d28595034601d409e817506fa0bc417980a50112120425286a1042604fc085837309b213b407783470c2e1ef2044c0a502ea0df41b6807505e60bc404385950112258c0d381a504ce00fc03c800f01a602f406b8bb101060332069c4c9037102260ba84c9014a0df40d381a506da099c03a82f100f204f4043803f01a617640ca817d0ac2022409f4195816a09d413f40d382ea0df405280870b2a258a052c17506fa069c0d2836d04ce01d417982f100f21cd4043803f0b2a1a0c43c80d3014a06542f2845d0332028c44741958bb2118422c852e81a700fc0ba837d034e06941b6826710f201e403a873505e20bcc3418581027a021c264800f034612940858aaf01a612dc25980ef08660d1c227417580ea06945f58075010e01e42648597001e16540d1859102ea04dc1a982870d461aa40ca824f0a36133c10783ab08b211742f2420f841e09ce23385e4849f04fc1bf84f10fa106560ba84c90b2a165c03a813706a61a8c354828706b201e439a8087007e121c0bf851d032a17946c3808c832b06940d1820f0bb2020c1fe80b503f210fc2974175807e003c0ba832f067605720bac5970b2a252a09ec5970b2a068c3e382ef06e20b841594075899201e403a817d071e01e403a84c902fa11643f54075810e00fc03c84c90b2e06942ca81a70b2201d413487b7016e0d5414386a9014a04fc28d813c814b11ac4124075810e00fc05e80a5032a05d44558873118a22f440f81930692155c226827d030e1cf45158a2d019201d44308273049e22ec18e82db1a8229620bac0a5007e02f40ba424f8666194a0cacc59007e02f403c84c90b22093c143829107560a120bac1750329093e01f80bd014a0c2c14c82d9018a0aec127865305aa0bec0bac59f02e90bee01f827390e609cc45e42d583463cea15dc299018a00fc05e80a503460aec7a081950c5a232a15dc299007e02f404380a310e622f436b82fd04e7045c420424f807e02f404388bb11aa21d446788ad11b606540c983490aae09cc368834d0e7a28ac3b08a590442093c2f988de8533029401f80bd010e261c0c1829504fd06560d281a3034e065479f4175834a069c0ba8f8084ff068c79d80a30dae22ea052cc59007e02f404380790992164413a82bb01460a1443988c507560d241488481050e149c197827f05f60c8c4c38183014a0a6416d856705a90c8e01f80bd014609d44668873069223141be82d9018a1bbc16a88cb00da104432a8cf285f722ac18e82fb0686029213fc087115609c413f8d8711910bee4558275017a16540d18323063a218405282b70f8e194c413817718c10b5601f88730aae064c347868711990a462768469027d0a1e03c85970b2a156c354413d89de19a46c440a5917623540528874810f00fc03c84c9001e04f40438081052213b42348286857721dc47380a511790a4609e8087010a0e3a143c699027d0a1651a80a31189021e03c8a09010d08fe40e857c832b3ce41228f3682eb3d641228f4c814715d4306409b80620e22043c1750bb600fc03c84c90b2e06940d181a70b22021c14781f905e20db406289990d6e05f405b8be504ea19a42c885950c0612d40d281a30bde3dec79f8f4b1f0219747c1408782ea176c09e80790992)) (q (ReplayFast.packedGroup 6 0xa66207843c852335bc48384b510690a3601f86fa851713dc160428786aa1e32142c88f002102160428b5e80ff0be403f428180ca090c87786dc84931af42f1421987e6442453d824907be141410c8a75077e10a421286f3027d0926135858d07b6092213fcc0f09e610b409f427d84ba0eac293819f12ba04fa13cc0151d1d09de12a916a84e70fcc52f4271885604fa132c0170036399a013c02d004d09761e084c484ab0bf455a41d583aa314c621836f05a1009e01380211ce109460748ca4808f1014023424fa19e1fba120c1e30c610876284813e842700fc2d18b3a8423019c1268c84838f119c2a641c18b8204fc1fc86130bc106e629b8a7507dd06862d5819596ce0f0c0c987eb0755064e33b8b0c83230dbc416404b804a012a0c3c26f050905d6163894282e700bc4024139805a04e2098c429026101c62b9807082d7038c62340a5892202920b4c065070904f62258190825b312c520412b88fe034a085c02d193103f60328b1c81f7168c5aa40e78b9235da069c539100103262d38c8e81431bdc200823717c62a9433e918901410146234805119b1031e3c38952814306dc1c9838f0c8a17a42f385c10cf9012e1db81e300962b6204fc957071d01060728040808702f405b804309c62e6204ac4cf06e502463388669185a133c2b1806f89de04fa020c7ab0e3e037401284bd00820604095813321ae2b64668406b87621bda020c025097a1eac86b8b530081011623480d4808722d45cd40418086024402087ab21ae009425e8ad900660e3c02285a507423f1486684151f7205a47994045872212440218091008200943d980dd01a61bac3d590d7097a2b640228a7b00de031c050806b012a019c48d8fba812b3cd48668f3080df29ec03680430122010401287b301ba034c37587ab21ae12f456c803301261a9402380c9219a0652022c38f0066011405e80b708ca2e62022c3910922031c050806b1e66017c48d8ee6808300943d980dd01a61bac3d590d7097a2b643d4871d0e3e1bf42378133025a04ac15e83490e320ec41c8838f0dee124407d80fd05b60c7c02081d303ae011405f809500dd01060c990d7004a2b6437e85a51b260e8404f8557030e28ac0208045017e01be03780b71da5010601981d7008215640e780e717321df44d240e788c611944d240918f56435c04840c99f4a01a47dd40c780ca01a4030810b1e610286796806700be3e7c53d8edc80d71e9c12c89c10b9a0744629878f0439011e13180bc80871eac86b8c37004a1ecc06e80d30dd612f43d5871f0dfa1014035804300c601a40338407081602840638133025a04ac1a481870e721cf4515913b145a039c1d887fd008e0a0406440e782661ea438e80dd07220e3c24880fb01fa33bc16d831f02e615a452c80e7016e3d0a073c271006605d2063cf9b1f26031c79540a18f56435c01280dd15de0ec40738391057e0b0c24880a1191a328c65380c784ba02f2050c7a90e3a1eac867871f0dfa04cc07d80fd19de04ac18f81870e7228ac89d81730ad229640ef81c104ee0112021c06b080a00943d980dd01a61bac25e87ab0e3e435c0638aef0766039c1618043027a04cc09585570bed010e867871f013e02840958043038104f63d584bd21ae2bbc1d8816a81cf433c38f812d00861f92063c405004a1ecc06e80d30dd612f40638f971f36172c5398edb00c2017c7c9866f1e55031e3d5871f0dfa009406e8133025a04ac2ab809f018e105c1d9844d008d031e1a485d680d7101401287b301ba034c37587ab21ae12f456c87a90e3a1f8438f8033219a105420984090fe60ec41da83910922039c035813d026603f4096812b05b60a7c1a49025030e1cec593876705ce0b240638c59206104f61c78f9702d23caa035c7ab219e03740ed8a31038208ec12080bd1e661ea438e87ab0dfa04cc07d804500de0324035871281cf1eac86b87f307620e4424884bd004a43343d980dd01a61bac56c87a90e3a433c38f80e7027a05ac09980fb01fa33bc096812b05b60c7c16181870e7228ac89d806b02e628c42b48c3c82d700cc1c78ca718ea05a605e80b714f60fb45cc413d8f56435c3f983b1072212441c783b5004a1ecc06e80d30dd612f4019806d00c204f45548ca7191a02f405b8c7507da06841088752827b1eac86b802515b21ea438e871f0dfa04cc07d80fd19de04b4037816902d60a7416d82c3008a075c0ef8a0b1b3e1db2073c39109221ea438e87ab0dfa03740738f2b027a3cdc09980fb01fa01bc2d6804481cf0e3c3d4871d0f561bf401980bd016e0a2c23280e701b629ec7cb87df1fad06561c7813d017a02dc128846501b629ec7dc417588ca1bdc06d413d9ee229ec769410b94f63b2a069c7ab21ae009425e8ad9011300546684087804631ea03cc2df05da23c203bc1a5034e0d545f640758ac2182201fc03f00f201d42ad893280eb021c03b803f811201e40d281a3007e01d427781b917d6065203ac13d007e022403a80790b2a16442b080d30c12222411281b8807f022403a85eb007e01e40d285950346069c2c8868f042609540ba81c70a8e15842ad848101a6182414b835504ca176408581f8814b02942c2862911b5084e0628ae4841f015c2bf41c7899216542c8813f0426071c0d281a7041d084e21182cf04f1083e1aa863a832b) (q (ReplayFast.packedGroup 6 0x5f404c82d3084e11041b3866681331324056817d0b2e164433884c9015a05f406980ad09c20cd405880ad034a068c04c80af0c6e0f541e28175110e10b2057c0ad08b613240be813f0aca10240d384c9015a116c09f8441007e1594007855d02be0cb4188836f08460f6404c80b102861fe46a5853510320cd405884c9015a05f40d281a3037e04941fe8fdf035621d204cc0b1015a116c01f84c9001e03c4057813f0aba15942038441070e23b40af83d910ee108c0278167117a02d441182f5013211c47bc40af866a075c056857109f618dc1e28055016206944058335099202b40be81a3034e0cf480280af03ba305444540f1866a23c417586d1016202b422d84c902fa00fc1a78845032e0e1c09f84f30c6e23a419e88f5074e23841a283d111da04ac0a6820110ca03c418c817106d10f4634b8471217d0e9e01f8597001e05640a584c1021a17521c3c4c9015a05f42b28408869f02b422d84c909f6455409f842308810cd6056845b099205f419a8893069e04fc2b284410812108c0299154869f1324056817d066a224c270852b016218dc2bf83c507a90cd605880ad08b613240be83350aca04fc069863709f606940d1811d107a0f541e281fa866b02c426480ad02fa00fc00781a7066a1574220815f065a0c441b78409082e220219ac0b1015a116c264817d027e13ec19e40b1815a13240be8925099202b40be85970b2219c405880d389c214aa058c4c9015a05f4069889f0162165c2c8867111d6116c01f81a5066a0ccc27d813f0882159421183d911061ebc463882f016a06fc04c8f4e866b247401f800f0346058c260852911b20cac19788b7124606ac348901a81a702c42cb84c9015a05f42c8867101a61384295833309f6014c6554333923a165c2c88671007e0ccc47c869721450cce0a5840881a700fc00781a50346058c294842306ee07e2058c597099202b40be85910ce2116c007855d06ce04fc29584fb09e6214448b80b1021a21b40788fb28163053420440ad871e02c419980ad05fa00fc264800f034a068c0d38459069e04fc069856502be0cb419a8310869f1da40564333871e110405684c908b21c0a17ac8e90eba219207fc035210902c605687690162454c0a0842308821f6a058c0ad0ed21324007805908be04fc2ae85650882057c2118495028502b60d281a3016202b4662820f016102b607f83a708461104058834f0b220df405683ad034a068c0fd86171142110401f84c9001e0ccc217851f02c903fe1d38423088202c41a78591075a06940d181fb13321a5421f87db01fd02b605880ad05ea0d3e22f899885eb0d3c2c88597074e02c405682f10cda0bdc17a800f091e14642458407075a13240d1843b027e127424d80ff085a0f4207fc42306ea132400783e9066603fa056c0ad01610d3e1d3834f07bd0bd620d80b188620e1c05883a7086e0bd406283df1b8a0d6443c42f5874e003c2cb843109160e1c213844109920f8417a4437874e165c1c381a505a602c42c8843688630e1c21381a505a602c42c883a70b2e003c2188165086f062416680c50ccd10c601f812b071d0e1e05883a7070e02bc20443df8992165c007840707bd0e1e1d385970b2219c422a805b085a1b8c44940b180b60e9c2cb81a5034e16440588455070e09a41fa85f90ce210b42188eac87a30f444674387886e0e1c22e805b016211541d384c91d5a1b54204842d0aca224c2aa8447943a04fa21bc38708ba06942c883a70992165c1698427088204fc50e8666870f016c05883a7070e111c1a78436888f03142cb85910ae211043458445884e19c221bc591074e0eb42ca8436816316441d383ad007e16540d3845f0162036438b836f06ee0c4421b8441801e15742b28164887f16542c884378c021102219c64d0e010f8602d845d08be0f82102c7570a9e081445c443191c6224c2de88ee885b069426f442b834a068c1a388930df2069474b81331f29109e4c58423807e069c46e441d851207e220dc0330afd105e17e84728827228c45485ed1135102e0d281a3034e3f7c80b82451fd9102633c859284f70dbc1b6827a880f165c00787e887fb003c45b88af024a36c21fac1a5034e2fac64043ed8c7a239a1f0c23f08aa3ab21efcddb027d0f6e2648391072613b43b943cd8b3a41421dac5950b2218240c343a18b3a425a1bcc621091a0de44b0431d8b4a069418e40ed806212fc86b871f219e0e8420280ec876700ac61843a5844625521d1c66718ee19c21c6c4310a41049e0938dca84e3172c1ee841b04e10e26233874a867317142518bff067217921c2c5c51ae50d861c78393028a13cc1e44339867214ea1a8c56f0ae212ca1a6c3c107190d0e75e81331f710cce057805686633afc0998fbc864f15ec2c084b3077e0e42168c24505a10c8e7518fa11eaa04cc115431f8b8a01cc1f8813506e60f741d1874a863b187439b43038b363c0217dc4a102b50b9e1e181fc85c3006400d80131cf10876286821c85b70fc416d42df87ea24da16dc42715fd0b4616382d116490b66163810b05a31f3c32f4087a0a23a84043901c859f090c04342c983da07bc09b42c38b8e324a160c3f112d22ffc1c98c19083a12ca15fc59b20fd079e1c88de5071d05c6274860702e21cc40f38bdc857712ec3e442b380ce1ba214ec0e30ff5) (ReplayFast.packedGroup 6 0xdd417882ef0c9203d40c5813f09b203bc05284eb09e629d402d80d501660d1c099883111b623442df80f081df165c32480990b223ec407784eb09e629d402d80d5016604cc4188d391d7103be2648597001e03bc0a6817f091a313450480990b220ebc83b908d1d6212f4099885081eb069416985970b221f6433340f1813234e446a88db11a20bb422483ba80f3043c03e803d0992165c2c88079029a157c09f81110c9203c43f180a501de3ec2078c1110992043c03c855f027e05340ac807d007a03d41b980ef01e103d62cb8649013216441d7852b01ea13cc05981ab023a2484491811791b218ac84f4111821e01e42af814d00fa00f40d182b70542161a03cc10f00fa00f42cb81a300f20adc32382a10b2e16440c68669015e044203cc10f00fa00f42648597001e164432480790ae2158c334848f0a56044425983a680f300f42cb809900fa13240078591027e047c08b8079075e123c0a5411f8b2e1644504866c80f313642cb8649013213240078591022e0ebc247852b01ea4594059811f00f22484491892510da236448e862b0e29047e04c8591075e165c32480b3023a06aa087c03f0992165c00781a70b22043c0af816507b20cb418883530cd2047c07f813f022e102208fc0990b22165430480bd02f9043e08f80f786e6081a078c5970b2219a40d18647056e00fc07886f911e223cc47088f5119e18ac3498fce81e306947ca40d583460adc04c8591075e224437880f680fb00f42648597001e068c078807d029a03540a98647021e1f4417784090ab61e420a9c0f100fa05341b9811e81ab03c403e814d02ee00f404c8597001e16440a9805b01aa02dc22a816304ea2a4c2a9810f06e60fd433683ea82c7068c737859d1ce9035604c80d5173202f20a9c0f100fa05340bb803d0132165c00781a3041e0a5406b80bd02a60dcc323810f05ee1f420a9c225081101f6007807d02ca13242cb859102a6199c2b18a09027d054e03e80f1013213240d2859105a6044409f8117075e12740a5c52b038d045e04c8597001e1644275811682230694169800f02ca158c0c3407d81e205dc0bc8099007e165c2ca81a3034e16440a5815306220f641b78353017a182411c866901ae09d416a807d092e3da2078c03f0992305c078813f021a02bc260818d0ab6047a086c00f167d03c600784a9021900f60888197007a158c1ed403d8b2e03c42c881910cd214ac07f819101e214ac0cb800f0b2e122c04c8591075e19a4088803d02ea132409f818f147a058c0a681c787aa0ccc4924163899200fc0078163021a0b0428f4197832203c408881970a5602642c883af007e19142cb86690992069407f813f054213cc27b86bf0676305c0d590791a7240bc0d186f9213e0a7c7fe41bf834a40ba0d5c0990b220ebc1f690788323044401e80f10b2e06942c88dc50322205c0cbc56306fd064601f84c90b2e0dd4177864b0d7d044607884c9022204fc0c8837f07b606462cb85910cce0a0c51e8408822300f408880f10b2e16442ad86670506061e29580fe82eb00fc0d38542822300fc00781a702be059419d8310807b03c42648111007a05d40c3813e80fb02640d3807d115e3b541118f56830f0dbc1b68597001e06942c8818706a605942ad8816830f02642cb800f0b2219a4204855b02ca0a1c05e835f01fe05f605188cd1196195445e40ff8256069407f902e82eb00f408884c9007e0dac35f8099001e15c40ba84eb0936061c5dc851f02fa05920c3c111007a05d427584c9007e0dac35f84ab001e05fc0ae817d86a610220bac571007a04440788175030a13fa0bac4ed023d05c61ac8408823f165c0d285910cce0b4c204403d8222132401f836b0d7e0dbc1b680f10b2e003c0d1818d031204fc01e811f09e609ec325844318c1047e01e811106da1ed201ec4c9007e0dac04c859106ba0d7c0c6813f06b603c41ab818902221afc1b7836d01b200f41bf83da807b068c0d281f709b2165c2c886690c4a026400781a7075e14ac0b884f30c6e192c15880eb021a291c19b811f0d0205d4273803d081620bc0ed880a82eb069c1028ea482e3129c27f4111899204440c686cc8223132401f836b0d7e0db4078811102e204fc0be8b7502fa04ac1b7836d0132003c2c881050a9605740af828702e905f609584c9007e0dac35f836d0132165c00785910c96160c08181910a96057c0bac55b06be0ebc0c341718b2e13dc406411189921b341b6857122a503c606281711556068c32080f10c7e0444264817102ea13e409f81c7018a02640d281a70a4e196c1e483930bbe10040be804f024a09a414d8137031a09d42f78f7b0b3a3cfa0bec099007e003c0d3810f00aa15142a586ef06de0c4459f4175899213e409f80c5007e003c0d281a3034e15fc0fc805306de0e4c08784010622151459f417181e218fc1c84167834a202c269812b0346069c01a83fd200a41841118f22825702642ca8d18824b02640c580b68103165404180810bc90446078863f0346190406284c9001e069419d832f022205740b1855f027e13e427e867f01de0b743da857f068e10ac41e40f1807e132400786bf06760cbc0ae816301a7157c056ca21027d029605280ad11ad02c61b78377062102be01f81a706520c42056c0a50b0a18ac48c40998992165c0d28591015a))))) (q (q (q (ReplayFast.packedGroup 6 0x2de486781ad146104765d08c66801f003c11e4117801e2cea088c00f0a91043e0078ce6821b003c3f34105801e1daa081c00f179d03fe0078bf481eb003c5ed40f1801e2f32077c00f0ee1036600782c481ab003c1b140d3801e1caa068c00f1591031603480768173103421e40b3801e1cda058c00f22d102be36082d0815b00a415940a58922056a051c7a10f09027605085c10f11026615781fd22aa26f2049c2af17f212c41894091801e32fa047c4051851014e15781fd00a626f2040c5a707860202041c4bd009502061d681930996061203ecae116e101e607084bf058e32dc896810a80ef2cd457087ec80df07c419286f5039d012e00a8133009501b6099813880b700a465e405981c22cda008c00f0021015e0708c78809f101457c404d93ee18e201fcbf300ad00f627b84f300ad00d61818efe801f01340078035007a1184232805908c6016c01f85730132013c1b78289031e232440f807704ea183a027c035007a003c230846500ae14b402c404d801e00d401e846108ca015c02c82fd013206940d1841d017100f60268035001e00f404c804e80b7003c01a8573013206942ca81a30b22016c036846108ca015c02c82fd03f20dbc14480b90c06063c13a85ef1ec901b6037806d007e16540d181a70f32230a037c3e70132003c01a804f07ce0132007c0350e82164404c800f0b2a17fa007c0350e82068c0d281fb007e00d42c08099001e069c037807906420a1440d88a304d2024c05b81890386135c1be888d22a6267444c846108aa3aba03cc1a3034a07ec04c841300de068c0d281fb006a160404c85970b22066403b81c306fa2fac8a9807908c20eac22a8ead047e1a2c3468b4f012101e604c81a7034a01dc13481c3013a1a1203bc0990bdd01be3a68034807f00d404c823b007e1d3405c405b806a06940d1846708d622fc02b82fd1291013e1e3846c809b1d1401a403f8476028c01a80990b2a16443a08602807b1d0401ac04d0b22165c037805b006a1c2433684c90a5600f407f813e807b28f402d4035834a00fc0d3807904d21324027805b027604fc095806f009a00f404c85970b2a164433885ff00ee043408181050c9a1d9429580a5037e00d485c40798992013c02d813b027e04ac04c8591009a0ebc01f83b480df013402d803d0b2e003c0d2859105e60b4c2138dc50cce0d6c27e870902ba040c082806e809f013402d85970b22013c180866680df19341d1404f80b6132402784f7027e13dc145915308460432027c05b14ba165c01e805b0602191c0d282d3009a0be4052852b213d0136026805b001e1324278813f0ac6156c0b2842302be165c1169153091a2c84269404d801e132402d84f1027e158c2ad81650846057c19681e90b2201bc2c5803d0b2e19a41168432807f016c04c803f0992003c02684f1027e158c2ad84530179013602d80990992013427d813f031604940278071001e454c0a084231a45013602d803d0992165c0268079018a13f409f810d031601f43b2820d0e1101f604c80bd0b2e06942c8867106b20b3203cc5970b22199c141852b007a01e402d859700fa248404081070c8e245c314909e810324842cb8649022d01f602680990b220ebc02d84c9001e1da409f818b02ca143c1ea4079813216441d789131246241447980831259013604c8591075e00f42cb8079010201f402684271226248c48288f3125a19b4041c3970cae41e2040c05b0132132405e818b0e0501f6037809906aa070c3db404d80b61324026818b0d9901360d3803f013216442ca859700f2109c336860906aa0c44195832d00de108c373852b075e016c26480b707b201343b4813f22a6050c2878d2b01d6059c490886d11b218ac3554079884e016c2c8859712e9016e0d281a300f20314041805b03f201be01f81a70161016e03c84c90102111c03c80c50ae21a2c0418079018a026401f84c90b2e164403e805b017a0f64037844480b701e4062807d0102016c0418099011e01dc38b845504ea058a047c079018a01f4041803d013200fc2ca81a70cb6023c188832b0bc5023e040805b010602641b7835301b20664396408180f2020426484f9027e031404c868b0a4e0f22040c4c900f213e409f8083018a00f404c8597001e16542c880550d161a3403e80ad011e0dbc1a983550dde182433886170ab602040af408f807e165c0d38311015e0ddc196832b0c9a1bbc1c5808e815b01e406284c909f204fc345807d0d1a020c01e80990b2e165405e80cf01a21b9c29a864d0716179a041c079018a1324007808302ca02b4059813f00fa1a2a059c0c509f21ed2056c1a5034607ec007808302ca165404c83e500f2031401f84c90b2202b409f818d0316158c03e8dc5075e02cc555871708aa10b447a88ed11c20fb434b8eba816702640d28595034e16442ff8269076902b65108078810701e426480d3099201e403780c5010637142044083899201e403780990b2203142cb8083017a0d6433880ad0ae21a2a056c4c9015a01e2041c4c900f201bc0b8808280df156c037408386de003c0ae803d0132165405982751b5a035c04185e6816702642c885950c120dbc27a8f6480fb02cc04c85270b2e164403e40b3801e1bb203ec18d1b8a024203cc03d013213242cb81a50346164403e810f00f20d6c16982cd0ca2) (ReplayFast.packedGroup 6 0xfc23280d706fa0a545ba876e865b160423280fe8657169c06143298a06023a190c0d9075e02dc0c58d88863314fc253897f0d6e0a841a583a8862f08f401490e505a90c4e844859d1fe90c4681d859d1fad0c262cd8fea860701a40318ef886030f5c80f42ff86fa099a154c2b11fa5076615481d8835b06b4828425584aa454a065c0cb200d0bf606f8fa885e30bc400a80191cd50b86170801900690bd617a80150032399a17acab11cfd03ce0798e7f002e3e1a079c01d01e50bce1df8da885e33b9c0098e8285c33b6c0098e7a838f071c1708017003a3982177d02d0b3640a215bc2b7212d0bb675680131e250bae74b80131df5001e30e84a101d2001a16ec2dd1cda006474242dd8026005477542d99dee004c74a42d78cf6004216ac7490eaa3272169c59b1ec508be5058de90375027e2e3822f013e32cc2f182970ec50b4684c859b21210b363928ad7030d0b1684f859b21290b060fc8f3a841b0b04159820c85830acc7fb42bf80c6019c0348ecc857716747e942b78b364282159c59b0b3a3fea158c59d20510aa62cd859d1fb9093e016824e8517038c3d8428987e20e12143c3f1067109f62d3827c8277038c09d427593021d2a029c0531a5909761f88a22837316ac0dc425b8b4e097211fc5c3055107a684186192109078e17f87268247170c09141d99fb2167c82141bf81be3eca0b3c0df1f2903e619f8317061103b61468ffc80ab01540fb805b1fe5026e20086f707260ec424881d880ab016c076805481071084586405580b62aa402d808300aa026c07c801500323fe47438eef164202041e184911ffa08a408a824d1e7503e62d18f87032a03ce00a8e8680ab016c02a80ed81d62aa202ac0830136059c00184bd00aa1034066c6df092230d202ac05b155212f400080dd0d1e06f47fc828d1ffa0b4c26980550576103c3c08c490e4603cc09c4055858e2aa400c8eef002a3a1c25e80dd1e76033407680cf03ae1eac617805508ee0be407c8bf682cf016c7f840cb8b36402a041c05b010603160fb8ff28107031404180dd00b600b404d80cb1e76019c0408b211ffa124466a40cb81ba3cec1458ff0818b00b404d808301ba016c0628ff101022c847fe8491097e2cd408a806904760c1c7f140c580b6031403480631fc61ab477740c5805a037402d86dd03d203b420681bf1ff9020e041805b1551020e041805b1d0d020e0f1805b013601e47fe808304023fc204dcff500b7004402d8288812b0f9c34f407f8b36423202dc2870022016c06580c501ca0c3c18383b90b3a096c11d8ba7097a0e5406e846f19a2424400e840d136a026c3f8806303ae076c15e82c71e263ab484a859f189a187c849870900fe365c33580950c95031606582870022167425e802d01ba3344828801d0189032e2ce823f00220374668830f060e41cc11d8c91212a04540b384930196424a11fc59d04e9033625f82d9019a08fa13ac02d050e004406e8cd1003a414483980690fde1b94867910505660ac413a84931b4d0ace0168a31048a076c5928ead01024252158c1a321290a7e750808120ad05c62e18170853701a40318f088453316c61d411f823e1b720d2c21f060a08a20cbc0e3097a01da095c0e11f51040609587f280b707e4008810100b606c400e80e50d5a0692080c01101ca006c00880e902fa07dc008802901ba2c64374874905360f34121819702023c4a14dc0dd0dd21d2437587850b3a0c1c11d8b25212a187c6488a1920e628d461b401b8036007476f428b897a29fa144c0e902f909fe2ce906682cb14f40b2426d81c23eb2092c5c319fe0aa41f3860b0e35016e02d859d024908a65b78b5119fd0496844851b1266083202dc59d024a187c14381bd00b6414407883b904520c1c136827f0419016e30f80f12122104402d80e11f5a05d41064125850e167409241ad8b364152092c125212a06b4144424f849e2c920d6c1ad20e6084c10641258b3a42440928289a0a20a0c106412580ce0492143c1f7040d06b6121840f057612ec3bf809b035a2f52142c0e114090a0e35b861b0b8615aa140c60b0be909fe2e1861b0d6e260a13dc3e715ba0b5a13ad0732122424c2d18cc2847f313c085423d88221c8211ccf63045b166c7b342258e86042a0d9c59d20bd06c60d981b112a9088615f9082841f16747dc420d8b3e424a103c59d20fd08162cd8f128403187c2d380b083d3038c4df41d9897633ea02dc2450052019439281e919720a0436e8c5700b608841a487d303b21c2c2fa8611044d07e62ce8f6283ef0fc464541e980ca00a4121870c839f0ec402441c785c2398c00a8ed88387004c77a41bf851a3fe20d5c4050a02253a0d3c031222e2e7a0d2c59d1f45068e146909080fb01f423b419983b60e920cbc01b04461c920c9c95b05810646016896682ff00a439281ad0501059e25f8166829305fc0a4418f8b3a41ca0c3c0290501052653d83f314e605241f1417f94f644245398be104fd05f62ce908882f3167c8464177893e09c20bac4b102b505c6200812282cf2c943a3858f0b1a44143e24163a19e28c20afc0e11519057620089f882b312c40fe839307620f9c6344153881a312424886de829b046c3fa816a829712fc40441418a062812047ca05011e18e209dc02f15ed04ae1de87fc824b00b407187ef023f)) (q (ReplayFast.packedGroup 6 0xfc61983a101ca03e480c40438b56020c2148d0100861ddc13e84ed16d900fe01f818f007e011c12b816d03262a8c0d982070a0612f401789091946057c03186271e2906ce12b816d154642748438c9f081a00743e180630c4e3c6a01fc04702da00fa023c27f038a0a940c980471546079c4a382bd03660374154412f880a10f2023c1c5054a064c5518947057a0374149820700d2140c25e829d008e04ba149c947057a098c8438c9f005e01a400e859f02e6428407a90a2808f060402341c5838a09fe0c782a4838b0a4c0e28193054a06cc484827e852707140c982a51546039425e802f052601a4281890902be328a149cfa9003a065c0308f0f03d7100437b82930725071615281eb054a079c0c982a51546421c64f8069003a0712161c061032d0a967f88aa3032600fc7ff8947057a03741528fe50553140c0978181008e3082152cff3052f01a40a6403f9546039401f4287a0ba166c82d4197805e065a135c0cd2001067661c819c807f033401f412981be00840998128844f16747e542098b3a3eb20f5c59d2151079e2ce906a83c3167c0efc0f5211905ce06f84c302e62bec65041d581be3eaa067c0cf185d071684e840d0f8500fe01f9002833f15ec2c084b2825f00bc25e812e81f317ac01f40af897e02ba038c0711b11010e21480d70432010a01fc0d9007e079c062cbef010102fe1f88122807f03e479d8e87003e03cc1a4803f017e07dc7f98411060e08ec19e835d1ddd02fe79d8e87003e3f8c12580650f421b74370879b0e16435407e821f018a104411e833d044e0f9c05f8eee82c745941c940c78b56031c14b89ca81f3079c07c803f0ba2324c7e98ff700aa004207cc1e7069200fc34780cb18fa36446c68e8701e63f8c7f98fd300d2008c12286e915e21d243aa8a31038a44040ef81e101f104c6687820c8197079c065803f1d1a343c0f540cb83ce00fc0658fe71a1e0c22065c03f03ce032c0088c6f1a1e18d2065c03f0692079c2d580cb002a08040ea8787004208ec100806901061ba43aa8209043e46241f384010f162e642028320819716ac1cd8d0f0195013612b8306807f036401f804d03ce02042e9803d078604d40988390809b03cc0f38163007e0d247ff82871fea140c743834905863f4c011814f1dde018c02685a705163ff20b1c1e7007e0d241ba8f871fe63a1c79d81631fa6067c77782a90e920c54318419f8ba609aa0cec55d0a3d058e2d58135033a10940b1850b054a04fc1b2834c82c7109409a8c03033e259201fc367007e0c7c0798162863f02147f842879fea3ffc7438ca91e75058e143803f06923f8c7438fd300d2008c36e831502c50a1e0f385ab007e0d247f18ff51ffe3a1c0348503004201320f3c3671fe1035e1e18195164204d41bc403f850e3fca01ec135078608641c8838f007a00fc06b81e7052a13dc3b7428786ce3fc409a848500e60a8414341b9863e2ffc0dc807286eb0dd47f943798b1a04c21bac36702423fc213dc4a104f62d220e3c35d038d0da6074851906f10d9e06c80cd9ff20334008422984520e42066c0dd019a3fd41018ff3081a12f41b38c370efe1e043ca91051552317c1878ffb0c36365c280847513760f3a1b3cfff12123fca1b1c0131de10d7620086f70462189c3e0808c867b017c19e435993aa0d5e248816e86ab10340a042df975e12e428982de86a700ac20a899481df1714077434f99161474332434b81c63fd21a4cff501c23e1a0a6c4bd01c6140c0a640cd9ff23f8c06c80cc868f0a4410640cd853e03347fa43458f0a1e6c244433fa01e166c80641c383863a4a19ec013152d0cee25e815286734524385877f0f26122219bc069081a12ec36f849108ee1eac3d690d70f2a0dec1cc40cd80d2103425e80cc866b12ec03b433387960a7a027c70f009e2ffa197c41507650a4e1d8807a850f2ffc143827505260ddc29d825c865b443423b431781c206ae5ff81ab0e1d0aa600c8c5c853f3fcc14f849908de064a14fcff310e23fd2133c3f11691080e0c9849883e700941db87ec817f02fc046411582f6140c248915b072503fe25885fc817b019c00f804d809a2812040c0d9010a41f405e80ff204a0f0c1c88195010212442d19085042a420408a8245209903fe6d180bd810a3fcc103808585460aa4008829f032a168c1e183910922020407f8085212a099c8484085832a03fc1e1838f065a0e4401e80e50406168c29f8491010206f42cd8085019e06a405e909f04ce4262042c085036e07cc05080d681ff01a40ca85a307860e3c1f380d90102423c84582c7062e03fc7b0429f855206542d1858f0b1a0f0c1c78391054600cc1978215065a414414f90530516166c82c831920a90cbe15480d9042a413a154c2a301b202040ca85a306260aa47fb90952122016c1459096855303641518011010206542d1831300aa16747fe8fff05163fe2151c0d907860a8c4258391071e02040ca902720520f9c817858d0b1e085480e80690022037419684bf0b36046c816831920610a8e0d082a884cf091408a40ff840606542d183c307220e3c29f83e701b202040de81a901a20cb411480bd06a2079c0c284f707521dbc20281d709ca43dc3c94039807200f601e80fe817b129c15082a303160ea405e873304ce0dac1aa899102c100fe1e182e7094e) (q (ReplayFast.packedGroup 6 0x402207fc41905bd02a6745900704821d2407f8140806f0834002808500ce00a44f783e70292052c1268411047a08443c9870b219e02a431885b1006e3a320a5ce8f002603fc779414982f20832056c005041a005c056817313de0b9c071814b02920fc407f817082970fc47f2414982ee061a056c3cb000a0834040814b015a05b407f83cb01020522056c3cb0159052e1e5820d000a020400b826901b20d247ff8e871a6a3fe44f781fd0a060c54208846103f62cc43ce8b2c800b0834109818b0296083406c81b305b602040e385cd020606cc00282db0102019c4f783e701fe0b640e184bf023506ce033802902f20d247ff81a18dd61e6c3d9811482f327bc1f38067005205e20a5c5a3041a045c0a5818b85b63fca0a5c18b01b20d2416d808101e60b6c056c081029600a405686eb0e921ecc3cd81a10a063fbc74a82cf202906864e483d2831708340c582db010203fc0a4418b85b608340a5802913de0f9c0bcc0e30dd61e6c1e985031ffd05260a48e8682ef0c54743415987fe12bc1c9412581b23fd410680d9053e04940bb8067081e00ac0ac834882ef03f47fe4125841a0a7c09283670b92040c1064125824a03d41b3414b80ca019c7f241419de205c462e41259ffe0a647fe40eda156166c8534001800a000405ec32d188902961f88393071e25a43dd8288811f038c0a5403989460e240474017814a00e479d8017017a3fcc0748346817b0494052c0391e7602947f180651fea005c24c8ff3081e02f400280ed06b23ffa076c01700723cec24c8ff3017a00147fa836701fa03b205ecff502823ffc1a580bc8293004c777414186ce2b0410640bd805602f209ec6130791049600b803906ce0fc405989690726127c241827081fb103c01584bb06ae3122052c017007204f41b34039814a00e400e8208814706bc05140a581ca2a8a01cc03903f1028e07e80a280e72bac788404581c6075201cc03901d2029201cc0450932005c01c84db00e605f4070820702de167410684b11f5901ce01586eb0b3a0d1483f4039893206bc1ca813d0b8e28d45518039080201ca01cc0dd1632073c01c839081fb25a41f88393043a05da051c51704ce0fc404783930a821afc144837704e901ce11885c70d5e179202ec02b0dd61ecc3c2874b0b8a0fc41d88393092211e4280899b07b9011603981f9002e0834022814100ba05f407a8ac1081e019c0158159081e019c01580a3081e019c01582990a060a147d940a3a1463ed425d80e11329017602e817d081e019c015859d02b2425c281826d14090176141859d212203f48284045841a01141338206808b083402285a901de081a022c017041a00ac02285a50b82028c24c907d210a017409581fd13de03fc1d883e702923c3c622904d04461c143bd405da10a12ec02e904d00ca07cc83f405d86ba017483f40a39d52256c0bc4045824a0e5405181fd13de03fc02283f11e1e3aa451d908104de421484380c10d82268a051c02b0342062c83e9081210a04ac82680a3065d062e2ce818a834300ac1ae859d031641f4840908502562c640d0418ba112425418b8fac82f33aac7548e7f062e3aca092c02b072a2b04092815b02ea02ac0c5907d210a12440bc8c54834312ec1a9418b880a316451d417981ba04ac288851d18b2173c0bc412b825641f20a4c9c104b21774300414181d20a42092c51d1265031e02f8f06817b019c207814080bb0edc05e805d1e1d02f61db81e501a502362c68148802f005c7f8801701b2031c7f98ff5024a3ffc28180811d0e16ac79d807301c602f2039c0d101e5005e00b818e80a30144046401783f203640be81a1031601cc10c8065038a005c00f81b303c107160398219038901ce09281a103160364039817d038a038c00f808104ca01940f0c329040d071604086fe8367037400841a183f203640be8125031601cc04085ab03423a8482680170a0602f407080d11f39068615c808103663abc00b81a08367020437f80170b3a41fc50f80dd195106862d581a10572420428180bd01c203447d741a181020ae4757418b824a0e82098c069196101ce16d85ab00e5034e00f805f0315031e16d85ab024a01ce06385c507e201cc25180d30709049609281311fe10496098818e81fb170c208824b00ca049410f80fd16121d441f387cd0502306a0c5c0c105c905e61a78b851a6105ce07c8ff882db03e413c816c81671694059417186c63a2a0b6c0f91f19032e75c859b1d6d02961cf820c809b036401fc03f026200fc02680a4816f05d410640a59546029405b80cb007e16946618178819700fc2d28cc3067d02de052826b02f200fc0ad81710246129c25683f9027e25fc066818b061602dc6dc8551047d0296551803f014a1694661820c814b00fc065816d2096414c101904d081a167c61a80a520a905b6065818f01962a8c01f8203015603742ce907f21220cdc84a40cd8b86186c0ad86b70d4e0a82065c0cd1fe1023e12e8977094500fe01f8312808f00bc0b9404383c2423a01fc03f0b562a8c0d0804304ae2edc6218295051e1e940aa82168087011c551803f0342032c021850301ca03cc04780690799023e06e808f0b3a00847564043819600fc02182068197011c551803f008630cc0d080dd01a2032c8048fe91f1a3a3c28180690042005404740479546) (ReplayFast.packedGroup 6 0x2160d68221014a021400540a5814a05e404940a5814a41cc0c081c501a202947d6801900d200c406c82170346422419a9094814b024c06881650302071406f80a5003200c40348ba10b360b143c282e311ca16dc3ac418181b2015a0b2c59b1f61058e0f08e7d002a24e20a5c0310669050e2c08142827319dc21c41298b363df2092c163071d04760c480b48207018c08140978032025a081c019032d025e00a8e68810f04dc10d8daa8107025c04e40578336015c0f380d100323e9c7da8fa9052e3eaa02bc0d10106011402b82cd03263b3a02bc0d101060114030808700621ba416a82cd00ae064c10940578326171402b81030471021e0688045059a064c7ae40838422034410b82cd010600c43748749010e084c0cb8fab015f423c023c2c7164a08ec0234087810600c410882170dd20b540cb908b2112166c0ef4083842e084483d907120de140c049808320ea03d40c89078810700b464d407184da422201ec03d010101b60d7823303060332005c00b1d42399c03080d105ea01b406c8eab00e2020c75782450656093c7594083930a071a038c0d101b23aac0ea8ea100c23ad41668e7300e23abc04180c7024a02bc75940839d6a036475581c701060a2c759407181b23aac16d80c7005a0682036c00b1d42034417a8e671d4e0b0c7558007038d019600a80131dc5003e031800c8017034406c80450016003c16d80d105ea019478281211ea231743a4808680cb003c06882f500160484036806500c23b3a036c2db00461ba416a8056801f0364068804500e206b406882f5001601c4108800f059a08e2007c0230dd20b54007832b00461ba43a482d104620b12007c0d9056e08840d0814a801701c4068800b001e01b403880d101be04a47d8406d80e206b406882f5001601c401182110dd20b54052809304220b14068811d00da04a62cd8fac80db008c36e871f00d904766cc9092814b0a34168407da0de0cd4842400f8a2e0fc44b4874b0726378c259400d881a01f408e400b80e2029403881ad001a034417e80d1008a002c094817701be3ebc00781bf1b323eb2094c0df1f4d003603881ad001a01c40524057859a3d92006c21101a204e42cd8fad0272166c84b80d1004601c417a86e905aa003418d871d0fbe087c3aa820b060a04e42cd823520fe008c2cd86eb0f66015c1689089001e03a40b2818102520b1c84a4139804601c406882f50dd20b5436e871f213241dc7d881b30266423409c800f213d01f61f381a680af140c02b407181a20364022807d00e2070c782820100c6017c8268c7d1ea1080603e80710386036482780d11f3a2da41959056838701c403e81c300ca01a40308ecf18fa3c3a0e1c07d00e2261401180d105ea1ba416a823d0402426a038c0d901a20114038411581b20112038c07d00e23c1408a806300be41340908f50822b036482780d105ea008c37586e90f661e6c3a4811505b604840e14115a0b20454826407180fa0364038806500d2018478d8f0f1e223b3c16d81251e2a02bc78c407180fa034417a80230dd20b5403882db059a04847b24071804601f406882f50dd20b541668225043a01c406c822280e30364068823d0b4610d40388a26847b03647d78b69211508c606c85a30b8210d45138d8900ea08ec592422581b2020c111cf6b1ec206847af421d81b2428c84281a1211d04962148124810715dc041421781a20112109cf5d1ec20cd47b4421180d232220f3cf1b1e1a3c4414b8f0e83c300540098edc80fb008c06882f503f601f435b82fb03c23c14825904f03c60cd482b828d024600e482983e7023a41320f0c2fb0046084c0f38f1103c23b3c032802900ba3c3a0f3c15b09220bec01180d100c21bac3d982110046003418d81e68427056c24880d11e1a41c47d3806115961ecc108c4790a0224ca0fdc0d103e703741cf804480fb034417a802300fa3c1478682cd1d9e078423781e598ca0e7a0f0cf1103263c3c0348177066a3c5407a8f1880fb001c06882f5004601f482c904b209e078c19a905701ea414c1aa904d0b8a07820f1c0630336413203ec0d105ea008c03086e905aa01f4845819720e901f601180d105ea0184006831b0dd61ecc3c285c10206078c0f2807d03cf3eac628908883cb052484741e381a241c47d38b6920f1066e2e283f1033507861f8874b12d22f7c1e441d581c239fa0e7c5c506d1023e112808e818f0204754406780ce018c76940b7816e031a0e3ceb10b363ab20e2c2051e2d070e0438f50812f100411b8be31312462404b81fe83673c5c0a48eb0834b3b0c2cd8ec08317018c0a64187897a41d2064cf1f0b363c82041c0c90b4e096c041813e82f301a40bbc03105aa10343c190e5070105c67bb859b1ee9024e839859b20ed00de2588bf903fa34b44f782af0126177c01b416d80260682063c2bf018e3d4a0a5d08d0b3642220a4c013058505060298bf91a5a02b414787dc810f06f469a8086820b02cc082403d81ae00f209ac0d9064d034e00980d282630c0c1804125826a09f207fca45002d02de0328130815b0abc4de404d809a005a01fc03f002d02a605d8322806f13e40f140059e7603647fa8005002e3f4a014c24300ce00a465c8af10e4a1e6c0d24005824a3fc40028173016e00140b98037041a001405681fd05ce038c1e080ff0152)))) (q (q (ReplayFast.packedGroup 6 0x3dc400b85a5028a39d401c8f7f00a23b4c0338c8302d900e601c8d0f047100e60478009158208e2004cf5d015600240b880170b8600c430d86b706de24cc01c809f020a1404091806f1ede01ec7aa40098b86005c00481291ece00c430d86b706de24cc01c809f020a1404091806f1ee63d6c03dc21f012900260668017001203147b340098b36005c25d80d709220144769807b07621d2c1c78f7107ce018c5a18b9700121e5a03dc017097601ec06bc05107260fc42cd8ed31ee2018c36f40cd9ef608b400b80c580620c3403740bf87160fe418c40a38006045a04dc0df1e5d02461db8100811f0bec11c4087800e016c002408590960f0406c803f0d9207bc2d58159009e098420f835e8107282c0dd8235059101ce1b9839d06fe35aa038c22f014a0ad40ff893080df048c1fc80cc80db3c2c0698f5a80d703e47ed405f9a5a01766178a9102861ca2027c2c904360aaa021c37100dd00c655d821b036e06ec15682c8805315dc55d85c10b4a212c07d83c104a604fc1c6807504c2086c64a8136804733dc40440038086168c0188023000e000c7f14023809e010c0038031053e0014014805d004616845d38ffd00be0c3c7ff405f8976038440487ab21ae2dc42db808e809f010c0038ff70063008c01480e10086017401885a30b42016c027859d00be000c82f906920d612ec281815f01360a6a02fc59d009e010c02d80230052017401885a120fe425c84a85030976057c031814f1e25013e2ce808d1e26008c2d0804300ba00a4070801d001a017c834866f009e3df202fc0230086017401480e1006206aa014c04300be00a4068820880bf010c068805f00d61674038406b800e3e1a02fc02300ba017c02180d1000e3e1c068806d00e6083c25d80d11012018c3d590d70b3a2dc40358ee480e7016c113406d80b603447da80d100da140c7d4406d8976034423d87ab21ae433c5b883b1071e0f9c08d8fb903ba042a02fc5a1008603440038fc90b3a3e4202ec05d0b46063a02ec043000e168c7f8404f80be0172021c5a500860764027815b095a1adc253896b0381013e02185a30b4a013c81a859d1fa9013e011804f004601b42d28083208e140c039818b1dfd020e011806d008616942ce8fe10a06062c77680738dee0ec40b5406d8086169418840438b4a010c0cd902480af0854181404b8b363e62023d0350b3640da021c5a30b4a408c2d2804702ca010a023c14105dd010e01185a51f2a040c77d40238b4a006e81380070625003e01587a0801b000c068800f022a00340038219010203cc0118069040d003e00180c50086003c068800d01b2006c070807303aa0664797401b80860034068801b02fe07e2021c0030086035c040404381a20364022800302420034068801b0422008e02180230dfd010e007800d00b6167483f81a1212d003e00680d902f90036003800301b23fd400280d101f23e1c1a48ff905b6168c5138ff3010212d47fb80691d0e2b2c3d98809056602447ff4003800e000c0028043001a03742ce80d1001e0e7c03840438006001c160400d836205fa001c04b0406015c0c7800d00ae004402580d100b6000c2ce859f00da020a001c003003a3ea40a68c9e801b015c008804b20e200c483e806901ba03447d5801d0dd21d24006908b008e010a02bc0110096001c7fa8ff101a20d9c7c3805704e61fdc777850100c2006409d4057800e3fd402b80551fed020e0688045010607ac10840838062016c5d0811f0f6642748408187101101b62f580d1008a01b40348211013603c2036c0d1008a016c036907f052e052c851406d8bd6194407a80f1029a428202bc0071fe601a47f8814d1ffd012e074839f001d00a60038332801f001c106400b800e3e1c7f88e8700963fda003c00f042a00a40038bef001500a606880571f3a028c0144057814600a406880a3008a015c8258f0520ae413c018801903c60cd202bc0070106043c05f800701a201b4022805720963c148278019010901b60e78007800e01b40688fa880db003c043808100d9021e10a808301a2001c7d3800b03ea3e7476f806302ee06bc7d780f50146015c30d86b702b603345e182ad061a021a003c215037a059400340f1a10a07a40789080800f001c040800a80db0854005400f837a0592003c1bd02ca0854003906f010600c48268f0f0422006400780e1066a326c84280f52101003e83e8c73073d001e10a8007001e412c23780298106002c02b81f5035e00a2007c00701c211bc0418031001607d40d7806d0032018c0078ba1066a1e143cd815d09123d940bc815b019a048c1c581a9030505e6829846f00ad057600581af010603d42e0905700ae02be30d86b7019a0444350406d801606bc04181f508de3c1402b8029819a01b46d58182800f08540418029000e41c2014c15d0032020c05781fb0062018c375818101060bec82780291ec102be04180d103e600c40ae80630032020c375800f015e03d40bc908a815f057400c806300621bac37487490106060417d80ae830305e402b904e82f31e6c3c280830c3a09ea0aec08303ca3c42051c0070107085404140858326078c02e8f508107020c101808307ee028c005408381060214028cbe3046e100402886f6810706f4042823702ba020a0b2cbe3046e020c2008cad0ded02961be8403045d) (ReplayFast.packedGroup 6 0x26014803f0012075c0db8a0b043e009c2d280370b3616dc846904f211605a41018001013a00c400a8f60806f00fc00481d71a5a01fa004c03f209e002407582a7006a166c128403580a60262004c035005e00fc06e8037028a0c942d285a9043e3eac845908f02d223947b090d70012366c7884037806a3aac7d5802901ba000c034806118ca003c83e4035807e0ec41db83911d5600ce5128107022500a6019803f002f16ac00c884b077e0f0400b8577005200c409f80a106d628dc6de807a806700fc0198035042a418a01ac0330b5606540d2803f0d92075c42583b101ba080c8588069000631c2019c5ab032a00fc36481d7034a212c1d880dd0b3600ac8328203216601a400182508057085401f4027836a074c0e681d0804b080c83f401f876e009401980dd066a02f417a84910bf900660a280ad03fa13ec12a401790960efc1e08c1900bd00561b7836d06d636f40378b930cee04e40ce80db00f6010c512400f807e02341f98a7b06c2022c22d8151134d002651281f1011e033a001c02106821ff2000c0090002013400182b08013000c06c8001009a034403580a30ebd000e00080d100b603e47fc805b010e000438380b2800303640038001000605d417740038b86002405780010006003c003821503ee05940988007205a409400a802f008a001c03b833b205500560178045000e40b414680351016012c00c86eb0f660164813400f800e011a004c57b07f20494051812280070bcc00181f7010200040b28215000e003c2c7801500123d0c008809f00e202944c4809501b602d40aa80be802b170c091838f012e049a004c3e70012056c4b582a0801307dc040800102ca001c03880351312087c004400f80060cac0fb80810002059400385c301aa01c405280351312185c06d821f01ae17841f383ff001e00247a1400f848e0c82004c1670d963a5a001c1f7010200044c2813500e22624001839317460ffc2ee80e7027d000e0018985026a0d440048185075900264c28001065607dc0408071014a08540018165026a036c004898901ae087c00382e1026213cc04d81cb060a059c0138b912039002621a832080030004560800f0012212c04286c9078203ec129916503de026c0c185410395002600780010b4a051400a804f095200245bd813d071d00560008ac1012602ac000800f1582067c00b81f70029005e2d281451436098c1b08ac508022794037401595820d440cf80730b4a051405585c3007201d402880ff087600ac8b18083028e005420781c70672071406089a1127e04640534015805641f409582f500f9003e1c983ff07f20e4400085a5028a003c0f781ed030600541e4809b027e039c2ec81ca802b000400781ed03de060c2d2814507260fe42fe8dd103ae02ac10a81f7002a098c0378ac4802b2e8c1c883b107260f9c2fe85a5028a02ac56085c3007202dc41085ff06be176413081cb009e1404022801707a61e6c00a816f0195005600f80d30dd6005403282dd00763b8200bc04501623aa2007c39307f20e442d2814503ee193c36481b70bba0f244108bac8013013c18680488003003c10a80a103ee00dc05b80170012186c2c78145038e009442381ef03da060c00083e70ec6019c1b580a900da36f415a81610376140410f80450d9603242078ad5140a12f4032406d8012211c0f680010ec6019c0f78183001e00dc00b81f70c3601240b7822080930fe41c1851500f604240e585df03750006004884703ae003c0558215014207dc01b80b7002e186c2c78145038e0e4c1c784910762088405c8339081e02ec02480d300da00047924037801e0e54004858f028a186c0508a1b01a2211c01b8393033e0d8201bc76313ca01bc033400f801e00242c781450c36071a007c0090b1e051430d80a1001e212c36483b1077e19f40eb81ed01b6019c0378037017202ec0698f168177038c84640b9840a034c2cd80e3211101b600f806d1e52092c2088b1e8163034c06440a986d60d6c174406f84be0472007c0090c36024a004caa30b860334186806f06de0db41b580b117e2028410a81f701ba039415a80b9144a06ec50586a907ce0fe44f2916b043e0724280851502ae10e405d80090456031405d80b707a61e6c0548b0901da0bc400740a9817602dc0b180a902760a1a066c0b10062013c04184031006262406680d78d76177c09240cd8b861a84018804f0162020c20188031312044405f40c58662166c1a140bf8b8602e42ef86a2817304941c98537169902ce0068fe281170fec3a2808a813f186c0ad85c3017e048a04dcc1912d9025e35d8124812b0db417f408f85f20bdc62640778b3640f202fc0f707dd00de1698f670072343c00440179ec2023c1698f67002e00c416585a901de01d401b80510072186402f801101ba19c425a809500ee0bc40a980971e6102560128e72811f0e5401c80091ed63d947b08f69017212647af405f85a63d9c00b81f1064a2d845f1805e80eb014403a407b831a058203ac215016d019e0f785c30592086c12440398472005c03a81d700ce00e42d28145063a3d747b18f611ce602447974075802e211c059404f854e086c02781b680cf005c01b8238807317042d2801710961b2407d83c103de00e40ac804f083e04fc1308075180100e600b80291ece026c16b859b05b6)) (q (ReplayFast.packedGroup 5 0xfc00387ab0082435c75687f3076200cc1c8400780120e54000902908de001c007907f00163ab4002800120a201a40048089032d002e004846f000240a44ac803e800f0024017846f000240a401f800520a203747898061000e04b4848833b0049001e0008f1300120bb44358001001200bc06e800520a2018463540058002002423780d1000a001c01e9072800f000410a8ff7001203447d6801d08de065c0a782031e26018c83f400580020014814800901a23eb410a8ff700b6425c237801b1d5a01e484a859f21261a6c848800720e62424012400780020024002902901a23eb410a8ff700363ab42cf909300f2292484a4005801211bc015400180020014004846f042a00fc15d40018b3a0014003800b1fa60014004846f04060594000902500ae0534818400b800e004c00b8015001211bc01f85a90a66075c0a281c701220524061809d0015005e009800908de00fc00384bd005e037400b80150b36071c0a2895904061694108908302a60b4200ac00908de00fc55d8035072a080c000809d006208440cb82f503e20c94096801500b9005e004846f007e01040a48a530922005c55d8035040617f4108801f1e31005e2fe81c48027001c004846f007e12f406e8203209a004c2d480c3028a416475080411011004e004846f0406413401f80dd20ae03f40d68f51000200c482c812f1725001e2ce8005000e40747f1904b0b36005c82a4007800a002423780070026080c8124013800e004c00c800908de212c1d8803f0d92075c06e81b90002031c04e821100050066004846f007e1b240f7859b03723ea401a9082802700242378007040641ba003c59d001211bc06e8069000e00fc00980210b5205142998ea703ae00640018b45076244141c8849102f6000483d40198b3a001c00980210b520062010c00908de00fc01082a7006a024a010c069004216940049079097e11bc01f83cb01ba024c000809d006241ec00a8a350ff5008683c8009097e11bc269803f01ba05142998ea703ae07bc6ef801901d6000c09982770b662a0a00cc00908de00fc7d380190125004e034800908de00fc6d18013002e071a009c00101ba212c1d8800908de00fc36481d7000600842d5809d0016004c1948c9e80170024237803f1dbe00640e24007800a3f4c811800500d2001c0009030800f00141518e970042002406e81a102ca0baa002c00908de001c02a80270b3a002425e8395005a001c06e8005053e3ffc0a6802301a2018c1d8800b04523bba013c007128a009c003859d000a04340688172804f001c006859d1fc5006e0ed86d8801303a400d803f042a4224004802920e1) (q (ReplayFast.packedGroup 1 0xe0028001001211bc06e902920a200fc00390730d92212c6d181d707623ab4005800300d2018483f82191e25002e0008cd0800f002423780012052) (ReplayFast.packedGroup 0 0x1100020014001800d20a1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34799 : (runProg 6 (evenMask 217) (s34799,get4 s34799 0) p34799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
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
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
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
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h11 h25 h50 h66 h67 h69 h75 h77 h89 h98 h116 h118 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,Z7532,(R u1 Z3 1)⟩,⟨(R Z1041 u116 116),Z4948,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z5616 u127 127),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R Z2835 u127 127),(R (R Z6518 u25 25) u89 89),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z287,Z4226,(R (R Z7708 u25 25) u89 89),Z287⟩,⟨(R u32 Z1218 32),Z5042,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2113,(R Z5801 u127 127),Z2113,Z2113⟩,⟨Z3082,(R Z6758 u116 116),Z3082,Z3082⟩⟩,⟨⟨Z495,Z4574,Z495,Z495⟩,⟨(R u96 Z1458 96),Z5241,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,Z6024,Z2295,Z2295⟩,⟨Z3359,Z6968,Z3359,Z3359⟩⟩,⟨⟨Z724,(R Z4812 u127 127),Z724,Z724⟩,⟨(R u96 Z1654 96),Z5404,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2481 112),Z6222,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3647,Z7167,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3998,(R Z7572 u116 116),(R u11 (R u1 Z90 1) 11)⟩,⟨Z1100,Z4970,Z1100,Z1100⟩,⟨Z2010,Z5684,Z2010,Z2010⟩,⟨(R u113 Z2933 113),Z6592,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z316,Z4294,(R (R Z7731 u25 25) u89 89),Z316⟩,⟨(R Z1328 u25 25),Z5068,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u98 Z2170 98),(R Z5837 u127 127),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3152 u127 127),(R (R Z6818 u25 25) u89 89),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R u11 Z525 11),Z4682,(R u11 Z525 11),(R u11 Z525 11)⟩,⟨(R u32 Z1532 32),(R Z5312 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2348,Z6074,Z2348,Z2348⟩,⟨Z3425,Z7013,Z3425,Z3425⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4877,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5470,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2612 113),(R Z6380 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3677,Z7231,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z160,Z4066,(R Z7619 u116 116),Z160⟩,⟨Z1155,Z4992,Z1155,Z1155⟩,⟨Z2028,Z5714,Z2028,Z2028⟩,⟨Z2985,Z6640,Z2985,Z2985⟩⟩,⟨⟨Z354,Z4382,(R Z7838 u116 116),Z354⟩,⟨(R u11 Z1370 11),Z5128,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨(R u11 Z2208 11),(R Z5870 u127 127),(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3222,(R Z6863 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R Z613 u75 75),Z4745,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u32 Z1574 32),Z5349,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2386 112),(R (R Z6127 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3467,Z7092,Z3467,Z3467⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4913,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u98 Z1846 98),Z5529,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6424,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3759,Z7274,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4134,Z7665,(R u1 Z200 1)⟩,⟨Z1192,Z5014,Z1192,Z1192⟩,⟨(R u112 Z2067 112),Z5765,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3028,Z6714,Z3028,Z3028⟩⟩,⟨⟨(R u1 Z415 1),Z4470,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1420 32),Z5195,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),Z5982,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3321,Z6908,Z3321,Z3321⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4769,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u32 Z1631 32),Z5373,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2432 112),Z6182,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3540,(R (R Z7121 u25 25) u89 89),Z3540,Z3540⟩⟩,⟨⟨Z997,Z4932,Z997,Z997⟩,⟨(R (R Z1920 u69 69) u97 97),Z5574,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6466,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3852,Z7500,Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,Z7542,(R u1 Z9 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4952,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1983,Z5638,Z1983,Z1983⟩,⟨(R Z2839 u127 127),(R (R Z6526 u25 25) u89 89),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z4246,(R (R (R Z7712 u25 25) u89 89) u116 116),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1232 96),Z5048,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2130 u97 97),Z5823,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3101,Z6797,Z3101,Z3101⟩⟩,⟨⟨Z504,Z4598,Z504,Z504⟩,⟨(R (R Z1489 u13 13) u25 25),Z5256,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2326,Z6035,Z2326,Z2326⟩,⟨Z3378,(R Z6976 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u77 Z764 77),Z4822,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1658 96),Z5410,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2485 112),Z6232,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3653,Z7208,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4014,(R (R (R Z7582 u25 25) u89 89) u116 116),(R u1 Z100 1)⟩,⟨(R u118 Z1125 118),Z4974,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2016,Z5694,Z2016,Z2016⟩,⟨Z2958,Z6604,Z2958,Z2958⟩⟩,⟨⟨Z323,(R Z4310 u127 127),(R Z7786 u116 116),Z323⟩,⟨Z1348,Z5078,Z1348,Z1348⟩,⟨(R u98 Z2177 98),(R Z5852 u127 127),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z3157 u127 127),(R (R Z6831 u25 25) u89 89),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R u11 Z533 11),Z4710,(R u11 Z533 11),(R u11 Z533 11)⟩,⟨(R u96 Z1546 96),Z5328,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),Z6086,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3436,Z7032,Z3436,Z3436⟩⟩,⟨⟨Z883,(R Z4900 u127 127),Z883,Z883⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z5487 u127 127),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2616 113),Z6396,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3697,(R (R Z7240 u25 25) u89 89),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z164,Z4082,Z7628,Z164⟩,⟨Z1163,Z4996,Z1163,Z1163⟩,⟨(R u48 Z2035 48),Z5726,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2994 u114 114),Z6652,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z377,Z4406,Z377,Z377⟩,⟨(R Z1382 u25 25),Z5154,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2229,Z5903,Z2229,Z2229⟩,⟨Z3236,(R Z6872 u116 116),Z3236,Z3236⟩⟩,⟨⟨(R u77 Z645 77),Z4751,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1578 32),Z5356,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),Z6142,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3505,(R Z7101 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z969,(R Z4920 u127 127),Z969,Z969⟩,⟨(R Z1869 u116 116),Z5543,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2718 113),Z6434,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3763,(R Z7281 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4158,(R Z7676 u116 116),(R u1 Z213 1)⟩,⟨Z1197,Z5019,Z1197,Z1197⟩,⟨(R u112 Z2074 112),Z5775,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3047 u127 127),Z6723,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4486,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u32 Z1430 32),Z5200,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2261 48),Z5994,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3326,Z6914,Z3326,Z3326⟩⟩,⟨⟨Z688,Z4775,Z688,Z688⟩,⟨(R u32 Z1642 32),Z5377,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2463 48),(R (R Z6190 u25 25) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3589,(R (R Z7126 u25 25) u89 89),Z3589,Z3589⟩⟩,⟨⟨Z1010,(R Z4936 u127 127),Z1010,Z1010⟩,⟨(R Z1946 u34 34),(R Z5580 u127 127),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6480,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3859,Z7508,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3885,Z7550,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨Z1072,Z4960,Z1072,Z1072⟩,⟨Z1993,Z5658,Z1993,Z1993⟩,⟨(R Z2866 u54 54),Z6570,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z299 u66 66),Z4262,(R (R (R Z7719 u25 25) u89 89) u116 116),(R Z299 u66 66)⟩,⟨(R u96 Z1241 96),(R Z5056 u127 127),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,(R Z5827 u127 127),Z2136,Z2136⟩,⟨Z3108,Z6803,Z3108,Z3108⟩⟩,⟨⟨(R Z510 u66 66),Z4638,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R Z1514 u89 89),Z5279,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2335,Z6050,Z2335,Z2335⟩,⟨Z3392,(R (R Z6985 u25 25) u89 89),Z3392,Z3392⟩⟩,⟨⟨Z777,(R Z4848 u127 127),Z777,Z777⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z5416 u127 127),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2514 113),(R (R Z6359 u25 25) u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3660,Z7213,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4034,(R (R Z7587 u25 25) u89 89),(R u1 Z104 1)⟩,⟨(R u118 Z1131 118),Z4979,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2020,Z5700,Z2020,Z2020⟩,⟨(R u50 Z2964 50),Z6616,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z336,Z4334,(R Z7797 u116 116),Z336⟩,⟨(R Z1354 u89 89),Z5086,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u98 Z2182 98),(R Z5859 u127 127),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3181,(R (R Z6836 u25 25) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z565,(R Z4730 u127 127),Z565,Z565⟩,⟨(R u96 Z1556 96),Z5335,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),Z6100,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3454,Z7045,Z3454,Z3454⟩⟩,⟨⟨(R u50 Z899 50),Z4905,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1818,(R Z5507 u127 127),Z1818,Z1818⟩,⟨(R u50 Z2641 50),Z6404,(R u50 Z2641 50),(R u50 Z2641 50)⟩,⟨Z3704,(R (R Z7245 u25 25) u89 89),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z186,Z4098,(R (R (R Z7637 u25 25) u89 89) u116 116),Z186⟩,⟨Z1180,(R Z5001 u127 127),Z1180,Z1180⟩,⟨(R u48 Z2044 48),(R Z5731 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,(R Z6672 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z385,Z4430,Z385,Z385⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z5171 u127 127),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2238 u75 75),Z5956,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6893,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u77 Z651 77),Z4755,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1582 32),(R Z5362 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),Z6156,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3519,(R (R Z7107 u25 25) u89 89),Z3519,Z3519⟩⟩,⟨⟨(R Z985 u67 67),Z4924,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z5550 u127 127),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2725 113),Z6448,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3824,Z7489,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z258,Z4194,(R (R Z7698 u25 25) u89 89),Z258⟩,⟨Z1201,(R Z5028 u127 127),Z1201,Z1201⟩,⟨Z2084,Z5780,Z2084,Z2084⟩,⟨(R Z3051 u127 127),Z6735,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z472,Z4502,Z472,Z472⟩,⟨(R u96 Z1444 96),Z5205,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),Z6002,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,Z6951,Z3333,Z3333⟩⟩,⟨⟨(R Z694 u13 13),Z4790,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1646 96),(R Z5389 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),Z6202,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3616,(R Z7146 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z1018,Z4940,Z1018,Z1018⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5584,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨Z2797,(R (R Z6498 u25 25) u89 89),Z2797,Z2797⟩,⟨Z3863,(R (R Z7513 u25 25) u89 89),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3982,Z7563,(R u1 Z40 1)⟩,⟨(R Z1091 u69 69),Z4966,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z2004,Z5667,Z2004,Z2004⟩,⟨(R u113 Z2921 113),(R Z6578 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z308,Z4278,(R (R Z7727 u25 25) u89 89),Z308⟩,⟨(R u96 Z1247 96),Z5061,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2164 98),Z5832,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6809,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u11 Z519 11),Z4662,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1522 32),Z5301,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u77 Z2339 77),(R (R Z6060 u25 25) u89 89),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3397,(R (R Z6990 u25 25) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4868,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5453 u127 127),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6372,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3668,(R Z7221 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z154,Z4050,Z7603,Z154⟩,⟨Z1142,Z4986,Z1142,Z1142⟩,⟨Z2024,(R Z5707 u127 127),Z2024,Z2024⟩,⟨Z2976,Z6626,Z2976,Z2976⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4358,Z7815,(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1358 u89 89),(R Z5101 u127 127),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u11 Z2202 11),(R Z5865 u127 127),(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3191,Z6853,Z3191,Z3191⟩⟩,⟨⟨Z591,Z4736,Z591,Z591⟩,⟨(R u96 Z1560 96),Z5344,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),Z6116,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3462,Z7083,Z3462,Z3462⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4909,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R Z1839 u34 34),(R Z5520 u127 127),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2645,Z6416,Z2645,Z2645⟩,⟨Z3733,(R Z7266 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4118 u127 127),(R (R Z7642 u25 25) u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨Z1187,Z5009,Z1187,Z1187⟩,⟨(R u112 Z2058 112),Z5750,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3018,Z6700,Z3018,Z3018⟩⟩,⟨⟨Z404,Z4446,Z404,Z404⟩,⟨Z1413,(R Z5191 u127 127),Z1413,Z1413⟩,⟨Z2242,Z5964,Z2242,Z2242⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6903,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u77 Z660 77),Z4762,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1603 96),Z5367,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),Z6166,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3528,Z7115,Z3528,Z3528⟩⟩,⟨⟨Z991,Z4928,Z991,Z991⟩,⟨Z1905,Z5562,Z1905,Z1905⟩,⟨(R u118 Z2774 118),Z6458,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3829,(R Z7495 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z263,Z4210,(R (R Z7703 u25 25) u89 89),Z263⟩,⟨(R u32 Z1210 32),Z5033,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z5785 u127 127),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3075,Z6750,Z3075,Z3075⟩⟩,⟨⟨Z479,Z4530,Z479,Z479⟩,⟨(R u96 Z1451 96),Z5227,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),Z6014,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3341,Z6959,Z3341,Z3341⟩⟩,⟨⟨(R u77 Z703 77),Z4804,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1650 96),Z5394,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),(R Z6210 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3620,Z7156,Z3620,Z3620⟩⟩,⟨⟨(R Z1037 u116 116),Z4944,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u118 (R u98 Z1962 98) 118),(R Z5597 u127 127),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2823,(R (R Z6506 u25 25) u89 89),Z2823,Z2823⟩,⟨Z3873,(R (R Z7518 u25 25) u89 89),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,Z7535,(R u1 Z4 1)⟩,⟨Z1042,Z4949,Z1042,Z1042⟩,⟨(R u118 Z1970 118),(R Z5624 u127 127),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2836,(R (R Z6520 u25 25) u89 89),Z2836,Z2836⟩⟩,⟨⟨Z288,Z4230,(R (R Z7709 u25 25) u89 89),Z288⟩,⟨(R u32 Z1219 32),Z5044,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2115,(R Z5813 u127 127),Z2115,Z2115⟩,⟨Z3088,Z6760,Z3088,Z3088⟩⟩,⟨⟨Z497,Z4578,Z497,Z497⟩,⟨Z1463,Z5247,Z1463,Z1463⟩,⟨Z2312,Z6028,Z2312,Z2312⟩,⟨Z3363,Z6969,Z3363,Z3363⟩⟩,⟨⟨(R u11 Z741 11),Z4816,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1655 96),Z5405,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2482 112),Z6224,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3649,Z7168,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R (R Z7579 u25 25) u89 89),(R u1 Z91 1)⟩,⟨Z1101,Z4971,Z1101,Z1101⟩,⟨Z2013,Z5689,Z2013,Z2013⟩,⟨(R u113 Z2936 113),Z6596,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z317,Z4298,(R (R Z7732 u25 25) u89 89),Z317⟩,⟨(R Z1330 u25 25),Z5074,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u98 Z2171 98),(R Z5842 u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z3153 u127 127),Z6822,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u11 Z530 11),Z4686,(R u11 Z530 11),(R u11 Z530 11)⟩,⟨(R u32 Z1533 32),Z5317,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),Z6076,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3427,Z7014,Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4882 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1796,(R Z5472 u127 127),Z1796,Z1796⟩,⟨(R u113 Z2613 113),Z6388,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3682,(R Z7232 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z161,Z4070,(R Z7620 u116 116),Z161⟩,⟨Z1160,Z4993,Z1160,Z1160⟩,⟨Z2029,Z5715,Z2029,Z2029⟩,⟨Z2988,Z6644,Z2988,Z2988⟩⟩,⟨⟨Z359,Z4386,Z359,Z359⟩,⟨(R u11 Z1377 11),Z5132,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨(R u11 Z2209 11),(R Z5871 u127 127),(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3232,Z6866,Z3232,Z3232⟩⟩,⟨⟨(R Z614 u75 75),Z4746,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1575 32),(R Z5351 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),Z6134,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3500,(R (R Z7096 u25 25) u89 89),Z3500,Z3500⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4915,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u98 Z1848 98),Z5530,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6426 u116 116),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3760,Z7275,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4138,(R Z7667 u116 116),(R u1 Z201 1)⟩,⟨Z1193,Z5015,Z1193,Z1193⟩,⟨(R u112 Z2070 112),(R Z5767 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3035,Z6717,Z3035,Z3035⟩⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4474,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,⟨(R u32 Z1424 32),Z5196,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2255 48),Z5984,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3322,Z6910,Z3322,Z3322⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4770,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u32 Z1632 32),Z5374,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2434 112),Z6184,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3564,(R (R (R Z7122 u25 25) u89 89) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z999,Z4933,Z999,Z999⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z5576 u127 127),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6468,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3854,(R (R Z7501 u25 25) u89 89),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,Z7543,(R u1 Z12 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4956,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1988,(R Z5642 u127 127),Z1988,Z1988⟩,⟨Z2840,(R (R Z6528 u25 25) u89 89),Z2840,Z2840⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z4250 u127 127),(R (R Z7714 u25 25) u89 89),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1235 96),(R Z5050 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2133 u97 97),Z5824,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3103 u116 116),Z6798,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z506 u66 66),(R Z4618 u127 127),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u77 Z1502 77),Z5262,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u77 Z2330 77),Z6036,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3384,Z6980,Z3384,Z3384⟩⟩,⟨⟨(R u77 Z765 77),(R Z4837 u127 127),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u98 Z1749 98),(R Z5411 u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2487 112),Z6350,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3654,(R Z7209 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4018,(R (R Z7584 u25 25) u89 89),(R u1 Z101 1)⟩,⟨Z1126,Z4976,Z1126,Z1126⟩,⟨Z2017,Z5695,Z2017,Z2017⟩,⟨Z2959,(R Z6606 u116 116),Z2959,Z2959⟩⟩,⟨⟨Z326,Z4314,Z7791,Z326⟩,⟨Z1350,Z5080,Z1350,Z1350⟩,⟨Z2178,Z5855,Z2178,Z2178⟩,⟨Z3165,(R (R Z6832 u25 25) u89 89),Z3165,Z3165⟩⟩,⟨⟨(R u11 Z534 11),(R Z4718 u127 127),(R u11 Z534 11),(R u11 Z534 11)⟩,⟨(R u96 Z1547 96),Z5330,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),Z6092,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3437,Z7040,Z3437,Z3437⟩⟩,⟨⟨Z894,(R Z4902 u127 127),Z894,Z894⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z5493 u127 127),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2617 113),Z6398,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3699,(R (R Z7241 u25 25) u89 89),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z165,Z4086,(R (R Z7634 u25 25) u89 89),Z165⟩,⟨Z1164,Z4997,Z1164,Z1164⟩,⟨(R u48 Z2038 48),Z5727,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2996 u114 114),(R Z6660 u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z378,Z4410,Z378,Z378⟩,⟨Z1404,(R Z5156 u127 127),Z1404,Z1404⟩,⟨Z2232,(R Z5930 u116 116),Z2232,Z2232⟩,⟨Z3264,Z6884,Z3264,Z3264⟩⟩,⟨⟨(R u77 Z647 77),Z4752,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1579 32),Z5357,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),(R Z6148 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3506,Z7103,Z3506,Z3506⟩⟩,⟨⟨Z971,Z4921,Z971,Z971⟩,⟨Z1871,Z5544,Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z6436,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3764,(R Z7282 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z218 u13 13),Z4162,(R Z7677 u116 116),(R Z218 u13 13)⟩,⟨Z1198,(R Z5020 u127 127),Z1198,Z1198⟩,⟨(R u112 Z2076 112),Z5777,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3048 u127 127),Z6727,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z459,Z4490,Z459,Z459⟩,⟨(R u32 Z1431 32),Z5201,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),Z5996,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3327,Z6915,Z3327,Z3327⟩⟩,⟨⟨Z689,Z4776,Z689,Z689⟩,⟨(R u96 Z1643 96),Z5379,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2465 48),(R (R Z6192 u25 25) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3613,(R (R Z7127 u25 25) u89 89),Z3613,Z3613⟩⟩,⟨⟨Z1015,Z4937,Z1015,Z1015⟩,⟨(R (R Z1950 u34 34) u54 54),Z5581,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2787,Z6484,Z2787,Z2787⟩,⟨Z3860,Z7509,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3886,(R Z7553 u116 116),(R u1 Z36 1)⟩,⟨Z1077,Z4961,Z1077,Z1077⟩,⟨Z1994,Z5661,Z1994,Z1994⟩,⟨(R u118 Z2869 118),Z6572,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z300,Z4266,(R (R (R Z7720 u25 25) u89 89) u116 116),Z300⟩,⟨(R u96 Z1242 96),Z5057,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2146,Z5828,Z2146,Z2146⟩,⟨Z3109,Z6804,Z3109,Z3109⟩⟩,⟨⟨(R Z511 u66 66),Z4642,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1519,Z5286,Z1519,Z1519⟩,⟨(R u77 Z2336 77),Z6054,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3393,(R (R (R Z6986 u25 25) u89 89) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4853,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z5417 u127 127),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2515 113),(R (R Z6360 u25 25) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3663,Z7215,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z4038,Z7598,Z141⟩,⟨(R u118 Z1134 118),Z4981,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2021,Z5703,Z2021,Z2021⟩,⟨Z2965,Z6620,Z2965,Z2965⟩⟩,⟨⟨Z346,Z4338,Z7800,Z346⟩,⟨(R Z1355 u89 89),(R Z5087 u127 127),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2185,(R Z5861 u127 127),Z2185,Z2185⟩,⟨(R Z3182 u54 54),(R (R Z6837 u25 25) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u11 Z567 11),Z4733,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u96 Z1557 96),(R Z5339 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),Z6102,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3455,(R Z7047 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u50 Z902 50),Z4906,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1825,(R Z5508 u127 127),Z1825,Z1825⟩,⟨(R u50 Z2642 50),(R (R Z6406 u25 25) u89 89),(R u50 Z2642 50),(R u50 Z2642 50)⟩,⟨Z3706,(R (R Z7246 u25 25) u89 89),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z187,Z4106,(R (R Z7639 u25 25) u89 89),Z187⟩,⟨Z1181,Z5002,Z1181,Z1181⟩,⟨(R u48 Z2047 48),Z5743,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3005,Z6692,Z3005,Z3005⟩⟩,⟨⟨Z400,Z4434,Z400,Z400⟩,⟨(R (R Z1410 u75 75) u89 89),Z5178,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2239 u75 75),Z5958,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6895 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u77 Z654 77),Z4756,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1599 96),Z5363,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),Z6160,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3521,Z7110,Z3521,Z3521⟩⟩,⟨⟨(R Z986 u67 67),Z4925,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5551,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2726 113),(R (R Z6449 u25 25) u89 89),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3825,(R (R Z7490 u25 25) u89 89),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z260,Z4198,(R (R (R Z7699 u25 25) u89 89) u116 116),Z260⟩,⟨(R u32 Z1203 32),Z5029,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5781,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3054,(R (R Z6737 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z474,Z4506,Z474,Z474⟩,⟨(R u96 Z1445 96),Z5213,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),Z6004,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3335,Z6955,Z3335,Z3335⟩⟩,⟨⟨(R Z695 u13 13),(R Z4798 u127 127),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1647 96),Z5390,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),Z6204,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3617,Z7150,Z3617,Z3617⟩⟩,⟨⟨Z1027,Z4941,Z1027,Z1027⟩,⟨(R u98 Z1957 98),(R Z5585 u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2807,(R (R Z6500 u25 25) u89 89),Z2807,Z2807⟩,⟨Z3866,(R (R Z7514 u25 25) u89 89),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3986,Z7566,(R u1 Z41 1)⟩,⟨(R Z1093 u69 69),Z4967,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨Z2006,(R Z5671 u127 127),Z2006,Z2006⟩,⟨(R u113 Z2924 113),(R Z6580 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z309,Z4282,(R (R Z7728 u25 25) u89 89),Z309⟩,⟨Z1250,Z5064,Z1250,Z1250⟩,⟨Z2165,Z5833,Z2165,Z2165⟩,⟨Z3138,Z6810,Z3138,Z3138⟩⟩,⟨⟨(R u11 Z521 11),Z4666,(R u11 Z521 11),(R u11 Z521 11)⟩,⟨(R u32 Z1523 32),(R Z5302 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u77 Z2340 77),Z6066,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3399,(R (R Z6991 u25 25) u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4870,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1787 u33 33),Z5454,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u50 (R u49 Z2524 49) 50),Z6376,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3670,Z7223,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z156,Z4054,(R Z7606 u116 116),Z156⟩,⟨Z1148,Z4988,Z1148,Z1148⟩,⟨Z2025,Z5710,Z2025,Z2025⟩,⟨Z2978,Z6628,Z2978,Z2978⟩⟩,⟨⟨(R Z350 u69 69),Z4370,Z7828,(R Z350 u69 69)⟩,⟨Z1359,Z5105,Z1359,Z1359⟩,⟨Z2203,Z5866,Z2203,Z2203⟩,⟨(R u118 Z3192 118),Z6855,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z606,Z4737,Z606,Z606⟩,⟨(R u96 Z1561 96),Z5345,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),Z6118,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3463,(R (R Z7084 u25 25) u89 89),Z3463,Z3463⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4910,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1843,Z5524,Z1843,Z1843⟩,⟨Z2646,Z6418,Z2646,Z2646⟩,⟨Z3735,Z7268,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4122,(R Z7654 u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨Z1188,Z5010,Z1188,Z1188⟩,⟨(R u112 Z2061 112),(R Z5751 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6704,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z405,Z4458,Z405,Z405⟩,⟨(R u32 Z1414 32),(R Z5192 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),Z5974,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3317,Z6904,Z3317,Z3317⟩⟩,⟨⟨(R u77 Z663 77),Z4765,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1604 96),Z5368,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),Z6168,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3530,Z7116,Z3530,Z3530⟩⟩,⟨⟨Z992,Z4929,Z992,Z992⟩,⟨Z1911,Z5563,Z1911,Z1911⟩,⟨(R u118 Z2775 118),Z6460,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3830,Z7497,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z265,Z4214,(R (R Z7704 u25 25) u89 89),Z265⟩,⟨(R u32 Z1212 32),Z5034,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2109 u33 33) u57 57),Z5786,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3077,Z6751,Z3077,Z3077⟩⟩,⟨⟨Z481,Z4542,Z481,Z481⟩,⟨(R u96 Z1452 96),Z5231,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),Z6016,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3351,(R (R Z6960 u25 25) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R u77 Z705 77),Z4805,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1651 96),(R Z5396 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),(R Z6212 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3642,(R Z7159 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z1038 u116 116),Z4945,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u98 Z1963 98),Z5610,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2829,(R (R Z6508 u25 25) u89 89),Z2829,Z2829⟩,⟨Z3874,(R (R Z7519 u25 25) u89 89),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,Z7537,(R u1 Z5 1)⟩,⟨Z1044,Z4950,Z1044,Z1044⟩,⟨Z1977,Z5628,Z1977,Z1977⟩,⟨(R Z2837 u127 127),(R (R Z6522 u25 25) u89 89),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z289,Z4234,(R (R Z7710 u25 25) u89 89),Z289⟩,⟨(R u32 Z1221 32),(R Z5046 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2116,(R Z5815 u127 127),Z2116,Z2116⟩,⟨Z3094,Z6762,Z3094,Z3094⟩⟩,⟨⟨Z498,Z4582,Z498,Z498⟩,⟨Z1466,Z5252,Z1466,Z1466⟩,⟨(R Z2318 u13 13),Z6030,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3372,(R (R Z6971 u25 25) u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u11 Z742 11),Z4817,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u96 Z1656 96),(R Z5407 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2483 112),Z6226,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3651,Z7202,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4006,(R (R Z7580 u25 25) u89 89),(R u1 Z92 1)⟩,⟨Z1116,Z4972,Z1116,Z1116⟩,⟨Z2014,(R Z5692 u127 127),Z2014,Z2014⟩,⟨Z2946,Z6600,Z2946,Z2946⟩⟩,⟨⟨Z320,Z4302,(R Z7776 u116 116),Z320⟩,⟨Z1333,Z5075,Z1333,Z1333⟩,⟨Z2172,(R Z5849 u127 127),Z2172,Z2172⟩,⟨(R Z3155 u127 127),Z6827,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R u11 Z531 11),(R Z4690 u127 127),(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1534 32),Z5319,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),(R Z6078 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3433,Z7019,Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4890,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1797,Z5473,Z1797,Z1797⟩,⟨(R u113 Z2614 113),Z6390,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3684,Z7234,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z162,Z4074,(R Z7621 u116 116),Z162⟩,⟨Z1161,Z4994,Z1161,Z1161⟩,⟨Z2030,(R Z5716 u127 127),Z2030,Z2030⟩,⟨Z2991,Z6646,Z2991,Z2991⟩⟩,⟨⟨Z360,Z4390,Z360,Z360⟩,⟨(R u11 Z1379 11),(R Z5137 u127 127),(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2223,(R Z5872 u127 127),Z2223,Z2223⟩,⟨Z3234,(R Z6870 u116 116),Z3234,Z3234⟩⟩,⟨⟨(R Z616 u75 75),Z4747,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1576 32),Z5353,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),Z6138,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3501,Z7098,Z3501,Z3501⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4916,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1853,(R Z5531 u127 127),Z1853,Z1853⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6428 u116 116),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3761,(R Z7279 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4142,Z7670,(R u1 Z206 1)⟩,⟨Z1195,Z5016,Z1195,Z1195⟩,⟨(R u112 Z2071 112),Z5771,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3041,Z6719,Z3041,Z3041⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4478,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u32 Z1425 32),Z5197,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2259 48),(R (R Z5986 u25 25) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3323,(R Z6911 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4772,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u32 Z1633 32),Z5375,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),Z6186,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3566,(R (R Z7124 u25 25) u89 89),Z3566,Z3566⟩⟩,⟨⟨Z1005,Z4934,Z1005,Z1005⟩,⟨(R (R Z1923 u69 69) u97 97),Z5577,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6472 u116 116),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3855,Z7504,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3883,(R Z7546 u116 116),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4957,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1989,(R Z5649 u127 127),Z1989,Z1989⟩,⟨(R Z2864 u54 54),(R (R Z6530 u25 25) u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4254,(R (R Z7715 u25 25) u89 89),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1236 96),(R Z5053 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2134 u97 97),Z5825,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3104 u116 116),(R Z6800 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z507 u66 66),Z4626,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u77 Z1508 77),Z5269,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2332,Z6046,Z2332,Z2332⟩,⟨Z3385,(R (R Z6983 u25 25) u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u77 Z766 77),Z4840,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5412,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2511 113),(R (R Z6357 u25 25) u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3656,Z7211,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4022,(R (R Z7585 u25 25) u89 89),(R u11 (R u1 Z102 1) 11)⟩,⟨Z1127,Z4977,Z1127,Z1127⟩,⟨Z2018,(R Z5697 u127 127),Z2018,Z2018⟩,⟨(R u50 Z2961 50),(R Z6608 u116 116),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z334,Z4318,Z7792,Z334⟩,⟨Z1351,Z5082,Z1351,Z1351⟩,⟨(R u98 Z2179 98),(R Z5856 u127 127),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3177,(R (R (R Z6833 u25 25) u89 89) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u11 Z536 11),Z4722,(R u11 Z536 11),(R u11 Z536 11)⟩,⟨(R u96 Z1548 96),Z5332,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),Z6096,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3451,Z7041,Z3451,Z3451⟩⟩,⟨⟨(R u50 Z896 50),(R Z4903 u127 127),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z5498 u127 127),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u50 Z2639 50),Z6400,(R u50 Z2639 50),(R u50 Z2639 50)⟩,⟨Z3701,(R (R (R Z7242 u25 25) u89 89) u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z184,Z4090,(R (R Z7635 u25 25) u89 89),Z184⟩,⟨Z1167,Z4999,Z1167,Z1167⟩,⟨(R u48 Z2039 48),Z5728,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2997 u114 114),(R Z6664 u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z379,(R Z4418 u127 127),Z379,Z379⟩,⟨(R (R Z1407 u75 75) u89 89),Z5157,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2236,Z5942,Z2236,Z2236⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6889,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 Z648 77),Z4753,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1580 32),Z5358,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),Z6153,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3512,Z7104,Z3512,Z3512⟩⟩,⟨⟨Z980,Z4922,Z980,Z980⟩,⟨Z1873,Z5547,Z1873,Z1873⟩,⟨(R u113 Z2720 113),Z6440,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3820,Z7290,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z247,Z4166,Z7683,Z247⟩,⟨Z1199,Z5021,Z1199,Z1199⟩,⟨Z2079,(R Z5778 u127 127),Z2079,Z2079⟩,⟨Z3049,Z6729,Z3049,Z3049⟩⟩,⟨⟨Z470,Z4494,Z470,Z470⟩,⟨(R u32 Z1432 32),Z5202,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),Z5998,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3328,Z6946,Z3328,Z3328⟩⟩,⟨⟨(R Z692 u13 13),Z4778,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1644 96),Z5380,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),Z6198,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3614,Z7143,Z3614,Z3614⟩⟩,⟨⟨Z1016,Z4938,Z1016,Z1016⟩,⟨(R u98 Z1951 98),Z5582,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2795,Z6488,Z2795,Z2795⟩,⟨Z3861,Z7510,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3974,(R Z7556 u116 116),(R u1 Z37 1)⟩,⟨Z1083,Z4962,Z1083,Z1083⟩,⟨Z1996,Z5665,Z1996,Z1996⟩,⟨(R u118 Z2870 118),Z6574,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z302,Z4270,(R (R (R Z7721 u25 25) u89 89) u116 116),Z302⟩,⟨(R u96 Z1244 96),Z5058,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2158 u34 34),Z5830,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3115,Z6805,Z3115,Z3115⟩⟩,⟨⟨(R u11 Z513 11),(R Z4646 u127 127),(R u11 Z513 11),(R u11 Z513 11)⟩,⟨(R u32 Z1520 32),Z5293,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u77 Z2337 77),Z6056,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3394,(R (R Z6988 u25 25) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4860,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5422,Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z6366,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3665,(R (R Z7216 u25 25) u89 89),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z152,Z4042,(R Z7599 u116 116),Z152⟩,⟨(R u118 Z1139 118),Z4983,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2022,(R Z5704 u127 127),Z2022,Z2022⟩,⟨Z2973,Z6622,Z2973,Z2973⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4342,Z7801,(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1356 u89 89),Z5092,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2189,(R Z5862 u127 127),Z2189,Z2189⟩,⟨(R Z3184 u54 54),(R (R Z6838 u25 25) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u11 Z568 11),Z4734,(R u11 Z568 11),(R u11 Z568 11)⟩,⟨(R u96 Z1558 96),Z5340,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z6104,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,Z7049,Z3456,Z3456⟩⟩,⟨⟨Z920,Z4907,Z920,Z920⟩,⟨Z1827,Z5518,Z1827,Z1827⟩,⟨(R u50 Z2643 50),(R (R Z6408 u25 25) u89 89),(R u50 Z2643 50),(R u50 Z2643 50)⟩,⟨Z3708,(R (R Z7247 u25 25) u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4110,(R (R Z7640 u25 25) u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨Z1184,Z5004,Z1184,Z1184⟩,⟨(R u48 Z2048 48),Z5744,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3006,Z6694,Z3006,Z3006⟩⟩,⟨⟨Z401,Z4438,Z401,Z401⟩,⟨(R Z1411 u75 75),(R Z5182 u127 127),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2240 u75 75),Z5960,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6897,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u77 Z656 77),Z4759,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1600 96),Z5365,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),Z6162,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3524,Z7111,Z3524,Z3524⟩⟩,⟨⟨(R Z988 u67 67),Z4926,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5560,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u118 Z2762 118),(R (R Z6450 u25 25) u89 89),(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3827,Z7492,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z261,Z4202,(R (R Z7701 u25 25) u89 89),Z261⟩,⟨(R u32 Z1206 32),Z5030,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2105 u33 33),(R Z5782 u127 127),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3066,(R Z6742 u116 116),Z3066,Z3066⟩⟩,⟨⟨Z475,(R Z4510 u127 127),Z475,Z475⟩,⟨(R u96 Z1446 96),Z5214,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),(R Z6006 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3337,Z6957,Z3337,Z3337⟩⟩,⟨⟨Z697,Z4799,Z697,Z697⟩,⟨(R u96 Z1648 96),Z5391,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),Z6206,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3618,(R Z7152 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z1029,Z4942,Z1029,Z1029⟩,⟨(R u118 Z1958 118),(R Z5586 u127 127),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6502 u25 25) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3868,(R (R Z7515 u25 25) u89 89),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3990,(R (R Z7567 u25 25) u89 89),(R u1 Z43 1)⟩,⟨(R Z1094 u69 69),Z4968,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2007,(R Z5679 u127 127),Z2007,Z2007⟩,⟨(R u113 Z2927 113),Z6586,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z310,Z4286,(R (R Z7729 u25 25) u89 89),Z310⟩,⟨Z1307,Z5065,Z1307,Z1307⟩,⟨Z2166,(R Z5834 u127 127),Z2166,Z2166⟩,⟨Z3141,Z6814,Z3141,Z3141⟩⟩,⟨⟨(R u11 Z522 11),Z4674,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1530 32),(R Z5309 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u77 Z2341 77),Z6070,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3412,Z7007,Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4873,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5466,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z6378 u116 116),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3672,(R (R Z7227 u25 25) u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z158,Z4058,(R Z7612 u116 116),Z158⟩,⟨Z1151,(R Z4990 u127 127),Z1151,Z1151⟩,⟨Z2026,Z5711,Z2026,Z2026⟩,⟨Z2982,(R Z6630 u116 116),Z2982,Z2982⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4374,Z7830,(R (R Z352 u67 67) u69 69)⟩,⟨Z1360,Z5106,Z1360,Z1360⟩,⟨(R u11 Z2204 11),(R Z5867 u127 127),(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨(R u118 Z3193 118),(R Z6857 u116 116),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z611,Z4742,Z611,Z611⟩,⟨Z1572,Z5346,Z1572,Z1572⟩,⟨(R u112 Z2378 112),Z6122,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3464,(R Z7089 u116 116),Z3464,Z3464⟩⟩,⟨⟨Z936,Z4911,Z936,Z936⟩,⟨(R Z1844 u34 34),Z5525,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2647,Z6420,Z2647,Z2647⟩,⟨Z3756,Z7269,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4126,Z7657,(R Z193 u66 66)⟩,⟨Z1190,(R Z5011 u127 127),Z1190,Z1190⟩,⟨(R u112 Z2064 112),(R Z5760 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6708,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z406,Z4462,Z406,Z406⟩,⟨(R u32 Z1418 32),Z5193,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),Z5978,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3319,Z6905,Z3319,Z3319⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R Z4767 u127 127),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1606 96),Z5371,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),Z6178,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3531,(R (R Z7119 u25 25) u89 89),Z3531,Z3531⟩⟩,⟨⟨Z993,Z4930,Z993,Z993⟩,⟨(R Z1918 u97 97),Z5564,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 Z2776 118),Z6462,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3831,Z7498,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z267,Z4218,(R (R Z7705 u25 25) u89 89),Z267⟩,⟨(R u32 Z1215 32),(R Z5035 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R Z5787 u127 127),Z2110,Z2110⟩,⟨Z3078,Z6752,Z3078,Z3078⟩⟩,⟨⟨Z483,(R Z4550 u127 127),Z483,Z483⟩,⟨(R u96 Z1456 96),Z5235,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),Z6018,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,Z6963,Z3352,Z3352⟩⟩,⟨⟨(R u77 Z706 77),Z4807,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1652 96),Z5397,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2479 112),Z6218,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3644,(R Z7161 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R Z1039 u116 116),Z4946,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u118 Z1966 118),Z5611,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2832,(R (R (R Z6510 u25 25) u89 89) u116 116),Z2832,Z2832⟩,⟨Z3875,(R (R Z7520 u25 25) u89 89),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R Z7540 u116 116),(R u1 Z8 1)⟩,⟨(R Z1063 u17 17),(R Z4951 u127 127),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1978,(R Z5631 u127 127),Z1978,Z1978⟩,⟨(R Z2838 u127 127),(R (R Z6524 u25 25) u89 89),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z293,Z4242,(R (R Z7711 u25 25) u89 89),Z293⟩,⟨(R u96 Z1229 96),Z5047,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2121,(R Z5816 u127 127),Z2121,Z2121⟩,⟨(R Z3099 u116 116),(R (R Z6795 u25 25) u89 89),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z501,(R Z4586 u127 127),Z501,Z501⟩,⟨Z1481,Z5255,Z1481,Z1481⟩,⟨(R Z2319 u13 13),Z6034,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3375,Z6974,Z3375,Z3375⟩⟩,⟨⟨(R Z748 u13 13),Z4818,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1657 96),Z5408,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2484 112),Z6228,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3652,(R (R Z7204 u25 25) u89 89),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4010,(R (R Z7581 u25 25) u89 89),(R u11 (R u1 Z99 1) 11)⟩,⟨(R Z1121 u54 54),Z4973,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2015,Z5693,Z2015,Z2015⟩,⟨(R u50 Z2957 50),Z6602,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z322,Z4306,(R Z7783 u116 116),Z322⟩,⟨Z1347,Z5076,Z1347,Z1347⟩,⟨(R u98 Z2176 98),(R Z5851 u127 127),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3156,(R (R Z6830 u25 25) u89 89),Z3156,Z3156⟩⟩,⟨⟨(R u11 Z532 11),(R Z4706 u127 127),(R u11 Z532 11),(R u11 Z532 11)⟩,⟨(R u32 Z1535 32),Z5327,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),(R Z6080 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3434,(R Z7025 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4893 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1808,Z5484,Z1808,Z1808⟩,⟨(R u113 Z2615 113),Z6392,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3688,(R (R Z7239 u25 25) u89 89),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z163,Z4078,(R Z7622 u116 116),Z163⟩,⟨Z1162,Z4995,Z1162,Z1162⟩,⟨(R u48 Z2032 48),(R Z5724 u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2993 u114 114),Z6648,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z366,Z4398,Z366,Z366⟩,⟨(R u11 Z1380 11),Z5138,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z2227,Z5879,Z2227,Z2227⟩,⟨Z3235,(R Z6871 u116 116),Z3235,Z3235⟩⟩,⟨⟨Z617,(R Z4750 u127 127),Z617,Z617⟩,⟨(R u32 Z1577 32),Z5355,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2401,Z6140,Z2401,Z2401⟩,⟨Z3503,Z7099,Z3503,Z3503⟩⟩,⟨⟨Z967,Z4917,Z967,Z967⟩,⟨(R u98 Z1857 98),(R Z5541 u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6433,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z3762,(R Z7280 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4154,(R Z7674 u116 116),(R u1 Z207 1)⟩,⟨Z1196,Z5018,Z1196,Z1196⟩,⟨(R u112 Z2073 112),Z5774,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3046 u127 127),(R (R Z6720 u25 25) u89 89),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4482,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1426 32),Z5198,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2260 48),(R (R Z5988 u25 25) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3325,Z6913,Z3325,Z3325⟩⟩,⟨⟨Z671,Z4774,Z671,Z671⟩,⟨(R u32 Z1636 32),Z5376,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2461 48),Z6188,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3575,(R (R Z7125 u25 25) u89 89),Z3575,Z3575⟩⟩,⟨⟨Z1008,Z4935,Z1008,Z1008⟩,⟨Z1924,Z5578,Z1924,Z1924⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6478,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3856,(R Z7506 u116 116),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,Z7549,(R u65 Z31 65)⟩,⟨Z1070,Z4958,Z1070,Z1070⟩,⟨Z1990,(R Z5652 u127 127),Z1990,Z1990⟩,⟨Z2865,(R (R Z6532 u25 25) u89 89),Z2865,Z2865⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4258,(R (R Z7716 u25 25) u89 89),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1238 96),(R Z5055 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2135 u97 97),Z5826,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3105,Z6802,Z3105,Z3105⟩⟩,⟨⟨(R Z509 u66 66),Z4634,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u77 Z1512 77),Z5277,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u77 Z2334 77),Z6048,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3388,(R (R Z6984 u25 25) u89 89),Z3388,Z3388⟩⟩,⟨⟨(R Z775 u75 75),Z4843,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z5414 u127 127),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2512 113),(R (R Z6358 u25 25) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3658,Z7212,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4026,(R (R Z7586 u25 25) u89 89),(R u11 (R u1 Z103 1) 11)⟩,⟨(R u118 Z1128 118),(R Z4978 u127 127),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2019,Z5698,Z2019,Z2019⟩,⟨Z2962,Z6614,Z2962,Z2962⟩⟩,⟨⟨Z335,Z4322,Z7794,Z335⟩,⟨Z1353,Z5085,Z1353,Z1353⟩,⟨(R u98 Z2180 98),Z5857,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z3180 u54 54),(R (R Z6835 u25 25) u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u11 Z538 11),(R Z4726 u127 127),(R u11 Z538 11),(R u11 Z538 11)⟩,⟨(R u96 Z1549 96),Z5334,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),Z6098,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3452,(R (R Z7042 u25 25) u89 89),Z3452,Z3452⟩⟩,⟨⟨(R u50 Z898 50),Z4904,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z5505 u127 127),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u50 Z2640 50),Z6402,(R u50 Z2640 50),(R u50 Z2640 50)⟩,⟨Z3703,(R (R Z7244 u25 25) u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z185,Z4094,(R (R Z7636 u25 25) u89 89),Z185⟩,⟨Z1172,Z5000,Z1172,Z1172⟩,⟨(R u48 Z2041 48),Z5730,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2998 u114 114),(R Z6668 u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z380,Z4422,Z380,Z380⟩,⟨(R Z1408 u89 89),(R Z5164 u127 127),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2237 u75 75),Z5954,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6890 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u77 Z650 77),Z4754,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1581 32),Z5360,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),Z6154,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3515,Z7105,Z3515,Z3515⟩⟩,⟨⟨(R Z983 u67 67),Z4923,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5549,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2724 113),Z6444,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3823,Z7291,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z249,Z4190,(R (R Z7697 u25 25) u89 89),Z249⟩,⟨Z1200,Z5023,Z1200,Z1200⟩,⟨Z2083,Z5779,Z2083,Z2083⟩,⟨(R Z3050 u127 127),Z6734,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z471,Z4498,Z471,Z471⟩,⟨(R u96 Z1440 96),Z5203,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),Z6000,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3331,(R (R Z6948 u25 25) u89 89),Z3331,Z3331⟩⟩,⟨⟨(R Z693 u13 13),Z4779,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1645 96),(R Z5381 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),Z6200,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3615,Z7145,Z3615,Z3615⟩⟩,⟨⟨Z1017,Z4939,Z1017,Z1017⟩,⟨(R u98 Z1955 98),(R Z5583 u127 127),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2796,Z6492,Z2796,Z2796⟩,⟨Z3862,Z7511,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3978,Z7562,(R u1 Z38 1)⟩,⟨(R Z1089 u69 69),(R Z4965 u127 127),(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z2001,Z5666,Z2001,Z2001⟩,⟨(R Z2891 u116 116),Z6576,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z306,Z4274,(R (R (R Z7722 u25 25) u89 89) u116 116),Z306⟩,⟨(R u96 Z1245 96),Z5059,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2162 u34 34),(R Z5831 u127 127),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3121,(R (R Z6807 u25 25) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u11 Z518 11),Z4650,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1521 32),Z5298,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2338,(R (R Z6058 u25 25) u89 89),Z2338,Z2338⟩,⟨Z3395,(R (R Z6989 u25 25) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z4867 u127 127),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,(R Z5430 u127 127),Z1770,Z1770⟩,⟨(R u113 Z2519 113),Z6368,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3666,Z7219,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z153,(R Z4046 u127 127),Z7602,Z153⟩,⟨(R u118 Z1140 118),Z4985,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2023,(R Z5706 u127 127),Z2023,Z2023⟩,⟨Z2975,Z6624,Z2975,Z2975⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4346,Z7813,(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1357 u89 89),Z5094,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u11 Z2193 11),Z5864,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R u118 Z3189 118),(R Z6850 u116 116),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u11 Z569 11),Z4735,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨(R u96 Z1559 96),Z5342,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),Z6115,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3460,Z7082,Z3460,Z3460⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4908,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1828,Z5519,Z1828,Z1828⟩,⟨(R u50 Z2644 50),Z6414,(R u50 Z2644 50),(R u50 Z2644 50)⟩,⟨Z3710,Z7262,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4114,(R (R Z7641 u25 25) u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨Z1186,Z5006,Z1186,Z1186⟩,⟨(R u48 Z2050 48),Z5748,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,Z6696,Z3009,Z3009⟩⟩,⟨⟨Z403,Z4442,Z403,Z403⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z5189 u127 127),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2241 u75 75),Z5962,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6899,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u77 Z657 77),Z4760,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1601 96),Z5366,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),Z6164,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3525,Z7114,Z3525,Z3525⟩⟩,⟨⟨Z989,Z4927,Z989,Z989⟩,⟨Z1899,Z5561,Z1899,Z1899⟩,⟨(R u118 Z2770 118),(R (R Z6452 u25 25) u89 89),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3828,Z7493,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z262,Z4206,(R (R Z7702 u25 25) u89 89),Z262⟩,⟨(R u32 Z1209 32),Z5031,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5784,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3074,Z6744,Z3074,Z3074⟩⟩,⟨⟨Z478,Z4522,Z478,Z478⟩,⟨(R u96 Z1450 96),Z5225,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),(R Z6008 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3339,Z6958,Z3339,Z3339⟩⟩,⟨⟨(R u77 Z702 77),Z4801,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1649 96),Z5393,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),Z6208,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3619,Z7155,Z3619,Z3619⟩⟩,⟨⟨Z1036,Z4943,Z1036,Z1036⟩,⟨(R u118 Z1960 118),Z5592,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6504 u25 25) u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3869,(R (R (R Z7516 u25 25) u89 89) u116 116),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3994,Z7570,(R u1 Z89 1)⟩,⟨Z1095,Z4969,Z1095,Z1095⟩,⟨Z2009,Z5681,Z2009,Z2009⟩,⟨(R u113 Z2930 113),Z6588,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z315,Z4290,(R (R Z7730 u25 25) u89 89),Z315⟩,⟨Z1327,Z5067,Z1327,Z1327⟩,⟨(R u98 Z2167 98),(R Z5836 u127 127),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3150,Z6816,Z3150,Z3150⟩⟩,⟨⟨(R u11 Z524 11),Z4678,(R u11 Z524 11),(R u11 Z524 11)⟩,⟨(R u32 Z1531 32),(R Z5311 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2342,Z6072,Z2342,Z2342⟩,⟨Z3424,(R Z7010 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4875 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5467,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6379 u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3675,Z7230,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z159,Z4062,Z7616,Z159⟩,⟨Z1152,Z4991,Z1152,Z1152⟩,⟨Z2027,Z5712,Z2027,Z2027⟩,⟨Z2984,(R Z6632 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z353,Z4378,Z7832,Z353⟩,⟨(R u11 Z1368 11),Z5107,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u11 Z2205 11),(R Z5868 u127 127),(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3207,Z6860,Z3207,Z3207⟩⟩,⟨⟨(R Z612 u75 75),Z4743,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1573 32),Z5347,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),(R (R Z6126 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,Z7091,Z3465,Z3465⟩⟩,⟨⟨Z941,Z4912,Z941,Z941⟩,⟨(R u98 Z1845 98),Z5526,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2648,Z6422,Z2648,Z2648⟩,⟨Z3758,(R Z7272 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4130,(R Z7661 u116 116),(R u1 Z195 1)⟩,⟨Z1191,Z5013,Z1191,Z1191⟩,⟨(R u112 Z2065 112),Z5764,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6712,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),(R Z4466 u127 127),(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨(R u32 Z1419 32),Z5194,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z5980,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3320,(R (R Z6906 u25 25) u89 89),Z3320,Z3320⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4768,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u32 Z1627 32),(R Z5372 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2431 112),Z6180,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3533,(R (R Z7120 u25 25) u89 89),Z3533,Z3533⟩⟩,⟨⟨Z995,Z4931,Z995,Z995⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5565 u127 127),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u118 Z2780 118),Z6464,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3832,Z7499,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z270,Z4222,(R (R (R Z7706 u25 25) u89 89) u116 116),Z270⟩,⟨(R u32 Z1216 32),Z5036,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2112,(R Z5788 u127 127),Z2112,Z2112⟩,⟨Z3081,(R (R Z6753 u25 25) u89 89),Z3081,Z3081⟩⟩,⟨⟨Z489,Z4558,Z489,Z489⟩,⟨(R u96 Z1457 96),Z5239,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2292,Z6020,Z2292,Z2292⟩,⟨Z3353,(R Z6965 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z723,Z4810,Z723,Z723⟩,⟨(R u96 Z1653 96),Z5403,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2480 112),Z6220,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3645,(R Z7162 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z1040 u116 116),Z4947,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5612,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R Z2834 u127 127),(R (R (R Z6512 u25 25) u89 89) u116 116),(R Z2834 u127 127),(R Z2834 u127 127)⟩,⟨Z3876,(R (R Z7521 u25 25) u89 89),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34799 ok34799)
