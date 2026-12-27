import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s33638 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 3288702989) (lf 9371927861033094037534) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082885) (lf 7748434228663000907788) (lf 114912724082885) (lf 114912724082885)) (lf 909419)) (node (node (lf 113261375783055) (lf 3342709) (lf 113261375783055) (lf 113261375783055)) (node (lf 64325524299797) (lf 9372080996614564446262) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 9002920913168100835342) (lf 51132995510293) (lf 51132995510293)) (lf 68727329169461)) (node (node (lf 12416393365) (lf 1144027568137027662) (lf 12416393365) (lf 12416393365)) (node (lf 16711622825) (lf 1157559254048997388) (lf 16711622825) (lf 16711622825)) (node (lf 67626206978075) (lf 882803388063301654) (lf 67626206978075) (lf 67626206978075)) (lf 69827377979451)) (node (node (lf 1318945) (lf 7822230220953321111580) (lf 1318945) (lf 1318945)) (node (lf 466993) (lf 1157560355171254308) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 7453367402570055188518) (lf 14967070879) (lf 14967070879)) (lf 3514795))) (node (node (node (lf 319511) (lf 3457359) (lf 319511) (lf 319511)) (node (lf 11879702671) (lf 9372026947921477763116) (lf 11879702671) (lf 11879702671)) (node (lf 131405666967755) (lf 6567707501054132387854) (lf 131405666967755) (lf 131405666967755)) (lf 1639378441600843820)) (node (node (lf 12013707411) (lf 3309947) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 8855392028460266979400) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 6125057704176870785044) (lf 119311307415701) (lf 119311307415701)) (lf 9298276040563618513076)) (node (node (lf 120409073868947) (lf 9371765723749927010320) (lf 120409073868947) (lf 120409073868947)) (node (lf 138001528610995) (lf 1107974028549603342) (lf 138001528610995) (lf 138001528610995)) (node (lf 122610245066907) (lf 1108000964973576214) (lf 122610245066907) (lf 122610245066907)) (lf 1135045111048782010)) (node (node (lf 125905692598437) (lf 8855355975473992138780) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105505) (lf 1157552660737228868) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 8781596026274342125606) (lf 1827033) (lf 1827033)) (lf 3227925))) (node (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 9371864822732938641460) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 84671925010446) (lf 5436416017) (lf 5436416017)) (lf 140203773255855)) (node (node (lf 99516071190675) (lf 878300893584719896) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258023) (lf 9372062995410194464846) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 115458653700116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204444672183)) (node (node (lf 85837127663781805736230924) (lf 9150503878454858579992) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107381) (lf 141298250317846) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 97866870046746) (lf 6241869901) (lf 6241869901)) (lf 1153060609204125884)) (node (node (lf 1384489) (lf 6862972508620426952734) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 16778535034) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 9224443991430813040690) (lf 1876163) (lf 1876163)) (lf 3440925))) (node (node (node (lf 918828891648401540) (lf 3244397) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 100617462112403) (lf 7822257256844736544822) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410953392339) (lf 7453286324582622838798) (lf 120410953392339) (lf 120410953392339)) (lf 1153054011328954544)) (node (node (lf 7822230220957683957892) (lf 878304193998700596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161190) (lf 9372063014101892137072) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973385241) (lf 1044919782924828694) (lf 5973385241) (lf 5973385241)) (lf 113643749955258445145505848)) (node (node (lf 34636696870927) (lf 7895918118056491204636) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 141303753916438) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 97867541135396) (lf 16980353229) (lf 16980353229)) (lf 1056893)) (node (node (lf 15637749927) (lf 8043618172535514284062) (lf 15637749927) (lf 15637749927)) (node (lf 1486246156383649867) (lf 1126035157578367094) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1621361844068098088) (lf 130855977467986) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162419)))) (node (node (node (node (lf 1155205) (lf 3227973) (lf 1155205) (lf 1155205)) (node (lf 11879686309) (lf 9371765736944066543656) (lf 11879686309) (lf 11879686309)) (node (lf 121509793849485) (lf 115458116829196) (lf 121509793849485) (lf 121509793849485)) (lf 7449960523)) (node (node (lf 10035389081661512728588) (lf 3309943) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101716973740197) (lf 8043708259921224646714) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 9003083042754686468110) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1675407238955171892)) (node (node (lf 1269787) (lf 1135023667417153620) (lf 1269787) (lf 1269787)) (node (lf 67624193450011) (lf 1157509776159227918) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195803) (lf 909834881834975254) (lf 67626341195803) (lf 67626341195803)) (lf 13946306041455445885018)) (node (node (lf 270353) (lf 9371765730346996776988) (lf 270353) (lf 270353)) (node (lf 1564849) (lf 1157559255793827878) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 9076680881059448520742) (lf 17114587343) (lf 17114587343)) (lf 3178765))) (node (node (node (lf 11342651525) (lf 3227987) (lf 11342651525) (lf 11342651525)) (node (lf 16040452263) (lf 8043618181331607306286) (lf 16040452263) (lf 16040452263)) (node (lf 122609439694991) (lf 9002677718788222386190) (lf 122609439694991) (lf 122609439694991)) (lf 62129856929871)) (node (node (lf 14161436819) (lf 3416479) (lf 14161436819) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 9371900864724097204300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 91269397528596) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040562678857908)) (node (node (lf 981886983818403986) (lf 9372026932528314974224) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845856947) (lf 1157509776561881108) (lf 16845856947) (lf 16845856947)) (node (lf 138003407855819) (lf 1099009158747635734) (lf 138003407855819) (lf 138003407855819)) (lf 68727732084797)) (node (node (lf 1026919682631073957) (lf 8855392004271011168284) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1728707) (lf 13557309514) (lf 1728707) (lf 1728707)) (node (lf 1810649) (lf 9224443984833743274022) (lf 1810649) (lf 1810649)) (lf 3375385))) (node (node (node (lf 1206988891270283277) (lf 3490145) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11879702673) (lf 8043735278220454035508) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 6125057700878335901710) (lf 16174948559) (lf 16174948559)) (lf 1144046262788145326)) (node (node (lf 117110136283283) (lf 878288799225069596) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 9150548947436481200212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568621101266) (lf 135249863294996) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 140204310192311)) (node (node (lf 103914386186381) (lf 9372026936926361485336) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058221) (lf 141300398063638) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 111061009776666) (lf 8389369941) (lf 8389369941)) (lf 115457138711704186634747966)) (node (node (lf 57728185999397) (lf 7822230222052832739358) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 1157560357721391178) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 130855037943876) (lf 15638241477) (lf 15638241477)) (lf 3178789))) (node (node (node (lf 5301739535) (lf 3211631) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 9371864823832450269238) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056162730178) (lf 9002812826777043746830) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16443662515)) (node (node (lf 47830836387863) (lf 1116999922052169780) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639541) (lf 88520619204628) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 801730896981164054) (lf 14564384981) (lf 14564384981)) (lf 136905775554745)) (node (node (lf 52228882882575) (lf 9297870667660967264284) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 10805788698) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 127554355527716) (lf 6376087631) (lf 6376087631)) (lf 2105597)) (node (node (lf 128105521160357) (lf 9371783745845017919518) (lf 128105521160357) (lf 128105521160357)) (node (lf 981897982156300482) (lf 747674506507763724) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136904835899593) (lf 130857453863016) (lf 136904835899593) (lf 136904835899593)) (lf 3309875)))) (node (node (node (node (lf 10000375941) (lf 3424585) (lf 10000375941) (lf 10000375941)) (node (lf 12684992653) (lf 9298239969427482083368) (lf 12684992653) (lf 12684992653)) (node (lf 990906280989769868) (lf 135249326424076) (lf 990906280989769868) (lf 990906280989769868)) (lf 8389484621)) (node (node (lf 9731956877) (lf 3449251) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995733) (lf 8043744288718243676218) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307530389) (lf 882786895388655636) (lf 119311307530389) (lf 119311307530389)) (lf 139104933028053)) (node (node (lf 50031738740763) (lf 1144034165206794330) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104750433446281242) (lf 9529729038) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 67626072629275) (lf 15570108438) (lf 67626072629275) (lf 67626072629275)) (lf 140204713140411)) (node (node (lf 1319057) (lf 7896044218846057807900) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 1157536166854606898) (lf 1548465) (lf 1548465)) (node (lf 778321) (lf 127554489745446) (lf 778321) (lf 778321)) (lf 3326221))) (node (node (node (lf 13490135185) (lf 3391829) (lf 13490135185) (lf 13490135185)) (node (lf 105015105872015) (lf 9372026949020989390894) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416656526) (lf 9529638926) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 69826438094895)) (node (node (lf 46731190542357) (lf 3539325) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 9372062994310682837068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 9002758786880050085908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528440148023)) (node (node (lf 33537051025429) (lf 8043483061248158040088) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124085) (lf 1157532866306408468) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675210) (lf 6567788572444494970906) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8389566525)) (node (node (lf 1368103) (lf 9298140883638609985564) (lf 1368103) (lf 1368103)) (node (lf 178126521434181) (lf 15570575464) (lf 178126521434181) (lf 178126521434181)) (node (lf 1777873) (lf 111062620389426) (lf 1777873) (lf 1777873)) (lf 3490073))) (node (node (node (lf 95118293082253) (lf 3195235) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686381) (lf 9371900851529957670964) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 8781388847497343172622) (lf 14027432081) (lf 14027432081)) (lf 7584210993)) (node (node (lf 117110136316053) (lf 878304192522305566) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841255) (lf 9372026969911710318676) (lf 105015642841255) (lf 105015642841255)) (node (lf 135254830153943) (lf 8781596016378737475604) (lf 135254830153943) (lf 135254830153943)) (lf 1144050661371592886)) (node (node (lf 8117288054694580748428) (lf 6420178592157042720796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091053) (lf 2105366) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 134150754304026) (lf 8389369885) (lf 8389369885)) (lf 140204578889967)) (node (node (lf 97318121824421) (lf 7896026205547059920926) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 1157560358258262098) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 9224444001326417690692) (lf 15369543845) (lf 15369543845)) (lf 3326245))) (node (node (node (lf 5301854223) (lf 3457393) (lf 5301854223) (lf 5301854223)) (node (lf 1089971177462849682) (lf 9371900852629469298742) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8929206034056095482002) (lf 115458251046926) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846315731)) (node (node (lf 3691241495) (lf 963877534855512118) (lf 3691241495) (lf 3691241495)) (node (lf 12416639157) (lf 137449759055994) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 801731996492808214) (lf 14564368585) (lf 14564368585)) (lf 136905641107641)) (node (node (lf 86441664369572614550765582) (lf 7527046286976412385308) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292319) (lf 1157552657918656538) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 137449960325156) (lf 8523604055) (lf 8523604055)) (lf 3219847)) (node (node (lf 12550791341) (lf 8043708244528061857822) (lf 12550791341) (lf 12550791341)) (node (lf 1679437) (lf 1125976880844029964) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 134156391448686) (lf 136905372803241) (lf 136905372803241)) (lf 3359031)))) (node (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 8043618180232095678508) (lf 1433647) (lf 1433647)) (node (lf 61028331806795) (lf 666610811652964366) (lf 61028331806795) (lf 61028331806795)) (lf 8389533741)) (node (node (lf 11879456909) (lf 3187075) (lf 11879456909) (lf 11879456909)) (node (lf 134702322573461) (lf 9371927876426256826426) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 1071938082556788756) (lf 134704470319301) (lf 134704470319301)) (lf 139104664461525)) (node (node (lf 102814874558611) (lf 6862891436130552741904) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107355) (lf 1157552657113350158) (lf 12685107355) (lf 12685107355)) (node (lf 138003542139083) (lf 16778215446) (lf 138003542139083) (lf 138003542139083)) (lf 138005018534075)) (node (node (lf 160531650773029) (lf 9297996768450533867548) (lf 160531650773029) (lf 160531650773029)) (node (lf 1515681) (lf 1157559256599134258) (lf 1515681) (lf 1515681)) (node (lf 1056857) (lf 137450094542886) (lf 1056857) (lf 1056857)) (lf 3457297))) (node (node (node (lf 109961364504708) (lf 3539287) (lf 109961364504708) (lf 109961364504708)) (node (lf 7583703087) (lf 7822257255745224917044) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 1107963581577740302) (lf 5436465169) (lf 5436465169)) (lf 13503584176538449985582)) (node (node (lf 1243039678521868309) (lf 3441023) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 65424767508519) (lf 9150566958536455831630) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587159) (lf 9002812830075578630164) (lf 48934106587159) (lf 48934106587159)) (lf 1684415537855774774)) (node (node (lf 51131384569877) (lf 9297969744653746339864) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094074909) (lf 1157552657516003348) (lf 4094074909) (lf 4094074909)) (node (lf 9224362949183415074970) (lf 7748380193164053757978) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1153060609606975708)) (node (node (lf 100067236446375) (lf 6862945487022662680606) (lf 100067236446375) (lf 100067236446375)) (node (lf 117111478853765) (lf 17248977012) (lf 117111478853765) (lf 117111478853765)) (node (lf 1712289) (lf 134152364916786) (lf 1712289) (lf 1712289)) (lf 3277083))) (node (node (node (lf 112711552835717) (lf 3342691) (lf 112711552835717) (lf 112711552835717)) (node (lf 168228903354419) (lf 9372026952319524274228) (lf 168228903354419) (lf 168228903354419)) (node (lf 50033618231379) (lf 7453232281387094294542) (lf 50033618231379) (lf 50033618231379)) (lf 1153054011731804368)) (node (node (lf 6641530511650192507012) (lf 981891932425502760) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 9372026971011221946454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 747682203089190934) (lf 5973401673) (lf 5973401673)) (lf 66528440393817)) (node (node (lf 1302559) (lf 7379409283991684235292) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 130852689133590) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 9224443978236673507354) (lf 14832853149) (lf 14832853149)) (lf 9445881521099197104318)) (node (node (lf 11879653543) (lf 7527109338470707314718) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 1157562558757945448) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642281) (lf 134153975529546) (lf 66528037642281) (lf 66528037642281)) (lf 3506473))) (node (node (node (lf 113811198713999) (lf 3178869) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339638579237) (lf 9150666024534118629430) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 135249460641806) (lf 64327135158341) (lf 64327135158341)) (lf 2007157)) (node (node (lf 1253401) (lf 954875284275494988) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 1157522970164740108) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 945847186716147734) (lf 14564270233) (lf 14564270233)) (lf 9445854497302006923448)) (node (node (lf 999887088878043278) (lf 8043564128240474112028) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 17114325151) (lf 11007172644) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 7748434242956652068902) (lf 8523603999) (lf 8523603999)) (lf 3350935)) (node (node (lf 1523884) (lf 9371909846634584522782) (lf 1523884) (lf 1523884)) (node (lf 5436448837) (lf 7453232280287582666764) (lf 5436448837) (lf 5436448837)) (node (lf 1117024664621449384) (lf 137455329034356) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3408193))))) (node (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 4094009381) (lf 9372026940224896368670) (lf 4094009381) (lf 4094009381)) (node (lf 114912724082829) (lf 107761535320076) (lf 114912724082829) (lf 114912724082829)) (lf 1007723)) (node (node (lf 927837191354318991) (lf 3211639) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64324987297813) (lf 8043681238323460374586) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045589) (lf 9076707889463073259534) (lf 64327672045589) (lf 64327672045589)) (lf 1675407239156768852)) (node (node (lf 14563877013) (lf 963886881576763476) (lf 14563877013) (lf 14563877013)) (node (lf 16711622809) (lf 725160913396727822) (lf 16711622809) (lf 16711622809)) (node (lf 52232909905995) (lf 11945787414) (lf 52232909905995) (lf 52232909905995)) (lf 68727731871803)) (node (node (lf 270367) (lf 8043591149838238384156) (lf 270367) (lf 270367)) (node (lf 96718788214909369626001440) (lf 11141390374) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 7748515307749944885286) (lf 14967038159) (lf 14967038159)) (lf 3547567))) (node (node (node (lf 144038573555726) (lf 3539279) (lf 144038573555726) (lf 144038573555726)) (node (lf 16040468655) (lf 9372062976718496792620) (lf 16040468655) (lf 16040468655)) (node (lf 114912858300559) (lf 81373390077966) (lf 114912858300559) (lf 114912858300559)) (lf 1639371844128178220)) (node (node (lf 14161191059) (lf 3342715) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 9372026963314640552008) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771093) (lf 90169885884436) (lf 134704738771093) (lf 134704738771093)) (lf 9298276040563618382004)) (node (node (lf 837756402579759250) (lf 8043618164838932889616) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325083) (lf 1157560353694859278) (lf 12819325083) (lf 12819325083)) (node (lf 138003676356811) (lf 1071984262045827094) (lf 138003676356811) (lf 138003676356811)) (lf 1144052310303523002)) (node (node (lf 99517413499013) (lf 9371864809538799108124) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445588753034933305504) (lf 1157559257807093828) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 9002956955159259398182) (lf 1827025) (lf 1827025)) (lf 3277077))) (node (node (node (lf 24740957921293) (lf 3408225) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703057) (lf 7822347327737772490804) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 7453178238191565750286) (lf 7583965201) (lf 7583965201)) (lf 139654084813006)) (node (node (lf 117108257235091) (lf 954870333587488792) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258007) (lf 9372081009808703979598) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104422856315822102) (lf 127553281785876) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 136905775308983)) (node (node (lf 86322065875085) (lf 9371864807339775852568) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 141298384551958) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 8560090975604278968346) (lf 8389369947) (lf 8389369947)) (lf 2089087)) (node (node (lf 26940786663461) (lf 8043564129339985739806) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 16778272890) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 111063828348996) (lf 1990851) (lf 1990851)) (lf 3490077))) (node (node (node (lf 918828892453707908) (lf 3260781) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 133602945179827) (lf 8043618185729653817398) (lf 133602945179827) (lf 133602945179827)) (node (lf 118211795902611) (lf 7748434229762512535566) (lf 118211795902611) (lf 118211795902611)) (lf 16577896691)) (node (node (lf 7822230220957885309060) (lf 927848737702264884) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825655833) (lf 9372081028500401651824) (lf 3825655833) (lf 3825655833)) (node (lf 8120901705) (lf 1098962979258581014) (lf 8120901705) (lf 8120901705)) (lf 113643749955257345633878072)) (node (node (lf 52228882915343) (lf 8043492070646436053020) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 137449758998550) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 107763145932836) (lf 14832738461) (lf 14832738461)) (lf 1056889)) (node (node (lf 11879653541) (lf 8855274911780210950174) (lf 11879653541) (lf 11879653541)) (node (lf 1486246157188956235) (lf 78074720927756) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1621357445551554600) (lf 134154512400466) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195187)))) (node (node (node (node (lf 1220741) (lf 3260741) (lf 1220741) (lf 1220741)) (node (lf 11879686285) (lf 8043618178033072422952) (lf 11879686285) (lf 11879686285)) (node (lf 990906280989769924) (lf 127552744914956) (lf 990906280989769924) (lf 990906280989769924)) (lf 8255266891)) (node (node (lf 82209907429036952849072140) (lf 3375481) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101716973740181) (lf 9298086856935755857978) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400518164) (lf 9224443971639603740686) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139104664576213)) (node (node (lf 32437673631771) (lf 981902379597906006) (lf 32437673631771) (lf 32437673631771)) (node (lf 67623924949019) (lf 738678859104550926) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694859) (lf 945863679390810134) (lf 67626072694859) (lf 67626072694859)) (lf 13946306041455445753914)) (node (node (lf 1319071) (lf 7527109337371195686940) (lf 1319071) (lf 1319071)) (node (lf 1564833) (lf 1157532868319674418) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 9224254833649393369126) (lf 14966972575) (lf 14966972575)) (lf 3244301))) (node (node (node (lf 13490135173) (lf 3277139) (lf 13490135173) (lf 13490135173)) (node (lf 12819226767) (lf 9297996778346138517550) (lf 12819226767) (lf 12819226767)) (node (lf 131405532717199) (lf 9224038647673139658766) (lf 131405532717199) (lf 131405532717199)) (lf 69826572574799)) (node (node (lf 945853788618653843) (lf 3441021) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9002857885867424759972) (lf 9371909871923351961676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 7453232284685629177876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023543)) (node (node (lf 981886983952621714) (lf 9372080975723843518480) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 138001260109979) (lf 1157515274120101908) (lf 138001260109979) (lf 138001260109979)) (node (lf 120410684874907) (lf 1108016358136594454) (lf 120410684874907) (lf 120410684874907)) (lf 8389615709)) (node (node (lf 1026915284316102788) (lf 8043744272225569259548) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1613893) (lf 13557047370) (lf 1613893) (lf 1613893)) (node (lf 1810641) (lf 9224480013630762303526) (lf 1810641) (lf 1810641)) (lf 3408153))) (node (node (node (lf 1207006483456327693) (lf 3514795) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16174686383) (lf 8855392017465150701620) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 6567779558648170446862) (lf 14027448465) (lf 14027448465)) (lf 139654017433774)) (node (node (lf 99516339658901) (lf 878304192388087836) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957927) (lf 9298122900026426048596) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060287959250) (lf 137448886583316) (lf 122060287959250) (lf 122060287959250)) (lf 1144050661371822294)) (node (node (lf 121506572230797) (lf 9372080980121890029592) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058205) (lf 270358) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 115459056353306) (lf 6241820701) (lf 6241820701)) (lf 115457138711704186634616894)) (node (node (lf 10920724719606218145828) (lf 8043591150937750011934) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 57730333745221) (lf 1126010968322555978) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 134153572876356) (lf 15638241445) (lf 15638241445)) (lf 3227941))) (node (node (node (lf 25840603766799) (lf 3244399) (lf 25840603766799) (lf 25840603766799)) (node (lf 133603213598867) (lf 7896134305132256542774) (lf 133603213598867) (lf 133603213598867)) (node (lf 8043744303020015894674) (lf 9224173755661961019406) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846348531)) (node (node (lf 3691192343) (lf 1135014320561684532) (lf 3691192343) (lf 3691192343)) (node (lf 3825541145) (lf 141301337702433) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 882795691481792534) (lf 14564384969) (lf 14564384969)) (lf 136905775456441)) (node (node (lf 52231030431767) (lf 9371657643955939688476) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325087) (lf 10335821850) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 130852890460196) (lf 8523604059) (lf 8523604059)) (lf 2105593)) (node (node (lf 15637749925) (lf 8043681222930297585694) (lf 15637749925) (lf 15637749925)) (node (lf 113263389532354) (lf 9395421196) (lf 113263389532354) (lf 113263389532354)) (node (lf 136904835899561) (lf 134155988795496) (lf 136904835899561) (lf 136904835899561)) (lf 3326259)))) (node (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 9372026945722454507560) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 137448349712396) (lf 990904631520952460) (lf 990904631520952460)) (lf 8389484589)) (node (node (lf 11879456911) (lf 3473785) (lf 11879456911) (lf 11879456911)) (node (lf 134702859460787) (lf 8855419042361449857082) (lf 134702859460787) (lf 134702859460787)) (node (lf 121510330785989) (lf 9932292116) (lf 121510330785989) (lf 121510330785989)) (lf 139104933028021)) (node (node (lf 1270064576834273307) (lf 1144046259834699888) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107379) (lf 10805690382) (lf 12685107379) (lf 12685107379)) (node (lf 104576584825608357357895706) (lf 15972810774) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105067032763)) (node (node (lf 1351717) (lf 8043618171436002656284) (lf 1351717) (lf 1351717)) (node (lf 1548449) (lf 1157540564901183538) (lf 1548449) (lf 1548449)) (node (lf 761945) (lf 130853024677926) (lf 761945) (lf 761945)) (lf 3375377))) (node (node (node (lf 13490266257) (lf 3424597) (lf 13490266257) (lf 13490266257)) (node (lf 131403384938639) (lf 9372080992216517935150) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065200782) (lf 909805195020648462) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 13503584177088541573198)) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 9372081008709192351820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 7231925398996240449556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69826975031351)) (node (node (lf 51129237069845) (lf 6862900447727854010392) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124077) (lf 10805739540) (lf 4094124077) (lf 4094124077)) (node (lf 8191345281055680184474) (lf 7231871359099246788634) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 114852675792889672658288700)) (node (node (lf 3691323431) (lf 9371927859933582409756) (lf 3691323431) (lf 3691323431)) (node (lf 178126521466949) (lf 17248878696) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105561) (lf 115460666966066) (lf 2105561) (lf 2105561)) (lf 3522841))) (node (node (node (lf 112710479126669) (lf 3228003) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686377) (lf 9150548929844295155764) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 9002749776382260445198) (lf 16174948553) (lf 16174948553)) (lf 7584161873)) (node (node (lf 117108525670533) (lf 954870333990141982) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418983) (lf 9372081013107238862932) (lf 135801968418983) (lf 135801968418983)) (node (lf 135254830145746) (lf 9002956945263654748180) (lf 135254830145746) (lf 135254830145746)) (lf 1144050111280234678)) (node (node (lf 8117414157133615939732) (lf 6641539521041959993372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 141300800765974) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 135250265948186) (lf 14832853205) (lf 14832853205)) (lf 140204310388927)) (node (node (lf 101716168335525) (lf 8043600158137004769310) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270277) (lf 1157559260223012968) (lf 14564270277) (lf 14564270277)) (node (lf 1099005867796758692) (lf 115462277578826) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3326247))) (node (node (node (lf 5301985295) (lf 3482023) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376486105234) (lf 8855401025763917086774) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1744981) (lf 127552879132686) (lf 1744981) (lf 1744981)) (lf 16846315699)) (node (node (lf 5838725143) (lf 1144021519950659638) (lf 5838725143) (lf 5838725143)) (node (lf 12416639145) (lf 1157503178955145228) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 882796790993436694) (lf 16711885013) (lf 16711885013)) (lf 136904835801273)) (node (node (lf 105014032031887) (lf 8043555121041219354652) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325175) (lf 1157559254988521498) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 7231925408891845099558) (lf 6376054815) (lf 6376054815)) (lf 3252619)) (node (node (lf 12483674284) (lf 7896161313535881281566) (lf 12483674284) (lf 12483674284)) (node (lf 5167996997) (lf 84671790792716) (lf 5167996997) (lf 5167996997)) (node (lf 132506789159081) (lf 135255903092846) (lf 132506789159081) (lf 132506789159081)) (lf 3359035)))) (node (node (node (node (lf 13221798021) (lf 3260747) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567662002214) (lf 9371864818334892130348) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 61029271330891) (lf 5682263785514463297550) (lf 61029271330891) (lf 61029271330891)) (lf 7583932461)) (node (node (lf 14026940557) (lf 3219847) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 9372026955618059157562) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 1107966880112623636) (lf 117112149942421) (lf 117112149942421)) (lf 139104664461493)) (node (node (lf 120407060603027) (lf 8043483056850111528976) (lf 120407060603027) (lf 120407060603027)) (node (lf 16845873339) (lf 1157555955648282638) (lf 16845873339) (lf 16845873339)) (node (lf 138003542139035) (lf 1071967769371164694) (lf 138003542139035) (lf 138003542139035)) (lf 1144052860663513306)) (node (node (lf 160532187643941) (lf 9371783744745506291740) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105529) (lf 13153894433) (lf 2105529) (lf 2105529)) (node (lf 729121) (lf 7748542329347709157414) (lf 729121) (lf 729121)) (lf 3490065))) (node (node (node (lf 109962438246532) (lf 3359067) (lf 109962438246532) (lf 109962438246532)) (node (lf 3288703017) (lf 8043618184630142189620) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 1125977980355657742) (lf 5436448841) (lf 5436448841)) (lf 140203907735759)) (node (node (lf 1243039680132481045) (lf 3473791) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 34638307680295) (lf 9298140911126400680014) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470487) (lf 9224173758960495902740) (lf 52232641470487) (lf 52232641470487)) (lf 140204444672243)) (node (node (lf 85837127537679366701088780) (lf 7896026202248525037592) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107765) (lf 1071945231933227028) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956382669815962) (lf 8781397861293667696666) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153060609606975676)) (node (node (lf 11678318759) (lf 8043537107742221467678) (lf 11678318759) (lf 11678318759)) (node (lf 125908377247941) (lf 16510099574) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445732885817342951584) (lf 135251876560946) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293467))) (node (node (node (lf 112711552966797) (lf 3178857) (lf 112711552966797) (lf 112711552966797)) (node (lf 168229171789875) (lf 9372080995515052818484) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823237144659) (lf 7748380186566983991310) (lf 185823237144659) (lf 185823237144659)) (lf 1153054011731804336)) (node (node (lf 7822122132367603810436) (lf 981891932693938220) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107989974287311026) (lf 9372081014206750490710) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8120901719) (lf 882790193923571734) (lf 8120901719) (lf 8120901719)) (lf 66528440393785)) (node (node (lf 17044242358287) (lf 7526983236581629083676) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341883) (lf 141303216979990) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 91270471270436) (lf 14832804045) (lf 14832804045)) (lf 9445881518900173848766)) (node (node (lf 128104984289447) (lf 7600896314765679738910) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044953874766045380) (lf 1157560360137310318) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 62129453998121) (lf 135253487173706) (lf 62129453998121) (lf 62129453998121)) (lf 3522857))) (node (node (node (lf 113811198828687) (lf 3228021) (lf 113811198828687) (lf 113811198828687)) (node (lf 29140480991253) (lf 9372026953419035902006) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 137448483930126) (lf 46734814781461) (lf 46734814781461)) (lf 68727597867093)) (node (node (lf 84628054252200188107210772) (lf 1144026468625399884) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 882794047046451212) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 1044926379994693654) (lf 16711884953) (lf 16711884953)) (lf 9445854496202495295672)) (node (node (lf 999903581619609754) (lf 6862999529118679597084) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 516153) (lf 17248321572) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 8560090982201348735014) (lf 14967070935) (lf 14967070935)) (lf 3416479)) (node (node (lf 1523886) (lf 8855419026968287068190) (lf 1523886) (lf 1523886)) (node (lf 44535388872717) (lf 8781397853597086302220) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992018976014504) (lf 137455463252086) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3440961))))) (node (node (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 3020201997) (lf 9372080983420424912926) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849541) (lf 7748515293456293724172) (lf 121509793849541) (lf 121509793849541)) (lf 876619)) (node (node (lf 113261375897743) (lf 3252619) (lf 113261375897743) (lf 113261375897743)) (node (lf 93091568025198314593337364) (lf 8043699252721969889338) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 9224281842053018107918) (lf 64327135043605) (lf 64327135043605)) (lf 1675407239156768820)) (node (node (lf 14564139161) (lf 1080980471888609364) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 1157506477624295438) (lf 1531963) (lf 1531963)) (node (lf 67626341195859) (lf 909824986230177814) (lf 67626341195859) (lf 67626341195859)) (lf 69827243630651)) (node (node (lf 270365) (lf 6863008536317934354460) (lf 270365) (lf 270365)) (node (lf 1564861) (lf 17248337958) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 8781532975879558823974) (lf 17114587351) (lf 17114587351)) (lf 3358983))) (node (node (node (lf 11342585989) (lf 3162451) (lf 11342585989) (lf 11342585989)) (node (lf 12819226791) (lf 9372080991117006307372) (lf 12819226791) (lf 12819226791)) (node (lf 131405666967695) (lf 7453151216593801478158) (lf 131405666967695) (lf 131405666967695)) (lf 1639378441197944876)) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460757) (lf 9372081006510169096264) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206597) (lf 7748371182666264117268) (lf 134705007206597) (lf 134705007206597)) (lf 9150688575524852891828)) (node (node (lf 981871590655615122) (lf 9371864802941729341456) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845889723) (lf 1125988427059118094) (lf 16845889723) (lf 16845889723)) (node (lf 122610245001371) (lf 1099005860212703254) (lf 122610245001371) (lf 122610245001371)) (lf 2072701)) (node (node (lf 125906229502117) (lf 8043708243428550230044) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 1157560357318737988) (lf 1614019) (lf 1614019)) (node (lf 2105567) (lf 9224317884044176670758) (lf 2105567) (lf 2105567)) (lf 3293461))) (node (node (node (lf 42333143965709) (lf 3440993) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 9298086853637220974644) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 7748326143371455447054) (lf 14027448525) (lf 14027448525)) (lf 139654084812974)) (node (node (lf 99516339626131) (lf 963877532842246168) (lf 99516339626131) (lf 99516339626131)) (node (lf 65425170161703) (lf 8043744303011894837332) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415315) (lf 130851816718356) (lf 135804250415315) (lf 135804250415315)) (lf 140204310421719)) (node (node (lf 103914386186389) (lf 7896161310237346398232) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 97867339808790) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 9002812833374113513498) (lf 6241869853) (lf 6241869853)) (lf 69827243729007)) (node (node (lf 31338833174565) (lf 6862999530218191224862) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 17249026170) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16242213058) (lf 115461874925636) (lf 16242213058) (lf 16242213058)) (lf 3359007))) (node (node (node (lf 7527046286980976582788) (lf 3309933) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 102816485367955) (lf 9371783759039157452854) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410819158163) (lf 8560090969007209201678) (lf 120410819158163) (lf 120410819158163)) (lf 16846332147)) (node (node (lf 2080579607) (lf 954870335466537012) (lf 2080579607) (lf 2080579607)) (node (lf 8120639543) (lf 9372081032898448162936) (lf 8120639543) (lf 8120639543)) (node (lf 5973286937) (lf 1107970178647539734) (lf 5973286937) (lf 5973286937)) (lf 136905775554793)) (node (node (lf 52231030431771) (lf 8855148809891132719132) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 1157522971104264218) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 111061680865316) (lf 16980353181) (lf 16980353181)) (lf 1056881)) (node (node (lf 128104984289445) (lf 9150422816960100646942) (lf 128104984289445) (lf 128104984289445)) (node (lf 1486246157188972619) (lf 6567707499954620760076) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1621361843598065704) (lf 135254024044626) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3227955)))) (node (node (node (node (lf 1351813) (lf 3293509) (lf 1351813) (lf 1351813)) (node (lf 12684992677) (lf 9371846801737359360040) (lf 12684992677) (lf 12684992677)) (node (lf 8117504253868195217548) (lf 130851279847436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8389533803)) (node (node (lf 10035389090458612408334) (lf 3408249) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 134702591025331) (lf 9371873833230728282170) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307530437) (lf 9224470993237368012814) (lf 119311307530437) (lf 119311307530437)) (lf 134706483601589)) (node (node (lf 50029859676187) (lf 1080983770423492698) (lf 50029859676187) (lf 50029859676187)) (node (lf 11585104751533025091634) (lf 1157515273717448718) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 50033349713947) (lf 13556596758) (lf 50033349713947) (lf 50033349713947)) (lf 13946297033705294348346)) (node (node (lf 1319069) (lf 7600896313666168111132) (lf 1319069) (lf 1319069)) (node (lf 2105535) (lf 11946696754) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 111061815083046) (lf 17114587295) (lf 17114587295)) (lf 3260685))) (node (node (node (lf 13490266245) (lf 3293523) (lf 13490266245) (lf 13490266245)) (node (lf 16040583343) (lf 9371783754641110941742) (lf 16040583343) (lf 16040583343)) (node (lf 1071978771065200842) (lf 738668406630432782) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 62129856700463)) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 9371927886321861476428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 7748380189865518874644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 69827109511255)) (node (node (lf 1286173) (lf 5829873772398985314328) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 801729254290505748) (lf 16845856923) (lf 16845856923)) (node (lf 138003407855771) (lf 1126030756914511894) (lf 138003407855771) (lf 138003407855771)) (lf 8389615677)) (node (node (lf 1026919682362613892) (lf 8855419025868775440412) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 46734412161093) (lf 17248632906) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105565) (lf 107764085456946) (lf 2105565) (lf 2105565)) (lf 3424537))) (node (node (node (lf 1207006484530069517) (lf 3539297) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879686313) (lf 9150539922645040398388) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 90169483231246) (lf 14027432137) (lf 14027432137)) (lf 1974385)) (node (node (lf 117108525703317) (lf 981891931620196380) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669491) (lf 9371909876321398472788) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568621101266) (lf 8781559987581718446100) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1144050661371822262)) (node (node (lf 121506572181645) (lf 6198817663272125448220) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091061) (lf 1318934) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 127553684439066) (lf 8389369933) (lf 8389369933)) (lf 115457138711704186097745982)) (node (node (lf 10920940896786848227366) (lf 9297969747952281223198) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12101532535098593321028) (lf 1157552661676752978) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16443547845) (lf 135253084520516) (lf 16443547845) (lf 16443547845)) (lf 3260709))) (node (node (node (lf 43432789811215) (lf 3285391) (lf 43432789811215) (lf 43432789811215)) (node (lf 837769598330101906) (lf 9150512902146787754038) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 8929188018558074372242) (lf 107761669537806) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577880275)) (node (node (lf 5838675991) (lf 1144021519816441908) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 141302814277665) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 11006148630) (lf 16711885015) (lf 16711885015)) (lf 136905775325369)) (node (node (lf 86441664369572614550798358) (lf 8043537106642709839900) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 17248239642) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 134151425392676) (lf 6376087583) (lf 6376087583)) (lf 2105585)) (node (node (lf 15637881001) (lf 8043699237328807100446) (lf 15637881001) (lf 15637881001)) (node (lf 119860459299010) (lf 909804095509020684) (lf 119860459299010) (lf 119860459299010)) (node (lf 128108474212521) (lf 135255500439656) (lf 128108474212521) (lf 128108474212521)) (lf 3391797)))) (node (node (node (node (lf 13221601413) (lf 3539273) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 9372080988917983051816) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989720716) (lf 9224443970540092112908) (lf 990906280989720716) (lf 990906280989720716)) (lf 7181279277)) (node (node (lf 14026940559) (lf 3506553) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 9150566947541339553850) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206611) (lf 909808493555531796) (lf 134705007206611) (lf 134705007206611)) (lf 136905641205941)) (node (node (lf 1270064576834289691) (lf 1144052856904466556) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 103916399648923) (lf 9530515470) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 16375513110) (lf 121510733439179) (lf 121510733439179)) (lf 140204578857147)) (node (node (lf 29140078370853) (lf 8855274910680699322396) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105533) (lf 1157552659529269298) (lf 2105533) (lf 2105533)) (node (lf 761937) (lf 134151559610406) (lf 761937) (lf 761937)) (lf 3408145))) (node (node (node (lf 13490266265) (lf 3359063) (lf 13490266265) (lf 13490266265)) (node (lf 8781505959783715618958) (lf 7822239241346715402292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978770998050958) (lf 945833992576483342) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 13503584177088541573166)) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 9150548944137946316878) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 97866467393556) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1684415537923154006)) (node (node (lf 33537051025421) (lf 8043492068447412797464) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124061) (lf 17248190484) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 91269800181786) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067245789)) (node (node (lf 1324087980348211239) (lf 9372026939125384740892) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747322053) (lf 17248927854) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 127555295051826) (lf 1777825) (lf 1777825)) (lf 3162395))) (node (node (node (lf 112711552868493) (lf 3260771) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 9298122882434240004148) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 9224110705267177717774) (lf 14027399313) (lf 14027399313)) (lf 111225898279995991730552880)) (node (node (lf 117110136348821) (lf 963877533244899358) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322663) (lf 9371927891819419615318) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 9224443974938138624020) (lf 1777753) (lf 1777753)) (lf 2039929)) (node (node (lf 8117414157133615939724) (lf 6715326497336932417564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 127554154201110) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 137449289236506) (lf 14832853197) (lf 14832853197)) (lf 9445881521099734106302)) (node (node (lf 11342766245) (lf 9371765731446508404766) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 1157560359734657128) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 127556905664586) (lf 1908841) (lf 1908841)) (lf 3424553))) (node (node (node (lf 96217938927759) (lf 3506545) (lf 96217938927759) (lf 96217938927759)) (node (lf 1089973376620322962) (lf 9371909859828724056118) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48933972369477) (lf 130851414065166) (lf 48933972369477) (lf 48933972369477)) (lf 16309182643)) (node (node (lf 47832447049751) (lf 981891933633462330) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 141296639590412) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 11140382742) (lf 14564368537) (lf 14564368537)) (lf 9445854497302812360888)) (node (node (lf 122608365592719) (lf 6715398554930970476572) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 1157562553523453978) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 97867675353126) (lf 8523604047) (lf 8523604047)) (lf 3285391)) (node (node (lf 12483674284) (lf 8043735266125826129950) (lf 12483674284) (lf 12483674284)) (node (lf 42336231399437) (lf 7231871351402665394188) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835670185) (lf 137454926381166) (lf 136904835670185) (lf 136904835670185)) (lf 3350935)))) (node (node (node (node (lf 188431) (lf 3293515) (lf 188431) (lf 188431)) (node (lf 11142328850567662002190) (lf 9371909854331165917228) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 61028197556239) (lf 6051198666989325418510) (lf 61028197556239) (lf 61028197556239)) (lf 8389238829)) (node (node (lf 7674638256168252850316) (lf 3244411) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 9372080998813587701818) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 6125012668180596998164) (lf 134704470319253) (lf 134704470319253)) (lf 139104664330421)) (node (node (lf 120407194820755) (lf 6862900443329807499280) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325107) (lf 1098966829294845966) (lf 12819325107) (lf 12819325107)) (node (lf 122610245066955) (lf 1107996566926999574) (lf 122610245066955) (lf 122610245066955)) (lf 1144052860663513274)) (node (node (lf 160532187676709) (lf 8043681221830785957916) (lf 160532187676709) (lf 160532187676709)) (node (lf 1450145) (lf 13154394180) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 8781559997477323096102) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522833))) (node (node (node (lf 109962438312068) (lf 3391835) (lf 109962438312068) (lf 109962438312068)) (node (lf 3288702993) (lf 7600977391653600460852) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 6051225688587089690638) (lf 7583965261) (lf 7583965261)) (lf 140203907735727)) (node (node (lf 1243039680132513813) (lf 3506559) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 34638307680279) (lf 9371927887421373104206) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426781003799) (lf 107762072190996) (lf 65426781003799) (lf 65426781003799)) (lf 136905775538391)) (node (node (lf 85837127663781805736280084) (lf 9371765728147973521432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 1157559254585868308) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 9076545766473557393434) (lf 1810525) (lf 1810525)) (lf 9445872513900345000124)) (node (node (lf 12215189671) (lf 6862963501421172195358) (lf 12215189671) (lf 12215189671)) (node (lf 125908377182341) (lf 17248993398) (lf 125908377182341) (lf 125908377182341)) (node (lf 2900074) (lf 137450899849266) (lf 2900074) (lf 2900074)) (lf 3375389))) (node (node (node (lf 774704907479523460) (lf 3211625) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 168229171806259) (lf 7379535399074901999670) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823505580115) (lf 9002758783581515202574) (lf 185823505580115) (lf 185823505580115)) (lf 1153054011731607728)) (node (node (lf 7822230220957885309074) (lf 878300895061114926) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107986675685277862) (lf 9372026973210245202010) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 5973401625) (lf 10334978070) (lf 5973401625) (lf 5973401625)) (lf 113643749955258445950943288)) (node (node (lf 34636696870935) (lf 7600770212876601507868) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 134151224066070) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 8781397866791225835556) (lf 16980353237) (lf 16980353237)) (lf 2105473)) (node (node (lf 12416524455) (lf 7822257243650597011486) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1126030759531855982) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 137452510462026) (lf 66527500509225) (lf 66527500509225)) (lf 3391789))) (node (node (node (lf 95668115996815) (lf 3277173) (lf 95668115996815) (lf 95668115996815)) (node (lf 64324987412517) (lf 9298276005921082507318) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 7748542316153569624078) (lf 64327135158293) (lf 64327135158293)) (lf 68727597867061)) (node (node (lf 10330573028833030774806) (lf 981897981551394894) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622837) (lf 1157532865769537548) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 1071947978161569814) (lf 1794139) (lf 1794139)) (lf 2056315)) (node (node (lf 8191210140627843104910) (lf 7527082315773431414812) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516145) (lf 1157552658589745188) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 9002812839971183280166) (lf 14967070927) (lf 14967070927)) (lf 3449251)) (node (node (lf 1417261) (lf 9150566932148176764958) (lf 1417261) (lf 1417261)) (node (lf 5436448781) (lf 7231925394598193938444) (lf 5436448781) (lf 5436448781)) (node (lf 1117020815994978472) (lf 9224444004624952574026) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3473729))))) (node (node (node (node (node (lf 13020315780) (lf 3195205) (lf 13020315780) (lf 13020315780)) (node (lf 11068316686594672459788) (lf 8855247895680004816936) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 112713566560397) (lf 111060070252556) (lf 112713566560397) (lf 112713566560397)) (lf 8255299691)) (node (node (lf 1187857) (lf 3277175) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 9371864826031473524794) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 9002956941965119864846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1675405039931916340)) (node (node (lf 972878685320454292) (lf 1117009268907638868) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 67624059232283) (lf 141296773808142) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232909905947) (lf 13153894422) (lf 52232909905947) (lf 52232909905947)) (lf 69827243499579)) (node (node (lf 270361) (lf 8043600157037493141532) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 909818394999078950) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 9002893904764476096550) (lf 14967038111) (lf 14967038111)) (lf 3383707))) (node (node (node (lf 13490069637) (lf 3195219) (lf 13490069637) (lf 13490069637)) (node (lf 11745419407) (lf 7822230230848925761582) (lf 11745419407) (lf 11745419407)) (node (lf 131406606491851) (lf 7748299121773691174926) (lf 131406606491851) (lf 131406606491851)) (lf 1957999)) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (node (lf 134702322458773) (lf 8855392030659290234956) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 7231871355800711905300) (lf 121510330671253) (lf 121510330671253)) (lf 9298262528114529304756)) (node (node (lf 981886983952629915) (lf 9371909838938003128336) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12550824091) (lf 141297176461332) (lf 12550824091) (lf 12550824091)) (node (lf 138003676356763) (lf 1126027458379579414) (lf 138003676356763) (lf 138003676356763)) (lf 8389615733)) (node (node (lf 810742502202318980) (lf 8043735265026314502172) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663171) (lf 13556596769) (lf 1663171) (lf 1663171)) (node (lf 1826977) (lf 9003083055948826001446) (lf 1826977) (lf 1826977)) (lf 3326229))) (node (node (node (lf 42334217805837) (lf 3473761) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702697) (lf 7896161325630509187124) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 9224065669270903930894) (lf 14027448521) (lf 14027448521)) (lf 131957436039342)) (node (node (lf 117108525670547) (lf 981891931351760920) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 8855401042256591503444) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068499) (lf 134150351650836) (lf 135804653068499) (lf 135804653068499)) (lf 135805995245751)) (node (node (lf 121506572230805) (lf 9150539907251877609496) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091067) (lf 141299189956630) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 107762474844186) (lf 6241820749) (lf 6241820749)) (lf 69826975227999)) (node (node (lf 57727112241189) (lf 7600869293167915466782) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 1157559258209747018) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 127556503011396) (lf 16443580645) (lf 16443580645)) (lf 3490079))) (node (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 9371846809433940754486) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953375891) (lf 8781451897892126474254) (lf 120410953375891) (lf 120410953375891)) (lf 16443662547)) (node (node (lf 30238650343447) (lf 981891933230809140) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 88520216551438) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 1125984577425457174) (lf 8120901657) (lf 8120901657)) (lf 136905775554777)) (node (node (lf 34636696838159) (lf 9150296715071022415900) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325111) (lf 10335035418) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 115459727441956) (lf 6376087639) (lf 6376087639)) (lf 2105599)) (node (node (lf 12416524453) (lf 9297996769550045495326) (lf 12416524453) (lf 12416524453)) (node (lf 120410416455883) (lf 81373255860236) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789388457) (lf 137453047332946) (lf 132506789388457) (lf 132506789388457)) (lf 3277107)))) (node (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 11611185293) (lf 9371864816135868874792) (lf 11611185293) (lf 11611185293)) (node (lf 936861435992506508) (lf 134149814779916) (lf 936861435992506508) (lf 936861435992506508)) (lf 7584178253)) (node (node (lf 10035389090458612408332) (lf 3424633) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 103915996995749) (lf 8043735281518988918842) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771155) (lf 747678904554274836) (lf 134704738771155) (lf 134704738771155)) (lf 139104933028069)) (node (node (lf 50031738724379) (lf 1135026965952036954) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751533025091610) (lf 1157516373229092878) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072694811) (lf 14093533206) (lf 67626072694811) (lf 67626072694811)) (lf 13946306040904549089338)) (node (node (lf 1319065) (lf 7822257242551085383708) (lf 1319065) (lf 1319065)) (node (lf 1548473) (lf 17248436274) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 115459861659686) (lf 778329) (lf 778329)) (lf 3293453))) (node (node (node (lf 11342651537) (lf 3342675) (lf 11342651537) (lf 11342651537)) (node (lf 16040452239) (lf 9371864819434403758126) (lf 16040452239) (lf 16040452239)) (node (lf 999913480378728590) (lf 747675606019391502) (lf 999913480378728590) (lf 999913480378728590)) (lf 69826438324303)) (node (node (lf 29139004497941) (lf 3506557) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 9372026965513663807564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 8781397857995132813332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69827109511223)) (node (node (lf 15944730714125) (lf 6862891440528599253016) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 1157522970701611028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407790235) (lf 90170288537626) (lf 138003407790235) (lf 138003407790235)) (lf 8389566557)) (node (node (lf 1026919682631049348) (lf 9150566931048665137180) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 178125984563269) (lf 17248698450) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810593) (lf 7748515314347014651954) (lf 1810593) (lf 1810593)) (lf 3473689))) (node (node (node (lf 1207006484530167821) (lf 3162467) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879686289) (lf 9298113875234985246772) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 7453223274187839537166) (lf 16174948557) (lf 16174948557)) (lf 7584211049)) (node (node (lf 117108257235077) (lf 878300893987373086) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 9298239993616737894484) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254427492562) (lf 9224281845351552991252) (lf 135254427492562) (lf 135254427492562)) (lf 1117028513516011702)) (node (node (lf 6936696433977169445004) (lf 6346391615862070296604) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12684992669) (lf 1056790) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 130852219371546) (lf 6241755165) (lf 6241755165)) (lf 115457138711701987074490430)) (node (node (lf 10920940896786848227364) (lf 6863008537417445982238) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14027399365) (lf 1157555960211685458) (lf 14027399365) (lf 14027399365)) (node (lf 16443547813) (lf 137452107808836) (lf 16443547813) (lf 16443547813)) (lf 3309861))) (node (node (node (lf 43433863553039) (lf 3309935) (lf 43433863553039) (lf 43433863553039)) (node (lf 1089973376620331187) (lf 7896161326730020814902) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 8929206032956583854226) (lf 111060204470286) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577880243)) (node (node (lf 47832447000599) (lf 954870335600754742) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639513) (lf 141303619682337) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 945846087204503574) (lf 14564384921) (lf 14564384921)) (lf 136905641238713)) (node (node (lf 86441664369572614550798350) (lf 6862963500321660567580) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 1157536165243994138) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 135250937036836) (lf 6376054863) (lf 6376054863)) (lf 3187075)) (node (node (lf 8560118009301034123428) (lf 9371864810638310735902) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119860593516738) (lf 1071933684510277644) (lf 119860593516738) (lf 119860593516738)) (node (lf 136905372803273) (lf 137454523727976) (lf 136905372803273) (lf 136905372803273)) (lf 3424565)))) (node (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580074636) (lf 9371765739143089799212) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 9224479999337111142412) (lf 1695823) (lf 1695823)) (lf 8389533773)) (node (node (lf 114910844559503) (lf 3539321) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322573477) (lf 9298140900131284402234) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330785941) (lf 1044916484389912596) (lf 121510330785941) (lf 121510330785941)) (lf 136905641074869)) (node (node (lf 87421711769747) (lf 5829873768000938803216) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001394393267) (lf 17248141326) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 16509747222) (lf 138003542139091) (lf 138003542139091)) (lf 140204578660539)) (node (node (lf 1315079681447624741) (lf 9150422815860589019164) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515697) (lf 1157555958064201778) (lf 1515697) (lf 1515697)) (node (lf 729169) (lf 135251071254566) (lf 729169) (lf 729169)) (lf 3440913))) (node (node (node (lf 92369178460292) (lf 3424599) (lf 92369178460292) (lf 92369178460292)) (node (lf 3288719377) (lf 9371765743541136310324) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 1098956382188781582) (lf 5436465225) (lf 5436465225)) (lf 13503521126143666798638)) (node (node (lf 1243022086335823893) (lf 3408255) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 31339772796967) (lf 9371909873022863589454) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 7748434233061047418900) (lf 1761367) (lf 1761367)) (lf 1684412239320891446)) (node (node (lf 51129237069837) (lf 7822230218754297856024) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107771) (lf 1157540562887917588) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 7453232287984164061210) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105067245757)) (node (node (lf 100617059377319) (lf 9372080982320913285148) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 16375881844) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105553) (lf 130853829984306) (lf 2105553) (lf 2105553)) (lf 3244315))) (node (node (node (lf 95118293049477) (lf 3309923) (lf 95118293049477) (lf 95118293049477)) (node (lf 32439284441139) (lf 9298239976024551850036) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 91268994875406) (lf 1728595) (lf 1728595)) (lf 132507191877809)) (node (node (lf 117110136283269) (lf 981891931754414110) (lf 117110136283269) (lf 117110136283269)) (node (lf 855785096552530086) (lf 9150666042126304673878) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 5973401685) (lf 9224470996535902896148) (lf 5973401685) (lf 5973401685)) (lf 66528440393833)) (node (node (lf 8117414157133615890572) (lf 6862900449926877265948) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341807) (lf 141302814277654) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 9224281848650087874586) (lf 16980353243) (lf 16980353243)) (lf 9445881521099733975230)) (node (node (lf 128104447402149) (lf 7379535385880762466334) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638077641) (lf 1126027460996972648) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 130855440597066) (lf 66528037642313) (lf 66528037642313)) (lf 3457321))) (node (node (node (lf 113810124972175) (lf 3539313) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 9371927874227233570870) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 134149948997646) (lf 51132995625029) (lf 51132995625029)) (lf 9224480056519836713138)) (node (node (lf 5838921751) (lf 981894683016511560) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 1157509776025010188) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 909818389160312854) (lf 16711885001) (lf 16711885001)) (lf 9445854497302812229816)) (node (node (lf 855771900802187406) (lf 6862972507520915324956) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 17114325167) (lf 1157522971775352868) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 7453286337776762372134) (lf 6375989279) (lf 6375989279)) (lf 3318163)) (node (node (lf 1425580) (lf 8043744273325080887326) (lf 1425580) (lf 1425580)) (node (lf 5167996941) (lf 91268860657676) (lf 5167996941) (lf 5167996941)) (node (lf 1117024664621449416) (lf 135256305746036) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3375425)))) (node (node (node (node (lf 319503) (lf 3342667) (lf 319503) (lf 319503)) (node (lf 11879702695) (lf 9298140892434703007788) (lf 11879702695) (lf 11879702695)) (node (lf 12322920488879407095822) (lf 6124985643284297842702) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 1639378441600843852)) (node (node (lf 10403094675) (lf 3277179) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 9371864833728054919240) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 84672327663636) (lf 134704738771141) (lf 134704738771141)) (lf 9298276040563618513108)) (node (node (lf 120409073901723) (lf 8043492064049366286352) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 1157559254183215118) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003676356819) (lf 1126010965704917014) (lf 138003676356819) (lf 138003676356819)) (lf 1144052860663316666)) (node (node (lf 99517413531813) (lf 8043699236229295472668) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105521) (lf 17248583748) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 9224281855247157641254) (lf 1827037) (lf 1827037)) (lf 3178773))) (node (node (node (lf 109962438312080) (lf 3318163) (lf 109962438312080) (lf 109962438312080)) (node (lf 3288670225) (lf 9298077846437966217268) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 6567734522651896659982) (lf 7583965257) (lf 7583965257)) (lf 132507191861423)) (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (node (lf 30239992635415) (lf 9372026966613175435342) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907479) (lf 111060607123476) (lf 65427317907479) (lf 65427317907479)) (lf 140204444672215)) (node (node (lf 85837127663781805736280076) (lf 8043618169236979400728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 1157560354097512468) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 9224119719063502241818) (lf 6241869909) (lf 6241869909)) (lf 1153060609606779068)) (node (node (lf 12215238823) (lf 8043555122140730982430) (lf 12215238823) (lf 12215238823)) (node (lf 7822338331541218279556) (lf 16778215457) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 8781560004074392862770) (lf 1990885) (lf 1990885)) (lf 3391773))) (node (node (node (lf 918820095555379332) (lf 3178861) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816619602099) (lf 7527109351664846848054) (lf 102816619602099) (lf 102816619602099)) (node (lf 185823505596499) (lf 97866064740366) (lf 185823505596499) (lf 185823505596499)) (lf 9445818464106941382832)) (node (node (lf 7822230218758660702340) (lf 878301994975412276) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974287311014) (lf 9372081016405773746266) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901717) (lf 909811792090447894) (lf 8120901717) (lf 8120901717)) (lf 113643749955258445950812216)) (node (node (lf 52228882915351) (lf 7822131141761518780444) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341879) (lf 141303619682326) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 9002758795676143108132) (lf 14832803997) (lf 14832803997)) (lf 1056895)) (node (node (lf 128105521160359) (lf 7896044219945569435678) (lf 128105521160359) (lf 128105521160359)) (node (lf 58829979623499) (lf 1157560360539963508) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361844068098120) (lf 127557442535506) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3359023))) (node (node (node (lf 113260302041231) (lf 3309941) (lf 113260302041231) (lf 113260302041231)) (node (lf 64324987412501) (lf 9372062982216054931510) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 8781559984283183562766) (lf 48933972254741) (lf 48933972254741)) (lf 66528305913909)) (node (node (lf 10330573028833030774804) (lf 1135020368882270286) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12416524441) (lf 1157540562351046668) (lf 12416524441) (lf 12416524441)) (node (lf 51133398278219) (lf 1125991174495322134) (lf 51133398278219) (lf 51133398278219)) (lf 69827377979483)) (node (node (lf 999903581619609742) (lf 7600869292068403839004) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1056831) (lf 1157559255659610148) (lf 1056831) (lf 1056831)) (node (lf 17114587355) (lf 107763280150566) (lf 17114587355) (lf 17114587355)) (lf 3482023)) (node (node (lf 3288703013) (lf 9298140884738121613342) (lf 3288703013) (lf 3288703013)) (node (lf 5167947789) (lf 97865930522636) (lf 5167947789) (lf 5167947789)) (lf 1117024664621220008) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p33638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15440a04f23814a001a790ceaf11193c762de88051132213a78cc00b000d2c7e2d683a1072a2c7a532cb010ece16b41d083951e3a29944c48b1f82ae027c0aa4a658ece16941d0838d163e299478c8b7302162dda78cc7670b660e841cd8395014a027c1568107167a28dc057893c963f1d9c2d283a1071a3c645b9812f167a028478b8b5f02f62e244ea815b037e089c58f4f1d8ece23cc0038f1d16e62c043b385ad072a0e840aa8989025e002c59e4f1d8ece23cc1cd83951e3a2cf4003800d16fe0acc51b827b17323c7e193826c9e3b1d9c3b68a7b0ed22a04479839f072a186450b8f1b9d0a085a78cc7670b6616b41d0839b0232029c04f8989020e12bc59e893d016229c278bc395071a281c1974f158ce60cac05282749c53173c3348e289e27029c0034f1185060672787c7670b1216ea786c76309b6159c2ce4f0b9dca050253bc6b10d5a2624532810f14ed3c261c685a502f93c1e08c80069dc31674770848a9e0b16743a588b310813bbe0c68eee9e070ea42654eef8ab23bba780c7ed050d3bfe0c6834506ce0e8a77ec5cb03593bee33285c49ddf15f42dd4afd874a111c2be8ef71dde16ec1f384f107892bee57d8afd07453be633582da8cc31db43304ef78aa615541e24ef587ce10ba779c09f01b11fe63fc83829de3193c31b4eef888e10ba776c3a507853b7676e83829dd719bc1394ee98f062132773c77d111d3b962ce87bf1152210a243c53f0ace121a771c18d0ac6016c0aa448789ae11642ce84871dc3210c76fc8a9106121263c088490b393b763fb88b3916a22ca76dc8a90fd93b6608a8ed790521ede44287b69dab17241e14ed389520aaa768c32105a219cc13a4ecf8bea1bea766c66b0b893b2e0cf834905553b261a4824d074505de0c581769d8f15843a04ec58536074c0d64eab874a3aaa761c6730b893b060c5836b02ed3afe40c88289d7b0cfc7584ebb874e0fba75cc4bb0972167275bc7510da53ad645a87f29d670ca40fd474f8ebe1d3a758c7610aa20e0c0a087f91d5f22a43df4ead8eca19541c1887110e61ff2755c49b08dd3aa64148ea7910a2272752c20f00b93a8e2e785c49d4319bc2e24e9f8142001a41ac8b510691dde41686890eee21fa42fc89910bd3a763b7885f0c3d3a6e15381ae9d3321442de4e978b4a0e841c6811d02f528be3b687690ece28cc5188617145d3a562d685a50152029429a4e938b6e16b4003800f1d23002420a4e8f873e0e5400d8015042d3a362db83a1073e015404e4e8b8cda39920acc15902291de63bc880e9d071da43b38e828fa71de43e94a07940e1db43b38645045e2c1a744c6051c5d3a1e00780069d0b005c0034e698ce2171240cc8851031281e3b48767140e1c7c38d866b0ce62ed45c783050c0239a2710c80511321f82707c6011c5d2dde0bd89d494fb186450b4a078ed21d9c27e8e0f14fa281c74285bf0e3a0ca45bb4b9788f22f425c9c7790fa12dde2df8b93172e38842e385cf172a2ddc30081c70ed61da42de884f10aa1dbc3ba87c91056066c22e827708e61a8a710ce2117253a165038a7d0b5a16947078533074e13f42e286650ce62e4c5cb8e2197322e2c23c845d17b738844154a1187e20eca503c5ad0b4a383c2998a07074e29f42e28673171d281e7078a7d1d0a13f40d8876d0ed21d9c1cf839b072a16fc2e885cd0b921c740f78329172e2ddc1558b99172a180432781c7140e2f6c5084e858ed21d9c5c98e838ce60ca438e4e81874e005420383c49cff1dbc3e4819c9cfb11e473dc45d1cf30ecc70988249cef006400340d781ae39d606480068f3f22643cf4e73825e044a738c67d0cf639ae12d8e6d08b9396e41f882c97032e042de4bdb8d022f462de845d170321545adc86d105529f67078b810cca19ac53e8bae94f31db43b5876714fe29e43158a6c94fb2ee472d81b104aa0e341cd82d916b613f4710876b0ed21f9c415825914fa11725c0ce0f0b5a169429983a709fa1dac3b487670e3a0c142e28e6b056a0b043668bdb17a22e04710c77517bf21547104b818ed61da43f3882b04b6117413b84730d462f7c7208479170217445d24e6b9cd638ba737c45f04ba39b6416883f0fd139ae3008bb49c1f06c43b487670ce214a438e8305065239945c78e0f1cd300847338b609cb70b0472d4e0f9c1e18245adc02116b5399e1608e2f8b7a38bc12e4e658ed61d9c1cd838d05ae1b3253ec67f0d0229f2731c0b31679398600b80e09cbf0fdc71d4e5d825e02f2583c01f00422c1a72dc2bf16c1396605180069caf0b0412e4e558eea394e42a85bc9c7b028c71e4e5184fa393e7208e4d833a392e3f08e4991321f22723ce411c8b38bc2de4e438ed61da41cd83950d4238dc1544e4184fa096a71fc7b50f1322643c44e3d8032126c0704e3b8c0a387a71cce03103138de3b58769093a1a7a71ac27f1c6716f4718c25b1c5f2154716c86d0fcd38ae1f88e1e95831ac45604e298ed61da414b86a09c4f386c1f24e1587c638541d74e25907e2072711c3f307c5388630085bc9c3f386c1f14e1d802a001a70dc773103138661f98e1787c60ecc70ac8171c2722644024e1181220202707c02116a5383610283f71c1704bc0274e098012001a3b9c7731c0f214c2de4e0589961b2a701c88510a538060108b509bff1db43b382290c89) (ReplayFast.packedGroup 6 0x1dac3b485b30b5a1a843548667095929fe054800694d322443e041a583261dac3b38ab10ed22acc3b68aaf0b5a0e841ca81a50bae176454f8a0f00662494534818914fa067c520833b14fe055c4d182e9006a250c27380af01fe0a1c76d87aa94ff1dac3b38ab105d21da4559833b0eda2abc2ec8a0f0bae2a7c05682870fda1dec3d580351286139c07f4a7d8ece1db4557876914362aca534c7670ed62ac43b68aaf034a17645078769156619f4520819f1437186450d472d8b961db43b581d70bf106963b581a50b961db40f585f8834b1dac3b38ab10ed22acc3b68aaf0c32286c39685cf034a2f4c33e8a408e5b1d9c3b68aaf0ed22acc306876b15621cb45e9867d0e4e19ec5ec8a690ce219cc3358bcd172a2f5472a8a7b8fce20ac12c86b108b529a63b487670e3a0c1419485bd1c622e52396c7670eda2abc3b48ab30c1a1dac7148b950e5a1a8434f827708e629a45e68499174229d678e83b294e3213c2de4a698ed21d9c2de88550eea1f9c415825b08ba0c14381871d17b11cb633c87670eda2abc3b48ab30c32286c0c988fb0ed62ac42d683a1072a19943338bd914d21cb452086a914e212a47478157167206b41e089a3015e00d44a14a7188e60ba45e6875d0b6616b42568ba1015a0ecc14388050fda1dbc3bd8825111a116c26d86e294d3199c5e6876711f60a9c59c868d1e122aa423d8ba094cf16f471c83e094cb0ebc4068198946f1dac3b38ab10ed22acc1cd83950cf219f433d8a4115520acc05680d501a2268c4a181850aa20cfc0a084e705de288e07f8a098f7e22a43d548718efe21c20d1c39f072a001c0d189d58012085a4c4c76d0ed617e401a85f6927b1db43b58bd316fe07ac2ff49218eda1dac3b4876715ca2b84511861700aa2ac2479c76b0ece1b3240ac6e3079a224c43988128d531aa42df86a28fb70e7c1cd81ef0f2b003400340cd8eda1da43b38a8114f629f43b3876d14f61da454080cd1e7105ae05684b4819b1d9c3b58a7f019a24f4177818714ca299c271876d14f610fc3ed804100b601544c4892104863ccc3ca87970f321dec3be877f0f7e1eb43fe884702d603f23edc7670ed629fc3b48a8111e619f451b80cd127a0bbc3b68a7b14ca299c2eb84e3087e16dc2d6839f072a105410b83ab0326067c1e68a09102a09040e787830fb523ce3b3876b14fe033449e82ef0eda29ec5328a670bae138c21f876915021d742db85ad0dc6185c4498a690efe204c1e68a7107561052066c8f30ece1db453d876b14fe299453385d709c61da4540875d073e0e5453a8f3b142e02b406880cd146e262419d82e90dc6275444682170ef6064c7804f3b91e61d9c3b58a7f0ed22a0433e8a3701a2285a53ac7670eda29ec3b48a7d150129c602087670eda29ec3b58a7f14ca299c2eb84e3087e1d7417786e3111e1df44ea81870f2e262402889210486023a4eac0410ece1db453d876b14fe299453385d709c61da454089d50c2e248402a8a68942f16cc1d0839b020d23ce3b3876d14f61dac53f8a6514ce175c3b48a8111e629c433d8a1714ea3a3c53e4a7587863b542e68bd2942f1d9c53885ad0b6e1d9c3b48a810eda29ec5328a670c2e29a420a80410ed629fc2eb88f30b660e841cd8619142e015402c805b1242262453a82ef05d224f451b80070182041a784c76b0ed20e6c1ca85cd0d521a7c1e286690032006c1544e9381462dde008800693ab1da43b38a81067e15443b68a7b0886090c0c4876b14fe1d741d089d494eb1da43b38a81067e15443b68a7b0886090c0c4876b14fe1d741d0867b09be2756371888d111e1dec3be87bf0f2e211409f808b0b3a04240b180671e122752532c7670eda29ec3b48a811e721d9c3b68a7b0ed629fc53a85d9141200cc4908035127a00b479f8f3d11e616dc2d68b77082a0ed41db8e9314ca285c02189891e6f2c7c0034a658ece1db453d876b14fe17645048769073e0e5410b8a65033e1aa2749c7690ece2a043b58a7f14e219ec3b68a7b073e0e5458086190d52285c0cf821696ef1d9c3b68a7b08861dac53f84e7030e1da45408041011e1e543cb87990ef61df43bf87bf0f5a1ff442380fd02d6262402d8a7c82d71da43b38a810eba16941d0838d0aa20cfc2ce813f070605ac0848b7694eb1d9c3b58a7f0eda29ec3b48a8111e616dc2d985ad0c32185c50b8a691e863d0479d84150082015402d8921131206241218551067e3ccc3ca877b0f7e04fc0a080ad1e6e12b426d8a7508c63a4a7a1c7670ed63cfc53f4f418ece1dac53f8a7109be1da4540867b0eba1b8c449877f0fae223c3be87970eda29ec30b8a690c32285c2db85ad073e0e5479e8f33082a085c1db83d503262f4c0e786a9033e2822799c04100aa24840c48f329e7f0bb41778a09006a24f279ec2410486282401989209e771d9c3b68a7b0ed22a041da8f398c2e29a279bc1090ece1dac53f876d14f61da4540875d0b6e16cc2d683a1072a02b425a81530cf22624371812f111e186430b877d142e29a43cb841500aa248479ac2431e67110c0474f31911a3cbe45488a69dbf122476f888c9e573cac1d94f2d8b7a39fc4274f2b901e3ca65c9819c901b1f3c3e8c83f10191de63e8877907653c9e33385c494cb1da43b38a810ed629fc538867b14c91ece3c187b2967f2cfc36b8b389e4b)) (q (ReplayFast.packedGroup 6 0x280c731c0e7019939561cd8395055602841594e39896a0acc576cad115da296271bcb430ece1db45778949122616941d0839b071a019c0bf8a0301ce056c06682d71c121db43b385ad07420e5413080a1014a29640a98b29015e26d2718c0a905592d0e7008b4297b3061c07f808f17ab1eb444887969793061c44788950efa1e043cb87fb0f62022c1c1816701f52e9656c80ef01992e662db85ad027638dc2e6840a972b1da43b3876d15c61dac570867b0cfa2b440688a588fe322d43f84aef801201043b687671226001c1d0839b0b66041c05687690ece1db4571876b15c21d742d685a5071a027c05180c3018202fc0bd8ad114b21aa44da8a030a9219ec19d8aef02822dcc3e1810d0f022b744578b918a6a1bf43994b8b9dca04fa5c4c2ef0dbe03fc5bec895155f212c3d84a69813e001a0a0c33f028128de051846c941b2e645c4839b071a2d7c16b8a3693471db43b389a30bae28324d1c76d0ece268c5514a2f8fe62102490c77f0f311fce45a87c48a9b16cc2d280a30995086e00c83c482771fcc55787690ed61aa414c82a7001619e405681a50ece16941d0839f072a0e3436e81fd000e085c04f80c50182010402f817b12422df40c1854d0c2e086c4a589b715a6138417780ff0a9e1eb4534813a8a9b1db43b4876715c62b444da89490a9a137c19f82ef047303fc50481408437060c0d286dd0ed21d9c3ae8617129626dc56984e105de03fc08587a90f622a743c387811e2e07c43ef8895145e1b8c11c83610c9e086a5bec76d0ed21d9c502861714052ac63f188839136220a557c76b0ed217042e1869e8fe706943b687690ece1fcc489861712292ab61858e2e955707544f74a4188b639b412c494380163a7a3f9c49d14821dac3b385b70b6616943f983db1286198c70249438b8e2aa453e849d034a16cc2d2839b071a250a3f9c49d001606943b587690b6616941cd838d155a1fcc2e78e2913de1a840ea866312870b6426480cd177a1db43b5876712851fce0d286dd093a29040d28aad1556171c2df800b0ed61da43b385b30b4a0e7c1cd838d000e028406184cb007a1b2c0f782db019a06fc0f8871d0fe52aae52081a50ed61da41cd838d15521a84331866505b603343f9caab07e62e2c3f98ba4955716b42d2800b000e027c29a83ed15562e42556c0c903461b72520c3a514811fce1618b488dbb1db43b487670dba1fcc5714aab8b5a16941cd838d000e027c29a82db07da03345e482c316a52aa63b587690cd20a643504a0d8bba284a4f7c5cf0359268e2ec8a0c928723ec30b8ae1124b1ac456c48fb8ed61da43b38ae50d622b6a3f9c61b14491b763b687670c2e187451041a58ece23ec4928007034a02b44a18aa90cf2283c02087f30baa1dac3b38ab10ed22acc3ae85b30b4a0e841c6809f014605ec4f78183018a268c2a8833f02821efc3bd888d0dc61b7426d86ab099a2aaa062c76b0ed2031c06286a8948312a478441a5924a1d9c3b488fb000e1fcc55485c70ed616cc2d681a50cd202a434f8a87095906963f98aa90b8e06943b38395124a23ec1cd82a9150e2dfa4a1c1a50ece249447d876b15620e6c1ca82ef05d20b944a18a41019a001c060826105512aa63b3892511f62ab474f8aaf034a1d9c3b48ab30ed62ac42d985ad07360e541598a17095e29044a18aa915db19f47314aaf955a1d9c49288fb14fd2ab63b5876715621da455981a507360e541558a410cfa2ee254fc39b072a3b4c1544a8787aa0f02406c3b3101a066a53ec76d0ed607842fc4a37857e033250dc227037524960d287670ed22acc3b68aaf073e0e5400489248f071e0c3ce4a0f873e06943b3876915661db45578395124b085c50d47f3834a0e7c1ca8a7d042e00243b387f311f6001a3f9c76b0ece2ac43b68aaf0fe6283c2ec8aed04820bb41ca839f034a29f410b80410ed22acc2d283a1071a000451b8925015a027c5b88b5702f627bc0ae8ebd1346014405f8036924b1dac3b38ab10eda2abc3f98a0f0bb22e540d28b7d07360e5459c82a9124928de000876b0ece2ac43b68aaf0fe6283c2ec81a514fa0e541cf82170b5a16941d0838d014202940a98b7116ae05ec556805e8fe7069453e8395073e085c3b388fb0ed62ac43b68aaf0b4a0e841c68009000e1fcc54f85d7150e2dc451b8b950142285c5ab817b00722ab64f7809102b62c6251bca870ed61d9c558876d155e29f40d2839f07361fcc54f85d715da10fc2718395042e002447d800700821da4559875d0b4a0e841c68255146e0aa406080ad0192031401c8aa913462d5c0bd80910a960cfc78589ef02d22c6251bc1a5072a0e7c53e8217008228dc3b5876715621db455787f3153e175c5e98aed16fa138c00488fb000e1da4559875d14821aa419d82e904f61b8c59c888d018e1dec4d187bf1e492a1e0d2876b0ece2ac43b68aaf14fa0e7c1cd87f3153e175c5be8395042e002447d8007013e029459c82a9172a249613d8a408fe70e541cf81a5042e00243b388fb000e010451b876b15621da4559876d155e1d742d683a107360e340198035124a017c4a181890486110c04784e705de1e4c3cb87870efa1fcc3d6888f01fe1b7c05686ab02a604240528f0702360aa416d8a87155a2904066833704ae1c0c18841a58ece1da4559876d155e286c10781a496ff) (ReplayFast.packedGroup 6 0xffc24547dd8eda1d9c3edc0b10fb9081e00687690ece1db457180c512261dac57085b70b5a2a8c1038ad10cf629dc20a81a5075a1b745d186a9033e1f6a53bc5d10785268e20887ed8dba0692103c7670eda1fb43ed820714b202bc3eec94907420e6c05685b3020d1f6e3b687670ed62b844d185ff16ad081e3f680ad001a064c0e5877b114e1f743b487670eda2b8c19f8551018a244c3ae85b70b6616b41d0839b072a0e340cf81d503d6288410387db0cf238a439986fd0dba283c208800703ee07e41978121020e0fbc03c80388fb71db43b389130b6616b41cd8395055a12bc05487da840f1da43b3876d15c60cfc06285b707420e7c04e8929008608f410347ed801a064c0e5877b0fda1da43b3876d15c60cfc489876b15c20a1c52c8a7703aa07ac59380c90fb529de3b6876b007a268c2ff80d116710a1e33e82e9050d072e3b3876d030a1dac57087ab0396252427382ef01f9072e3b3876d0396296448985b307420e6c08387d781823c620e5c7670ed61db457087ab039625242d983a10736041c3b487670eda2b8c3b58ae10cfa09dc4898b5f00161aa40618006850b031457a41cb85d2061427380af01f503163b487670eda2b8c3b58ae100822bbc4a4818709ce0bbc0e58a59050a38dc14280090ece1db45a18a0315de25240c389130b5a0e841ca80c502a6042478387d7000e2a6c452811b06b21e1c56e87c50ada05b2062c2850ed21d9c3b68ae30ed62b840e58a590cfa00244898007018a2d7a3ebc7690ece1db4571876b15c2072c52c867d06760024489875d1e0e001c54d811b15ba150c3818732850b1da43b3876d15c61dac57081cb14b219f40048b4314062bbc4a482ef09ce0104489875d07360e3407480e715b203343eb82db0d561b1c36f888d0ef61efc49289b5050a050c00380a715da3a3c2e686a0924b061c2a880af02810a163b3876b0eda2b84577894905de139c3ae876915c6072c52c867d1686280c07380cd07360e343eb82db0d561b7c446877b114e1fb419d8009122616b41d0839502a602b41428007018a031c5b98ad10a921ccc37e830b16451f5e3b6876715de25245a18a0301d22b640048a77122616cc2d28b4714fe13320e5c7670eda1f5c004891315de25240e58a77168e2d24714800701520984769892501992d260e580090ece1db45a18a0315de25244898b49000e09847318b5e9693072c3eb80090ece1db43b48ae312261dac57085b30b5a19ec5688a7f095d2cfe59f8b3c968f1dac3b382d30cde1b323ebc1cb00121d9c3b689131d3d1f2672a80068eff21cc3eb423b80121dfa0e5c7c9001229dc1cd8395037a072c33c823b0552173c3bfc20f035508e60c3823884771d9c3b5876d15c22bbc4a484e7030e1d741cd838d015a2d1a0e5c7670eda1f245098a7703621dac5708aef12920bbc273818707360e5415682ab015a064c07f87af041e1dfc51087d70476072a3e4c39b0f9229dc1ca81d505551f2676d80ad038209dc3b3876d1686280c3b58ae115de252427381870eba0e6c1c68679054e04ec1f88ee50f92039c0668b4785b61aac5c447c98ece1dac3b68ae105de139c0c3876915c61d7407d8b4716822d243d587b1101a1dec3c0819b0a9220c444a87c909121b7c3b784570d561f8449282589dcb1d9c3b68b4314062bbc4a4876b0ed20e6c1c685cd153e3af434f866305b6033407389249db729dc1cd839503aa0aa2492c7670ed61db457085b30b4a2d8426689249d7b1dac3b484990cce1a7a732c8910f5938e63b487670eda2b8c3b58ae10b6616b41cd83951c712d0e3b3876d12262d0c70485a507420e34052817a96870e6c1c68b4305b61d9c3b689131cca3822747c76b0ed216cc2d68aed095a1aa2732c7670eda244c1c685a5074205ec5d281090d561dac5708aef12920bbc273818700821da4571875d022e029c4da8aed0aa20cfc33c813f1e421b7a5d2c01114d12d0e3b3876d15de2524489876b174a1b34331866d15da0044003809f16852bb63b487670eda2b8c3b58ae10b6616b41cd8395055a12bc5764ba5819a1d9c3b68913174a382271bc9b50aa202bc0a08a0901f51fee3fd8382974b1d9c3b5876d15c216cc2d283a1071a2e943588ad9099a029c0bd4ba58ece1db457789490b6616945a180a716c2133476d4b438b4a0e841c6817a822f16b41d08395022e054a591c32f15352c261858a9a94ef00243b3876d15de252448985a507420e6c1ca838d1686001c7478a77161223cc75e82ac91e71db43b587690ece16cc2d2839b071a173c7148ba505ae1a7c06680ef15b2118c47984cc96133a3c3b6876b0ed21d9c52c8b090b9e2e943504b098ed21d9c3b68ae30ed62b8433e85ad07420e545844a778ece1db457789491686244c00480071d1e1da4571876b15c216b41d083951da6296433e8a7716132cf450680af014a054c4da4a7795de2d0c3b3876d129238dc4898009000e3a3c769876b15c21da42d985ad07420e7c1cd8395071a1aa45d286a10b8e17340f784ad006e1194053846301523994048871b02a60cbc56c82d7161229dc5914ba58eda1d9c2d985a507360e34331866705be13345d24edb81de2b62769c76d0ece16941d0839b072a0e341548ebd84c20294066817b01ce280a747c76d0ece16941d0839b071a027c050817b05ae))) (q (q (ReplayFast.packedGroup 6 0x15440c2875d0b6616941fe8aed0b3a029c25f84cd15b10a165b783f715ed04f610380770ed21d9c3b68ae3067e15440c280c50ed62b842db85b30b5a0e841cf839b072a041c06880ad14b204f43e0877d0fde0a1c0c982171345081e03b80c50eda1d9c2db85b30b5a16941d0839b071a04240bd8a030216043454d8add0a6e14cc38c83bd1292041c5ca8b9909362c045d18bc7081a0fd40d240cf80ee1da43b3876d15c60cfc2a8876b15c21d742d985ad0b4a0e841cd838d0cf6137c067810902f6280c0868add0a6e14cc37e84570e6622ac3be8833091202b40588206819f1d9c3b5876d15c2137c3b48ae30cf601dc19f8551030a03142db85b30b5a0e841cd82851292041c056813d0f821df4419848b075610340d2813b07fe2c0203bc7690ece1db4571833f0aa21dac57085b307420e6c067810900ee2b441428949020e027c346428589be061417780b105091a363b3876d12263c6203bc0cf0eda1d9c03b8add0a56072c06285b70b6616b434686c70ee212b2363c76d0ece244c743468d8a5614bc3b68767122616cc2d683a107360e3474a809f1d2e041c25684af140625242e680e701d2033456c82db0d8e171203bc0cf0ece1db448985b30b4a0e841c684fd0d1a163c2c885690ada159c55f8a0315b205fc033807700f624a451884cb09a208dc053866d0d56001c23781850ece1dac3b68ae10eba16cc2d683a10736002c007808d020e12d43cb89490cf21df4177888f0dbd1a3627e80cf025a1da43b3876d15c61a3454d81290e0602943c3468d89fa033c19380cf021204b4062876d0ece244c2d283a1073e0e541c68ebb0d1a1eac04f812502fe01ec78d81f68f571db43b385b307420e6c08387ab12911a363b68767122616cc1d0839b072a02b40838949015e02c452c8ad105520ab42e7868d0b891e1e067810907ba1da43b3876d15c60cfc2a881850ed62b843ae839b072a144c41d87870f7a229409e8733015a19e433e82ad14b1081e0838948819f0f740e5876d0ed21d9c2d283a107360e340bd8a03019e2b7408682071292039c06687ab015e29643ed8b750e3e1c6c12f8ef88fb71da43b3876d15c60e541c686fd0e062a6c12f832e8f571d9c3b5876d15c20bbc273876915c60cfc2a883fb830a0a16511813c840f1d9c3b6838d0b4a0e840bd8a030ada04343b48ae3067e15440c280c50b6e16cc2d6839b072a041c0568b95027a2dcc3de813b0f0e20ec28986fd0e062a6c20a832f0b9a2aa2067c7690ece1db4571833f0aa2061406285b70b6616b41d0839b019e081c4a48107015a2e5409e8b730f8604ec3c088af050a1052103c0cf0ece1db41c685a503960e840bd8a030ed22b8c3b58ae10b6616b407480e715b2033410383fb15a2118429a84cd0d8e1c721fdc2ef09ce0cfc2a881850ed61da43ae839b071a11cc33d80b116e604f459486a905321efc1fd82da840f072c3b3876d071a16941d0817b1406039c074876b15c2139c06784fd0ed22b8c19f8551030a0c141de8ad10cf602c45b9813d16521aa414c87c116ca1df473788330911033e3b3876d1226081c0678006877b1d9c3b6838d0b4a072c1d0817b14061da457189130ed62b843ae85b30b5a139c17780e901ce2b640668461099a14d435586c70dfa17141de86790cfa12ac52c85d104be2a7a1dec33f0aa21ccc79886de840f1d9c3b6838d0b4a072c1d0817b1406042c54d815f0ed22b8c19f85510ed62b843ae85b3072a081c19786fd0a5202ac05683bd15a203240618a59129219f417484e701d21ccc56c88a7099a0fee3bd86ab111a1b7a1dec7690ece1db4571833f0aa20614062876b15c21d7433d84df0e66229c45588af0ef61df43c087ab108620cc3e1859d091605041fd8a0f07ce2afc21c843712522a8c01980311426252417680fe819f1d9c3b6838d0b4a072c1d0817b1406042c54d81850ed22b8c3b58ae10eba16cc1cd800d019e2b4433d84df0016041c4a4800f01ce02c45c48e39019a1aac354825f05b5033e3b3876d071a16941d0817b140603142db85b30b5a0ef40678019129203a456c84610ee312ac20a813a877b1d9c3b6838d0b4a0e840bd8a030ed61da42d985ad07360e54083894901d22b642308535095a1334257866b06520ef415486a0840f1db43b385b307420e6c13380a1019a041c1034285867e15443ae85ad0b4a19e42e68ebd1721081e073894883970a143b3876d018a0e541cf81cb042e28841028b408397081c0e5877b10621da43b3876d15c61544062876b15c216dc2d68771082a0eac1da8ad10cf6137c3ed848a8ee3072c3bd87dd001a1db43b3876915c6244c3b58ae10b6616b41cd83950ee219e433e8a59105602b42578a7f05592bb63b6876710a3244c003482b8ece1db43b48ae30ed62b843b8867d14b2072c3bd87dd001a244c73a8b268ee3072c3bd87dd114e1efc3b487670eda2b8c19f85510eba1ccc3b886fd0ed21d9c3b68ae3067e15440c280c5072a0e3409f8b01021238a41978b0915f11dc63b487670eda2b8c0d2833f03961dec45385510eba1ccc3018473001a031448985b707420e7c02283f71252027400385bd10a221543b8877510d220ac5a983eb07da105c21584fd08ca18cc22e8bce8fbb06943b487670eda2b8c3b58ae115a219ec26f87dd10621efc2a881850282) (ReplayFast.packedGroup 6 0x1dc2eb843f00521d742d985ad0b4a0bbc0748adb09a21aac370888f1126225444888731096211440987b10b3a0f3407f84830756069605681a3896a2b4a0b6c433046a1da43b38ac300ee28cc31687690ece2b0c3b68a330c9201bc58d413b90ea0326425879a8183090c221808a805304ec2ea80c9018219e43b487670ed62b943b6875d074216b41ca8029034a068c0ab89b7090e252c17784e70dc6223c448879702da061403b87690ece0e7c1ca892b006e090c22181eb0785121e09d80c91311068e09d80c90ed21d9c0d189891295068e020813b0baa19e43b487670ed62b9403b875d030e0bbc27386e3111e22443cb81a31e6a24aa0d1c76b02760694064876d02db00cc2fc402b8ed605b2014c13b0baa032406086790ed21d9c3b58ae5122a01dc3b6875d074216b41ca8001001e00245bf8157136e06140158aa50bfe10fc2718029004a252c49582ef04861b8c44788910f2e023c02181a3144900ae3b48767072a03042d683a10012055c4db8185001a04ec2ea86790ed62b9403b875d073e00ac013894b12560bbc273824308861b8c44788910f2e0f0e0478043042e28920d2c76b027603240b6c76d0bed04ee1ca80c10b5a0e8409d815702a6042433c87690ece1dac57289150eba16cc2d2839b0012001c78380a7022e046c0528a9d140a2b7c08384cd06b2060c2b6894b0d560bbc27386df111622d43e2816d01d2069209dc13b0ece1da41e1440d87fe105455943fd874216cc1cd83fc82771d9c3b480c10cf21dac57280770eba0e842d9839b075604ec55280d705de0ff6083894a82771d9c3b489b70ed21d9c3b58ae502760bb41778a15006a252a09dc3fd018219e43b487670ed62b9403b875d0b66169409d894b09ce10342ec8a15006624ac1218443090e1b7c35584c915b612fc55983b515a602c459a44bf830a153c022808f0f3a1e644018873109a1ebc2ce84bf01f9121e03b844304861da43b3876b15ca139c0c2888f112a224442587970f62023c07f804501622acc1da8ad2881b1da43b3876b15ca04ec4a584e707fa0614060867900ee1d742d985a516722f3437180b1111e2254569889110960ed442287b1156603f421e854f1d7206962658ada82771da43b3876b15ca01dc01a8a150bb22eca06bc43f0bae138c40a40c981821da43b389150ed60e842d9839b071a16fc06b81a5001204ec00380a908c6041c365894b05b60322143cf1302a504ee0d2800902750a163b4876700ee186c55941a58b9a0694206413b81ae0e54060839b0b9e1da43b586a9055202a43b38915000d035e2e385cd01821da43b3876b15ca01dc2db85b30b5a12b456980d70bae0f6c55240d796722e8423d8bcc81831da43b3876b15ca01dc2db85b3018217342e3828481830304554800b0a66035c3338e4281af04ec53e8aa90ed21d9c2d985a507360e3406b86631312132416c828681af1da43b389150ed6035a09dc7690ece04ec1e1c76b15ca01dc2db85b3050b0f6c55285d7176504ee00580ad0ed21d9c48a80770ed61d742d985ad0b4a0eac1fe84a915a61a7c1e186650cc60f5409d84c915be2b6c22c8aeb179a194c243413b94d214d2064c28515010306060813b0b6e16b406484a908290326060876b034a1da434f8aa90b4a199c33187690ece24541d0838d099a28140058007013e05ea060c13b015a19e43b487670ed62b9448a8077074216941c680410022015402d892b136e090c221868d000e028c050817b140a133433180c915a61a8c26f80c112960bbc5ec40c98142028c26686ab00ee110c12180ad0ed21d9c3b58ae50eba03240618a5b12960ba419c84e717921b7a06bc6a101ae1a7a36ec6630d8f171c2e2468d8ece1da448a8ba48a67173c74d44cd8ed21d9c3b58ae50b6616941cd838d099a0b6c56d80cd0d6203d45b0448b844e0212244c0770ed21d9c30c8043136d10363f685b70b5a10521fec5cd1d790a163b4876711f60a1456d43fb813e3a121dec6630b890a1e06688fb15b6252c142c0ef16c1081e33485c4839717342e240cf819e26cc4cd811112d5033e06789e9021a2a620d2c39f072a173c10b40c59d46031209ec3b50829033e087810b140103161cf8395042d01de1ca80c50b5a0e843b3876d00ee26d40ab800b163e214203bc077018a16dc2d68287050a06143b487670eda2b8c2a8833f019e2b4410381a5027e04f44a4876b15c2139c17783fb015e29640e580c5122616dc1d0839f072a011402389291442027410b800d033e001c50d88f2850b1da43b3876d15c6154419f80cf15a2081c09e89490ed62b8427382ef07f602bc52c80ad0b6616b41cd8395095e12d4156800f05090a1e2088a0e834b06943b3876d0ed22b8c2a8833f019e2b44103813d12921dac57084e705de0fec05685b30b5a19e425a839b015e29641ca800f095e0ab4142c0a915d906963e18781115e1efc3bd888d10861d9c3b680cf15a204f44a4876915c6154419f82070ed62b8427382ef07f602bc52c8077018a1d742db85ad073e0e6c1ca838d0dc61b7c39986030b7a10444278855034a1dbc3ba86dd100a085c0cf8a130bba0ec41428b0115f638a424c8af914f62bfa142c0c500ee1db43b380cf15a2081c2d685b7082206941428395073e1b7410b800d0d561dac570813d1292139c0e5876915c6)) (q (ReplayFast.packedGroup 6 0x15323aec11f01091a2e3458bbc8d4729ac3578ab48d1b1db43b58ad70d5e29ca345cbaf097a2d4233fc2b51c5d19565c0845e8c732c1c5874637857e38ba2cbc7450c71165644d88688a9b21642de44e38d661c3a266c7070e06009a25fc489157a1c0455d44898ed21d9c5448a8d0dfe2a2a243ca190e02287a241c06d00de270a21fc511087b182c70f440d830a02c417580fe87fb1a2c34c85c481a7034c1a781568787093c04e43b98c1218dc1f08e2510dd0bb62bf875a850f040406f4285888a3bd2120c44d0aaa16ea0e6c7650ca9069622a809c83471da417e86930ded055e0c6815682df19bc054847081c7003c2e48a8681bb038c00080dc82db0bd401441678b3e168c208411789d6160c22385ba81af1674517817080cf005c77e402d84fa0a0c65a402b8cce0ea4051849d08dd00a62778106804f1d9c3b4802b1296285c3b387690056252c01380290ed62b9448a83a10b4a0e3400587d7000e296c06180a1013e2b4c0bd867f141a089c0dd802f00f900ae01380670ed21d9c3b58ae5122a01dc3ae83a10b4a0e340c382ef09ce035c07f87b10f5a212c44888950f2e00ac00580070146028404f817b140a133435586e10bae17645528a15048200cc4958443011900ae01580290ed21d9c48a802d167a001c00681a281af00ac01487690ece0e842d985ad072a02b425a811702ae035a08bc009004e019c3b48767122a01dc1d085ad072a0244003892b02ce06241218443011a26dc3c981531e0e045c08d88b502122a745028adf0f8a0d642b6816e82d319ac38e4167805600a43b487670b6616b425a8ad3005a02c41fe402d8ed21d9c01485b3005616b425a8ad30ed62b941cd8395167a2cc433f847914b638c459b402b805a0f5401685c9005500b6013806700521da43b3876b15ca245403b83a10b5a0e6c1ca816715a6137c5d985d70bb22a9450a8033005a00d412080071256252c0c48443011a0bbc3cc88730f5e03fc05680b30162296c4db82ad014a054a0b3cbb3004e019c01487690ece1dac572891500ee16cc2d685d70bb22a9450a83b5077200cc12080351566001c495894b087a062417784e7011a1e743cc880310e621343d780ff015a12bc231846515b62b7c2a08f0c8273089c0fd40d795a602c44db40c785da073a032c40700bd009e3b487670ed62b9448a8077074216dc2d985ad0b4a0e541c680270baa175c2ec8aa5142a09041ed8035006600b44a5892b030e0bbc2738443018e023c5ec879b0f3a1e64056884b100621cc3ff884d0f5e03f40bf8a0501d22b6c26580d7050e02b401487690ece0e6c1ca89b7016202bc5698a5b076a0acc0cf806481af1da43b385a5071a0e840bf8a05015a1d742d6839515e6055c0b38169136e0e0c09c859c818f1d9c3b480770ed62b9401385d7154a176450a8033125600d44a5802d0b6e16cc2ea83db074216b41ca8041018e035c0568157136e010c0578a25033e296a06bc0410ed21d9c3b58ae50052245479b89b7091201145128ab3033e0ed452d81a515a619fc59e40c7808201dc3b387690ed62b9401385d7154a176450a8033125600d44a5802d0b6e16cc2ea83db005224541cf839b03de035c0b680c70f92069606f8b1f01c5031e3b48767122a0ed45598045136e031c003416d80521da43b3876b15ca0e6c1ca8b3f167a0acc5958b4714b609f459740d780521da43b383a10b5a0e6c1ca80ad02ae0acc4db80af14b5009e06b824117660f540d287670ed2009c495818902da212c3cd808f00821da43b385b70b5a10345cf416d8ece1da4013892b01ae2ecc1ea81a504821dac57280770eba1f6443a86550c4e05b40d881e1142a0bb40e6402781ae2ecc1ea824100521da43b3876b15ca24541d085b7073e009c04e80330062010450a894b05da061c273843f09062b4c1428a2500a226dc00380b1078603fc19c87b114b6212c72a87d90326073a241c7670ed200a448a85b30b5a12d472c84aa887f1da43b3876b15ca139c0208029122a16cc2d6805500a6001c51289b7067a0f0c56984b5014612aa1e1c0b10a9608e20d2c0290ed21d9c3b58ae500ee0e842db85b30b5a0e7c2cb8595088610f44958ab3013a00cc018805500a6010450a894b144a26dc176833d047202c40d2424180ee1da43b3824104862854019892a82db16dc2d2839f071a05b20d1c0290ed21d9c3b58ae50b6616b41cd8395056612d452d867f15a5035e3b48767154a00a41d085a5071a05fc502843f1296035c5e98b1907862d5a06bc7670ed210fc4a58aa5122a1db43b585ff03c207ac24184871e321da43b3876b15ca0bbc01480770eba16cc2d6839b072a0acc52d84bf01ae2cf41d580b30345121e3b38769087e252c2d2838d074205fc5028aa50052138c49e44838ed21d9c2d2838d074205fc50280291caa120c52d8487097e138e5a083c31619121e01485b30b4a28345af80a90996121a25fc7690ece16941c683a102fe28141418b27160a0f0e0b483c2887f1da43b385a5071a0e840bf8a05122a1db43b585b30736041c005843f0bfe07842418006890f1dac3b4876707360e3456d80f515020b7c16b866f0d95120e3b5876707360e3405180a10a9a0b5c36884cc887f1da43b385a5071a0e840bf8a05122a2c645ab815b14d22dc21e1c1830ed21d9c3b58ae509c6) (q (ReplayFast.packedGroup 6 0x21042ce43838ffe0e0a0c1c7fd0705008e3c2802282e30e9470e408d83120232069c18302e1015e02b80d2850b15f414242ed8ece0bb21e1c191078506960c881a480cb0054032416f875205ba014c18f00511cf600d8a768a67005c29940c18312030239dc00d1555086e1d2821a8e730ea451b472d874a3bda37dc0131d491be61d28ed48def1da476346f585f23b2a359c0171d89054e0c6815287830e941e0409d832202720a8c18d02a1053e0c6814e82ab06340aa43eb874e0faa0bfc18b02fd05ee0c5817a8cbf1db432f465d8eda197232dc76d0cb519663b68658877f0e941df43c5874a0f12236c3a908d911ae1d4846a88d30ea4234446f875211ba238c3a908e1041e0c7810687d30e9c1f443ed874e0fb2356c7690e811a8e3b586fa8d1b1d9c3ad468b8ed61be233fc76b0ded18e63b586f482f3062c0bc417d831605f2317c7670eb118a63b387568b6f1d9c3aa45b38ed21cfa2d6c7690e7916963b4873a8b2f1da439c40e3874a038a0b6c18f02d9138e1a78ee2899322443ea44358e4a1c82218c3830b3a3ba440043ef8fee0e0a1f2c383100620021d0c09100c10e7e048807e873716f4717885710a620fc442882d113a138c22f4395812201f21c6c3e502d33afc22f40778b7a380c4354027886a168c21840258ed21d9c1d085b70b4a0e6c1ca838d0c72009403b83a9099219b40138e8302d21c6c36e85c51d160cb429485cb02f610b4155848b16a22e3c5dc8b6d16f62c5c0ad827d0f36271a013c077099219b41d480250c721db43b485b70b4a0e6c1ca8bb5178a165c36e85c51772172c2e483ef16f6009c7008b85168e2e3c155839f04fa10cc31445978992165c5a38b8f004a1cb45bd8bad178a01dc33683a90ed216dc2d6839b072a1b742e28bb9055617241f7827d08162e7c1f98a3e8b2f38045c2439f875216cc2d6839f072a0e34113813903ee0cbc10b80a70a562e9425a846e899301dc1d480250ed21d9c26486710e36171427e85290b922eb45cf84cd87e638ea264c0250c7219fc5da8bc5177a1d1401383ef14f91226303859687df171c3cc40cd916a1f7a03bc76b0ece16cc2d280770fda18e42db85a5176a2ebc06683a7091210cc1f784fd0c0218ba066c077019a18e45de8e83171e16cc2d284c90b6e10b43ee87e7162d122601283fb019b16cc2d284c900ee3a0c31c85b707360e3416c8bb5171e2ef45c282c1140e03343ce842d0d4629e431586ad0d1901de01286390eda1da42db85a507360e545da8bc500ee1f145c7868b0e5a2dec266848908660e9c36e8bb9055609f439380270c53295c3158a448913133458b8baf00ee1f145c78bc50c722ed4012876b0ed216dc2d685a5085a2eb4298850b0c521e6c2448ab915760c1473886dd17711336266868b8f9201da314c76d0ece1f5c488862b121901de5e28639176a00943b383a10b6e16cc2d2838d177a13243a2802700ee19fc31483a707f610cc58b83eb0c321a2c0bf8a1d156e27e4746806d124d19fe31c8bc5176a2ef43a28bbd07360e3416f8793019918a631c8bc5176a2ef43a285b30b4a13245d787670b5a2eb4298850b0d162b52266c02507f7089c062c1e10375009631c876b0ed21d9c5da80c5004a3a0c3388b8f0e361c742948305175a18241fd867f0d990fee31c80c5004a1d9c3b486710e3614a47418b8f0b6e16942168e01170a16cc5de87dd162e13443f340258c722ed45e28607018a0ea47008b850ed61d9c2db85a5004a10cc58b87c3168e19b45c786cd056a0fec3df877487f72ed430384cd175900960628e01170a1f0c5a3866d004903163b587670b6616941fd87ed07f6205458b85a50b6e18e42198baf018a2e3c5da85b3177a13243f383a707de1acc27e86290c5f16f442b883f105a1a2c22f46298c5e18a403b47e7976a1da43b38bad0f36182435185bd056a215c717883f060a207438f84fd07c90fee40a8b170b4a16dc31c8433175e03145c78bb50ed61d9c2d68bc50c0e16f442b8855107e21b440e882d0fce1f0c41583a707de13f429a845f08ba12dc36586d10cc60ad45dc825908fa09f41fd482b976a181c5d6879b0a160f923e1c6390f8520567008b850fb60ad40628b8f0c722ed409c83051c1d031631c8e01170a3a0c5a387c2804b0ea42d985ad072a0e34113813903ee06ec19780a7000e00940078009001601f406284b5023e11ba409c30b100b180c71744cd8f3638bc70d84cd07c91fbe19381fa8fdb19ac702475d874e1d741f747c98f921f163b587670b6616943e246b387360e3416d86a38d661dac3b386a28fbb0e6c1c682db0fb7089c0df44bf874e17121fdcb7b07f62cd20b4c7690ece05a2244c489099a12fa3ebc7690ece23f447f86ff120112fe3b48767097d1f0e5da8bbd17662f143e1874500ed1f263b587670b6616941cd838d05ae132c368479d8ed21d9c196879d0e3d1f163378e048c7337fc3b3876d0c8a08bc31c801f17091ace3b587670d662b0406646b38d5a1acc53647c38c9e2ed23e0c6d70d6d1efe29583ee8f63083c20a47ad90da221a3d5c86d113d1e762978a068d471a8c55b479b976a10745d647998e4e2ee23c9cb85058e2d423c3c88510d51df630387450a1e1df23c0c6070e8a1df638787738ee622723bdc3051c5d1dd65568b6c8ee3143c32a476f8c02) (ReplayFast.packedGroup 6 0x2e3e2aa855b08dd2a360ef82cf037900960128a8c848300941204117804a045a57ec02515f92e2e0128eee8f8700943e145bb804a3bfa1d1c0250b750ac601283a2855f0ac41c782ae97132b0474c81fd0b2a07dc10c8ef0970b2c1c3424b2f8c42187c0fe8b2e96ff2d044ff4b7b840a3cb2516c10d133128ae5158a2d0dfe28a25bac7d110fd2dce344845d1cb621fa423c84708b92dc63018e3296df1dcc38648918bc622443114b6d880e038a5b2c47d17a12d862bc83651e092a1623c87ea93db09fc56f49019d321d9c48049bf84320e524cfc99f13da042c54249bd84d617124a7c94f137e043c4de4b5f812200e25abc32d03f12d560058a6896a712f44434b518122017a5a4ce5b08b92d1e1f98e1496870afc12c477b8ef607ea03bc0771de12d0654b810b13612cfe0518eaa874300241d04b3d8a1a117259cc3b708152cde2ee83ae95c33b9c3aa46b595c21ad259ace2d04b12cc60a180628bb7176c0cc4b2f87e207e41f6830509fa1c32595c0091d3d2ca610c81f6964f09dc591c0110286027c0704655897a195258fc52b07d92c6e4ef89cf01de24ca58cc40707d517b601b85ed00712c5e3028a66961f1cc42184b0d856a1f6a410c2c3104121ae00681d500790cf6006886a808f061419e804717152c260048a988d6b1d1435a492b92561892583c75b14e12c16141819a847302bc11c448980ee1222580c1fd1e592bfe30385bc95f711e453a4af983822bde0fe819895eb11e44434af3815211c2577c3f514cd2bb6797874095d73c741d84ae587e211cc4014ae38a16117a570c7ad1ca52b7e722825895bb0cb40fd4ad98c12299a2f2ce990ece17921c0c6410d1906260c487570eaa2484732808d070203fa56bc15102aa0d2c06f4ad58aa614da0bec1fb07d601ec0be4ad380360f02568c1df03792b0e125865c82fb0dd40be4ac18c9e24ac3114abf8ce214b455ec0a708dd2aee0eb8a31037a06b4178836f05b52ae65ab8b5507452ade3c8881e956b1ccc79787f8956712f422d499b87e6266a556c47309fa11ba555c2b503792aa627484b50b3e1342552c1d703792a8e087804e953f172c2e24a9d88921982448c1fd11212a6e161825c95330ea47894a8d869209141d149c78e461c742ab89c69517199434e8720950f07ac2e5887c95030b040da4a7f88f21a2253ec2c104b129ee36b868494f3113c3304a778b5e16e40c681910816017a539c3f707e62ff2536c479196129ae1fb83f317e9296e128865c94b328fc6c94a578e62150c2184a458042363a51fc0211a2528de0108d06946714347114a3183ae06ea517cedd0e99289640c83e294470a5c1384a219a6a027c6544a1f83d2287614e89ee942f384c4004a1588e613f422e4a13890a2002442c4bd1109283e36a869e941b02a413a48ab87aa22aa503c7d107652816710825a94071c8438e837305d92806391871b068e1ab24fcc1e113d3002401e49c7869a1ab24dbc1bb0c7e17fa4dac2f70cfd26ce0518cc2934702a413942e18466384216ec2e1070e0b724cdc3e309fa11bc23983b29313028c24b846e92d7173424c83c4929702bc07f4949925211ba49ec00f077d24ae42f8a70925300041e249278ce211c248ac44f0cb9244e224865c92233afc22e490d8e4a1882480c64f0bc5076e0ed81ba91ff11f422d46c78cca1b1a47ec2c31139008e011873e91f70f14239845c91e71e4440748b5804233b2455c00f0df122a61f880e28c5b0f84316862291130e545fb47bb8f760e0a3fbc7f711110b1677388b885730b1415c84308f3b1e743ab48a787e211cc1e248a587e6299a44fc3a50b92171244ec27d04b1226e3a1871c9133024401d4891838206aa447c2b5038206f2446c6d70d0d221e3fb85bc910b0b0c41f487d801a06aa43cc1d5037921ce392862490df07540dd486d85e60b6a435c1d5035521a61f988618a1a387a42ec29d03a627ba42dc27f04b11fd62e887f490b313ec06f42a1854206ba42bc1d1037521563ad87e090a70dc40bf485188e6213e13b86a4909b1124129866090970fcc23d83b2908f396c3e74845878e0eba421c3510d59210613d8836907f11f413f8a40907b11ec3f5483b84fa20de7268258906720243b6862490630e94003482d874a19940e5482b84ee07f40d748219d32220c35b481d909222f240ac7250c9a187a408c5d10789200e2e8801b078920061f983b28fff19cc19587fd814a09ca3fbce5b08b51fd600d81ae8fdb3afc1f147eb9cf2116a3f3c6651d451f7e04f814302511f761fb83e08faf1ee440f47d584ee06723e4c50d08bd1f1e25485cd04351f160c28eb0881b1384206428780160a1a0a0c18502811f0e17c8ec88ed71dac76746e38ec61b8a370c7630dc104fe0c2813e8e971d7c3a5474d8ebe1d323a4c75f0e9102260c480888dbf1d8c36f408f8312023a045c189011503fe0c380fe81f7061c07d40fd830e03f2399c7610e651eee42587c68f731fd43f547a78fea1e9a3c8c7f50f211e9641f87ba8f4720fc3d2478f907e1e3a3cec87310411e6e44888368f3322444084793915220f2011c8b500451e2e436887c8f0b21b43dc477590da1e8a3b6c88510c11da6442878a8ecf226c42e475b913221e23acc89910b516f642b85bc8b3b21342ce4757908e16723aac8450b391d06421859c8e7f))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c39589b08e0f042c2a889fe8be3062c0c6818f126a042c49844878ec60bbc2738ae10dc106263138191031606040c6818f13c2248c54b8993127e2a543b0855105de139c3708893112a21c479a8a930c762a242bb8439109102262d783930dfa16cc0c8818b030206342dc839d031e033c3af87071f4e27844918a97132624fc2bc855116fe3eac11e8243047e08dc2438a93141628ac52d86610be217cc31f8a9515062a24273844100da1d5c0c48921025e02227d5c18d132616bc1c986fd0b662a5c2a8833f031627842bc8365031e24fc0c889230ebe06042dc839d1f560f9445f88970e9e1aac7d68a930cc217547d78a950bde2a0c22084e508613ebe2d783930dfa16cc54b818f127e139c39386e29f5b06041f28877031e24fc0c889230b6a0e642218f3508621754273868b15293eae0c589e10af20d940c7893f0322248c3af85b50732060417582e305de0b9c5058a63152a28ec7d48a9308863eac3458f8f0d561b0c547874f1522135c40e4fab8baa17d40e68a8310ea13944244fa98b720e742f8866096ff062c0c68b7f019d2ec63ab89210119060e046892103052dfe2d783930dfa16cc3838fa70e8a2dfc31385b9073a197454988f50c9e2ec436e8bba96ff16bc1c986fd0b661c1c7d38a970e4e2eda3ddc0e705c61eec069470783160634383870116fd3e9e0c5818d0dfe28b651689e69f4b06440c68393073a085c00a805e9f47030c0834fa18ce214a475d83810e453e7e12282169f3b15645e44f9b814202942c5817b070a0e1c1b8836b056609ba7ccc31303f13e5e2bd84ca89bf137c33d86de9f2b15640aa4f938d8e18a27c8c4d90ade16724f4c9e901393e3e17e86970d453e3624f84a507453e2e11781fa9f133c4414185bd1f0f184c3444f8589de13d42344f8386920aa27c0c3ed088a3aea7bfc5d10936086a710c10f04b509b61938017052a09b413985bf0fde07e40d6824506de08347104f7d88e603827bdc80b16b63d9a7bcc32703f11efe1d387be9eef08ac11082b09eeb1a7c17e86a69ee7029413982f104e90466000811900c53dc620383e89edf09ec7b6c19d04b63dae0fe830503f137fe1b381af1c8a27ba493c4450ce22e3c33889271bfe11ba7b4c48d0df13d9e23d845c9ecb1804538473d874a1cf27b1c7750f993aa622e8ea90e193d86759832903f209143398ebb1ebe1c8c1588381059a0a341374f5f870a0c941b68ef49ebb18046c94f5b840a06627acc7510c853d5e182825a9eab08a43234f538c022b027a8c4bd10793d3e25e8e6e9e9b11ec73d4f4b8c0e394a7a4c727090a0a0c3444e4d9c9a096a7a3c6e50d41201615f88049e8b1c9c4954f439cca1fea7a0c33f0e653cfe2e386e50bf93cf633482709e770be417881bc9e73143c22f431585620c5416d4f37807a00dc275845507453cd6121844303992f562e185c10d3e1a941a682f90561134e17784e701fa2f5404644cf89a616842674f3380d60d840694f31874a168c2d083da9e4b0bbc36f4f218b1a05fa10ac50f08b9084e109821505613c6e3d3880e9e2f15f42194f1383aa00342e58a311e1b06b419e81bd06de0bc40124f058ba206b2435c00d1e0a21aa785c20f03f121ae01b81a510d53c262ab85b29e0b0bd40de4aa5843e07c45524ed583f207ec1068209174308941584aa583ae07dc0fc8aa5174208941788ed48477083c11d465f8892197c0fb82090cc13c062e783bc847707dc0fc8b9104753b962b08ee49dff167c20a436d86ee0db40fd4efd89ee13cc39e4ef986de0d9c0fd4ef786ee0e0277ac71f1ddf1c8c33286ac9dd3006c2e88eab035e06ac0fc83411d8d3b965dc85b31dc70d1c0fc481190220faa76ec6430497192c12586609db715ec1d184eb09d21cf2762c1170b061cf427483a29023006c2e8881107da2b4c278857d0aa6111c1d14e718af639c2751c64f0c4508ee009820f04763a8c76281ae9dab0d041584ed38e4e1a22767caed0e653b2e331868a9d8b0d047624ec9865a04a2763c1f903ee0da4762c24705613af62b181569d731e9c05e4eb1801a3aae0f381aa90cf1e444334ea5801a079c0d64ea3841e004c11d82f9035d3a7e27484d0882700340ea84129d3708cc0df441383560d240d6440f882616ac2074e978b1218ba1c0c58907013a5623986a49d1f15f42c184709d1b089c72ace5502713a2e29489269d0707ec1a181f69cf3087c12981ba9ceb08a40fb4e7189d60902731c31b03f139660fd8e55837607dc1b38e4585e638a2721c1fb1c5207da71cc3710b0e05fa718c2291c6238cc71bc36b02fd38ce11481fa9c63162c2c6864a9c5309341a182b09c430bcc1584e1d88ba1e9c4174e1b8322063c00681d5006d38560c8818b1c1f089c03e4e058cea11b232fc4490c7e092c32f4e03845206fa700c58702f137fe2748bf58b060e8a5e9c7510d952136322864b109a06ea5e7c67304e5047e1b58581023e05ea5e6c09100120e8402f8bc9869e054a5e3c6c313692ad6276868a8b37164c2cc859b0e020d6c55a476b86021daa174c2e90cfa1b7a5e2c58506e61b243144bbd83f607dc1a1824f042d2ee61a885b289f713ec0834bb58cc22ece2d98baf8d8e1ab25d6c01101b12e8e27d86a29743172c0d44b9f87a217f25ccc10307a600e25cac52907d92e460fb836903f1) (ReplayFast.packedGroup 6 0x6040b783350ff639941c180c906b227ac2a489fb07de3ad41f288b1072616bc18686ad0d3a15cc4fa45f383020334085816f066a1fec732894b0be115ce05880fe861b033419a810b0112062c0c6870713fe1ccc33e86190cf2272c4a786f504aa0c322a4c5b9073a17cc330435988820cc607f823d825e023a0b7c18b0eca1d8c4fd8fa913f903362f88191031606040c683930b5e063c4b1891b06b205bc4d886ad019a1a4c348898301ba269c19882e701661384574850112da3ea44d682430479140611f823d9e8603fa066c5af072606340b789b10b661ab4332818b12c60d6446685f10b720e744d7823d0cc226b428080cd0662260c10ec69b0b8903360c681911236110c12184e705de1d8c33c818b12c6169c0c0838b07ca0fbc1c18897019a03243718f250bb21aac4b6868d0ae60874035806d12f20e044d2421d8c4e062c0c68963119a06043dd821d130e15244bc4573831a064448d818b12c6058c046454987320e740db85098fce07ba280c18d02de26c42d7839309bf3bbc2d9437f8cca1c8a11ec18d0b5e0e4c2d986ad0cca233439181898b4e0e2c36e8f9282df062c0c6896306b2064448d85f10b721c9419b8189135e0bbc273816f0e3e0dfc2ea84df047a08dc121897312f226b431e8a5a89bf1c9438f84e705de1d840c681911236062c4b185a703020e2c1f28897104621dc37086ab0d1a189c49a8ead135a18ec4d2857700da107a1bfc72505de139c0b7871f0ec206340c8891b0b4e06042dc839d071619844d6824308860f941c1889701922abc1bf86e11d5a1aac313868c86ff06341ce85b90cc226b42eb899d1162064448d844309ce0bbc3b0818b12c602240c086170c1a267c1bf87330b3a19ec33e816302be153406080fb0f4e39721bfc5b5031a16e42a489a7076a0f6a0b7c761031a064448d818b12c602242d381810b720e741c5816f0c52033c2bc837f0baa19844d682430c9e28ba1bfc18b031a258c2bc87610322246c0c0837f135a090c22183e50862225c39786e286ff062c0c689630af21d840c8891b030216e41ce865d0c4e1d3445c88bd117e3b9c1f286e3046e1cbc4bc88490c7e10e44d2416f8ec206340c8891b0112062c0c085b90d5605bc2ea86e11116225c45983e5047a08dc121897312f226b452d863d0c4e1d24067416f8d5602243b0818d0322246c2da818b030216e42d7839d0cc22f5c4d6864f0486175c2ec86170c320f944ce896d133e25cc45f88970e921b7c26f82e9019e19e44d389830dea0ed4255866f015209d4364816e83130cdc3b08725031606344b183590322246c2f880890b6a0e640c085b9073a062438f80cf06fe198434586a317ae26b435586790c9e090c3a488b7117e3cbc1f2873305ce15244c18697134d0dfe0c6818b06fe26b430b8619133e25cc260c1910b7216bc0c784c10bea0f547488036898306441c9839d031e00fc01c81eb13a90dfe0c8818f05933ea42f7803e83131c942da85a707320e2c0c486290cfe199439041898e4a062c0c689630be2022435d86c1130e039c3908b628113169c0c683930b5e0e2c37e85b3011218a40c486bb0d821afc164837f061617c4280810b168223344d5898701ea1302280c18b0b5e0e4c37e85b311ae27fc4e989f701de13065a2872704de2d7434a85c486ff062c0c785af07261bf42d98191030206342dc839d13c2248c54b8993127e2a4453187610aa20cfc07a84dd0ae60b8c1ae872716ba1b943308a930486110c21842c98dfa169c1c586290d5618bc2d783930b66062c0c0818f0a02143c28482c9060e1fc43b08839021a0dfc58d89df09ba1d543cd84c09073062c0c68957130a264407382e309ba1304394c8390f6603f2164c18b031a1ca20c4c0890b5e0e4c37e85b3031606340c482c90e530444087870312d10b2637e85a7071618a4355862f0322063444982c90e520dfc0868919088610e44ca863b13191ca618384e705de16bc1c986fd0b661fc43b085090a0206440c0818d0b720e7424388490baa225433086df0e5210c4395810d1232090c4ca472b8322062c48e824313c50b262d783930dfa16cc3f883070b4e0e2c31786290d561cac1644893831606344f2810d132d1fc60c5818d14591cae0c8818d06fe04341b0891912ee110c31e899486ff06440c5891d088610e44f1863b13b50c1e0c5818d031e24bc086893285930dec1bf85090a0206042738849112a0b220c4c6fd0b4e0e2c04486290d5616bc1c985b30322062c0c085b9073a063c0c4866111260c1c4f08923152e24fc54a8a930ec20cfc17784e704861cac3c187b307ca05840ae8309818204bc07d43078322062c0c08307061217c408589fd13fe247c3f889fa912706440c0818d031e264c4d889af123624c44d6830706121fc63b082ef09ce090c1f2872b912e0b2639386de83131bf42d3838b011218a4355862f0b5e0e4c2d9818b031a17540c4830b060e0c2439582c9135e042c4fe42c98be21aac0c88181031a1d8c17784e70dc2222c44988970fe221c41f28a2b090e2b8408585770ae6057c48d89a513560b2411b86410d9225d2570c6270322062c48f8f35046e27ec31e89c29457189c0c8818b126a042c48f8f35087227ec31d89f0926b189c0c8818d12363cd421c89ad0c762692395c5af07261bf42d9818b031a)) (q (ReplayFast.packedGroup 6 0x3cbc45e8181031a150c3998849067613844bd8697131d01b60c5818d00d6033c3af80c10322010c08688cb0ada0c1c04485b9073a063c32e86610c4e175407d874d0fe222e445e88bf0a863b9c03682c9112501b60c8818d1232060417784e70dc62124398843907ca263411b863f12ed01ae0608191031a010c0868919119615b404485b50732062c0c085b9073a01b44ca865d0cc215d431d80fb12ee263404181330fe208dc0358439164a1d843a886c7164219fc58e88930db21b6c587406d831a010c08688cb060e02242da85a707320e2c03680cd01ae224c284898501ce2d8c3a8818281af06440c6810d123225dc22187650ada0c1c0c084e702661cfc3f980e51e650336021810d0182169c1c580cc80db0304021810d0b4e0e2c03680cd8d1a18bc355866b019a224c0998043060e139c1778191031a043448c84430eca15b40c083930b5e212444a86df0cf21ab439040cd8b4e0e2c3468191031a043448c844304861d94465856d060e0e640c083930b5e0e7428481a3130a264407382e309ba2d643278ab90dca1ab45ae8a570fe101b60c8818d021a24642218765119615b418381810c8226340368133019a224c28481a3130a264407384dd01ad033627380cc8267063446583930b5e150c29f8999131e04c61fe86ac819b06440c689190886090c3b28181176103060c8818d0086043448c88cb060e062c1be836502c205741b0835d019e25dc4c285750a122654449844309a5010e0c5818d008627840608a93019a0d941b080cf0aea28a2066c18d0086264c0c589e111ea16e41ce80c11526197433080fb16820cfc2a88627031e24fc0668a9509ce0bbc0b78191124602240c08131019e15e43a688bd117e21241f28439046e2a2431f8a28826316e41ce865d0322248c0c589e1030215d431d8a29151208dc2bb8439086103ee1c985af176503060c78043127e033454a84e705de05bc0c689930322248c0c589e10302090c22180fb018204c409a8bd881f7063c49f81911246062c4f0816102ba134a060c15f0886090c2188383026604dc0648aaf0182056c07d415f848605940b1815f070603245578308819b05bc02188f5031e24fc0c689930322248c0c589e1011216d41cc8181072616bc1ab80cd05d60b8c1738a0b14c628ec7d485091526033c2218579047a1ab433f876b16821aac541855109ca2d8211ec18f127e06344c9818b13c2060433c86970d262a3c5a0854b09c23b3a0b7c04311ea062c4f08089031a0e4c2dc85af073a1d943b08af115262d045d78660819b010c1bd8357019a063c49f818d13260644491818b13c202242da839903020e4c2d7839d07061fe43fd80c9155e08f479784c915060c34505840d151e05bc35686a3168217542f781cf1526064c2218619011e28640208216861b010c1bd8357019a064449180891f520c342218a9286f723d40c589e1031a0d941ae80cf0a12298a1abc18d0086264c0c589e1072616bc19c833f147618345a0430d831e24fc0c689930322248c0c589e10b6a06041c187f9155e3cbc11e8a830ed605bc547854b09c202c4218815f01f508f655780c909ca0d620b7c6790d222d042a88732819b0644491823f0486282c7d48a92808702240c8818b030206342f880cd02160cd446b891f0086163c2cc859309c2137427284e713ea27dc4f589fd02de068c067823d061a0f9411f8243137615244fd430d8b6a062c17582e71376272c34b876a847b16d41cc818b117e22c43a586ab0cfe19e4348869c834716d42d3839907161afc0c1c68b1f2619fa0b7c18b11ae06341aa835b13a614240674043831603340858191123e235c19a85f101120e640c0818d072605bc4dd823f05d6068c067818313f61d94221823d06aa274c28489fd0bb2010c5ec808f015a02bc3cb89cb1dce132437180c70cf2064c159404385d608fc0c5818d07260e740208043025e253c07f82170f5e064c3bf80c6847b0bac11f83830a02032411e41838322062c48f81810b720e7432e863b0aea27c404189c30872120c1ab8ae70305068e2f882eb0322062c085891f047e0cd40c085b9073a1d7c1ad850107ca0e0c09788bf0192023c2c884430e9a27ec313865c82df062c066810b0322247c46b85f1011206040c683930b5e05bc186837b05c60bbc17389d313fa272c7d489fb0886142406781a30d561b0c4fb85710e9622f442487070c1b1a4c35641a38316063408588d70a12033c0c8891f08860cd42da83990302068c34589b50e0e27fc38f85d50cf22f8439988ad115e21c442487471e6914262da85a707320e2c360868b1f2626d2186c0cd0216062c46b8089031a0c341ab835506b6270c4e980cf036e15d44fd850913fe17cc320860d0b4e0e641c5862905b21aee33987208c1b1d4430686171d76387c5e545f38b4e0e2c2f94509836e0e641c985af073a16cc35681890a1117ce346862f0cd61c822bac5b9073a18f432e430d819a042c0b781910316247c0448181031a0e4c2dc85af073a0c3411b8243138627ec32e85490c4e18fc31e89eb13e2033c77a84410aea16cc3a6870710390c36066810b02de06440c5891f066a17c404485b503020f943fd838311623994064835913d617cc4e5830d13fa1dac33c86930e0e1a7639989fe861b0334085818b0be6272c2f88191123e) (q (ReplayFast.packedGroup 6 0x1d54424894f1e5e3b9c39986790d46259c17785d905d20e0c4a6895306aa067c37a895505a607ba041c5d500de06340c8818b122e110c12187651192063c49685b507320e4c2d7868b12ce0bbc2eb89590106022c047c5430a7e25a4098895e811701bc0c681910316245c22182430eca06043ab8921003a0232041c18d0322062c48b818f125a06042dc85af01fa1ebc73289210eaa023c2a0853f0082256c09e895e80db01ac0c68043008a04440c8818b021e245c02c89650886090c3b288c9031e24b404485b507320e4c2d7806d0d5a25a42a183370106033c38f835b17ba193c5eb808b09ba1394273896112b2259c33f85e90d7a1712045c18b031e063449685b503021cfc21888b305c60bbc3a5895512ce1aac4da40838b5e0e4c35685f280df06340c588c9031e24b426e84e712c2068c4b3406d80d606340218045022206440c5810f122e01644b2844304861d94464818f125a02240c0867900da25a42a183370e6622bc42484e109ba139c4af896112ce1a5c0d18953019e0b9c2cd406d831a010c02281110316043c46483930b5e16cc332821d0b5e0e4c2d9806b031a010c02281110316043c02c89651dea06340c589530b5e0e4c2d986650322245c22188c9031e24b42d3818107161a3435585c507fa1a3c4af80dd12ce14fc05984870c9e2cea035c043008a04440c6818b021e23240c7892d0b4e0e4c2d7838b0ace15ac4b080cf00d61a3431786c90d8a25542e287210d5a1a6434d895f12a6037413780b304ae2cb2035c04500860444087818b031a15ac067856712c202240588bc080b3010c022810f0222062c0c685b9073a197402c856b0ad2033c31d895c80b3010c0228111021e01ac02c818b031a23242dc839d0cc203ec4b483370a861d842ea8191031e02240c088490b3a1d5445787d90f661e64399806d12b20f341d5806f12ce3ea401f406f8cf2062c0c7818d125a16d42d782ef0cf603fc0b5895e80db19e4035818b031a23242dc839d0cc203ec4b485d50322245c0c7892d07320e4c041854912ce2534177867d047e031c4a980ff032602b4159406b8316063c0c6892d09ca139c4ac808312cd0166022818b00860444087818d119216e41ce865d0cc203ec4b483370ec2189c0c88917031e24b404481810b2210e4220895d12b201b431f8083019e25444b3835b046e0bbc5174045808602240c8818b030206341c985b90b5e0e74183806b11a2255c48e80c100b2224c17780450b22110c21c89e313b61974036863f176a189c06789c10fe20d8c11b833f145d0116021830700b2224c27382ef0182062c0c6806b12ae15140c8891d011206042dc839d008a033c2b588490b3a22f4037865d0c4e1d341be80c880df010c18380591126139c0c0818b031a01ac4ab854501820114067856b01ad01160608043060e016444984e70316063403589570a8a0604057859d0f661e0c424889505de064448e88d10b720e7408689db026619842ba85d501f6270437187f1046e01bc33d83590116277402289d68267062c03580c100860c1c02c889309ce06344ab8545030202bc06bc59d05de064406b891c821b0304021830700b2224c273818b031a01ac4ab8545030202bc2ce82ef0322247403680d78e5603263d98783066102be02180591126062c0c6806b12ae151418385670a0e15a44ef89db015e19040fd40b18ea216d42d384d0815f139c0c5818d12ae23442d383930b5e0e2c346862f0d561b1439085c50d5a1a6c33c8699138a3c944ee80af1dbd01b62dc839d0c76197202cc0c1031601ac4688043031a02c402c806d0ace15ac4ef81a3019d03060c5806b11a206341c985b90b5e0e743b2875f0ec2278c06789e70cc206243564059831601ac0c6895711a2010c18385b50732138426e84e513ba277c4eb81a3019e020c395804500b21a2c3518f8f0d861a444e289cf0fe20cec05782e706be1f1202cc0830e56062c4f180b1032224742d383930b720e740c785d50bea26e4175808f0f2e03242648875039e07340c986270c56276c21681f907da085c02c8036808b062c0c8891d031a255c2dc85af0082011409e89d8810716e41ce80828163062c0c8891d0b720e74221844113c6275c041c5ef0cc101b6021818b031a01ac4ab85450322247418381810b720e7442487410b3a22bc3ec8eaf0f061ecc03689e30cc23ea42f789b913ae08fc175835880db010c0c5818d00d6255c2a28191123a0c1c04485b507320e4c2dc85af0c9a090c03686790d5a1a8c3f885d50c2e18644ec894f0106277405889c505ce24941ac8041027a275a058c18b032224740588041011d02c61c985b90b5e0e7410b84150b96067c1da85fa8107062c0c6895707260e7405886810282271402082170326067c4dc82eb039d01b60c5818d12ae0e4c2d78f4113ce1ab4348869313ba2714173857280d701ac2d7839309be020c0c8818d0086043448c806d132a110c121818b00d6033c3af80c10ada0c1c04481810fe21c7c2a18bdd0c32185c327896f13162f5c260889305de139c21888490e622254371408383220634021810d123201b44ca84430486062c03580cf0ebe03042b68307011216d41cc8181072616bc313874d117622f443881cd0baa03342d987f10a862124273889301061a8a066c3930b5e3bd2041c679116e) (ReplayFast.packedGroup 6 0x34a3a7c13118a21f44348c6010b79163e1d585d3151a00a40538e0108c6119c00085d50c4e15143de8a49139224dc2b6863b037a28d40e080e7101a30dc348858f073918ee35581650d92293452880d706ca0b143a745458a8a312a24bc5bf0e5618ec3fd414d8146004424b814d01c121c62ae84b48f7b1ef4614827b18d121ae0b1823710d3154c25a485783820ad40dc485584b220dc3f4861d140d20760cd8577966a1f320edc5010562087c0ed4381800215dc40e80bd070220da2f5c5bf037a06fc2f586cf0d9a131c1bb862e9073155c2cb4823825a018a2bbc7750f46202c3f483b304b215da40ecc210ebe30923fec2291d051fee0548237155211ba3fcc3130ff2087c15847f9862607dc10582b08fe307ec0fb81bb037e077c77c8e288f071d0c366454598a616fc60e827f0a8a313c400880f10161ee43c582590d121a1c15a87270daa1e0c62a4545983a314c13f85bf0a8a3154393868910fe22043e887b90262096c295830b18791cae054872a8fb309f43af476b97261ee43b547c584520c1a3afc80107e6203c3af880c8f7b09f41418c208f7709f43b5479b98e214fc6268c770dc61e6c206475f8f721d7a3d7c5d918c117767248e130eb6066c1d885dd0d0d1e6e30087650a9e31d462f879984523aca3cbc72704b2215434447838ea21b323bfc50d07c51dde3e787e90ed71d7c0cd476584fa1d941d9880f17261ee40ce8f6b1c811d961f883ed09fa11745b988250c3a39fa067c27d08b6033c4128e491c26067430e83b28ebf070455582588eaf20944178e490e9b1ee47b747498a1a1d1e22e8a1710491cbe1d585d28e570b4c13847078c0a3c7442546bd83c200f234ec5bd0fa21af45b245f58bea11e434e8c5a8deb170474946e38bb231ba36cc0a904e11b063018c8b0a521b02244c5bf091214a475d8f810b1210ca362c60108191b062808c890b7e0fb41f886f707661c84407830506521ee47208c668d7f12ac27a80d88d7b13f429d46b58aa6156c1f6469d88f2134a2cdc59b0ae91a66080803c8d271764619454b88e62c74242854a8d23028c60c468f8022037a33fc42108060faa31dc57b09a1166e2ec8c7d0c6a318413e859a8c6b0ca409e462d8b82382230dcc350a5230ea30cc5d9190518560fe8b288c1b14a45ca89271d7517e630288688bef31240108c2c8beb31740108c368967176425945f384fa2d0a2f8c3270ff912ce62c8021186512c625985a9096117be48883e28bd30cb439145d98c0a0fcc53a45d7857e2b7a2d3c5930b37163c2ccc3b3101e202c5c9878b1f0e06722c7c6150c2206742c786888b27394c2a68a750f162e4c344861d0339164630a8611033a29fc2c7c78b0f9915de1f98c608aeb180c3028c848ae7142c3058e188ae3289440445698a16182c5e8454f8c0631ea2a1cc7b0e4e150a2a5c18f031a03745814549856a1b4a2a2c7510911150e344887f10f622043e8876d1d4e2e4c1d98b2f0c36067229fc48718ad14ee50883ec8a731c3c15a85098e861b4a283c60318d514061088e6289f70c2c2878e6e89ef10241d144e184fa137e185850f1cd5134e0108c348993028405484c1984e121464344898a522e542048a00890f0084618448387d63aec1f884fd1cf510c623c847b185110365e88a7507fb13f41e6c3f107d90e7624282831ca6153453a877517260fc41c5c0bd1e220e0609681fd00c50df6287860317a10dee105822303ed0d8e302862c80ef180403b43618c0e1ad218ac36706290d761b7817e86b7180448040478a9e011a1acc60511490d5e7d081fa86ab10dc7c8433b83aa21aa19bc5cf1bfd0cc61d28eda861f0e947624111888a0442136c0a504d90c3600c8b98861308940dd43079cb206fa175c5c9173d0ba610f885685c700245af40d789ce035a164c5511e8108fe27a8fa2847b173400c84a91dd908de33a8af2843b0f447b441ef80222cc20e8c2f5020d073e7468e9a839b19ac75b41a38cd62f4a0c4c2290c95060e1bc8f208303386c789416f89ee1daa0b5c303174505a61d28efc82cb13b45e34163815238120b0c30309f5057e2b08bb882bb19d450641418ba22b4a09ec6751345015e2af8056826f0fc41f54135837a06fc0e981d1174104ce17f810682630ecc1f883ed1002313a093c3510aba16ca088c5ab0b62111c1e083bf0b9a12ba086c40700ca046c1f640ff86263dda07dc53b0b3e14e206bc2ef0dc1033e13e877708b50336538875b0d1103261ed8038818f1c8438f866b0701030610c8607091102ce2158eba81631d1435c40af8b8e1b942fb408f845206ea045c5c70dca17e2044c5950c69020e0b483e280df142c70f404383160634093804316d101b63018f4480d707f40fc40598f7a011675a830e808716d41cc8191031606040c683930b5e063c0448043008a0444087892d122e01644b287650486110c035806d0c4e01bc06780cd06b616cc3a68969116e22ec4598543066e3cbc438873f0e66073427386790baa1a8c4b3406f80da189c035818d0086011408881910316043c48b805912ca110c3b288c903020e4c2d7806f01063cd443a808f1091020e02180450222043c037806d00d606340c8818b122e01644b2844304861d940c7892d011216d41cc8181072616bc1ce85d501061aac3a885b312d2150c19b86190e82)))) (q (q (ReplayFast.packedGroup 6 0x13a425646f584223e6230dc59f0b52132a2b1c05d00c2158c0a945f58afa2b522f5c61b0bd617d230cc14301b515d63018a70888b1114205456d8b7e0c7413a84c186de07ea259cebb07d615ec2aa8534805300a426084b28a870bf435144c18c3213042e08b770756174c30c84c10b7e150c239846d08de15ec2ba84d109de15b22bac2af05a605741a085748dc706340c8805c8d833cec1584693825a044a2a1c5430dc518ee3c586888a87186426082770c7631dc58985428d1f109c31446438b82001a31dc619098209dc6298b0b0c1a3154066c7270c06033230cc1b70c3118c6182806b033918ae28685ee8c370abc1328f3b03f20d24159461998ee09dc626859118e117d60508f3b055517ae1a48593868207e22bacf3b056512ce01484b30b2615d22f3c7270e19166e27e84cc8b33067431285978eda1f2a2c9c4c10b822ddc2644575805212cc2608c4d18ee1b8c58982770a8718342a78542898302a405182ae896717d425984c10bee15d40a645918b2616442cc45758aea31dc3b28c5e8aeb1704595454b9cda116a2a2c36f0049130625980290c5a0abc62682650002308c13b81f903f607f41a4820b033a0acc3e7838705f20bec3d187d1046a02f41d983b10cfe04b41f883c713d2017a0a6c4d318b500a629f814d005105863dc80f704b905362a584730b7e05840db80a30e7211bc347814d09de15ec1d183ab0982174a27bc85f0c4506de63b847918e105860b08545075606dc2e944c998ee121461144c18012078404d83d7007506de0db862c83b72a340ed859b172106de260854b08e60eac2df8001014e02a43de84c9036e13dc2cf85a909a211a428b85590aaa15d4580806289ef000427b820b0b360e1c2cb41b7898202a426487bd0a962a3405480a700020eac244859b03f207dc5c88305043e076c197825b09ee17ac1a287e90b5216ac0e881b700c601743e883f1108a27a227bc1f909ee141c20580628b3707f4108820b106e0ac415a8225037d13de0fc850700c6114402e44898ffa08a41bd81bf03f60d9c1584431880613da0b0c5450756174c218862d09921ef4260854b08e6058405387f10452087c11284890b2e07e4197838f05b615e22cbc1fd042220dc15882b515a1163e20183eb0896017c5e4806082c316fc24b84690a520582264cc69090a308224bc467098a0fb4204836482c31fc4112821f045200042f582cf056a06dc158825904221fa40fc87d10b76018c02e83f108060ebc32e83c70bfe05844f44431898210c41d585d308e616fc264827102c605b424b856d89d627e22a2cc53090a3072260c431098105e61b381788a0f0d140a944b585862b7a014c79b0dea00a21b2cebb1f022fd2014c53f00521e6a0bcc369037d059612c813181de02ea074c0e90561042e2cf85a1096903d63a8871a81d30b3c0ee81bc81a716040bc40298756174c014810b01a604c43de816508ae0eac2a2858f0c0229d41f883eb163e0fb42be84330a2a05e42d884b5139203a407a8a4681d30eac3de80e90ada28d2074c5bf0756166c0e8861906e203a2098c13106c90e06301859286cb0e042d085a90b7e0d9423684f50dc616fc2388e8b0a56165c0bc850686cb16c42d487bd07560d943de85e708ca13c42798ebb07da0fc440681c1136d179e3de85bf08d214a441c85e7149d0e063de83ab07021b8a30cc7bd08ae029c0bb858f01d31ef40b285450756122430c856d126e03a44e446198f7a0eac52388710c31141e30c87bd0a0e179c56f89cd1272180c0748c3a8c331ef452a85e78f7a2154283cc690a0e164a2cdc46d10d211c21c0c3810adb1ad425a43818b7e11a428a851d0ad9042e01483ab0b7e02a409e8271059621ac1b385b50ff100a601484e909de0e042628c4d0f7a24dc27583ab0ba616fc0858a350b3611bc2f386190d260b0c3d745e788ae14a429588391c02293c4e480e7186e1c9c30d410b805213a42778381098a313427585a90756174c2cd86e30b7e11bc3de8e39139214a42958bc5107229445278ef905b60e3c197815314722604380810b188d166e00086bc870300a42da85bf015204f413882cb06ce1fe2014c3ab092e00a41c0859b0f7a0594268859f0b4616142c184b514a2290c315863114962b0c513459b98a630746258c5117be180413f878b0b7a1a243e88727100231542448c4e870300a41d584970ba6034c1c084d10b0a160c32185e70379163e2ec8c810b36164a1c0c2b50f7a0eac2df84d10b3e168c2bd8583096a3aec23783658f5e102c1c040d38756174c6298c1d189609fc0698131856a15e2069c25915be1fa430186050fa231546278529026100a61d584970ba617540148365189a034c2bcc1e10379151661b84c78c02164a0b2cc890bb2164c3608c7e81a71ef426386ab0b7e38e40b681650d92034c2d58b8f08660fac37140d3875612d44e48937149a294406b857901a50d961d584970ba61754313854506ca380a2b6c5290cfe20e41d18a4f163a1c9c592446386ea05fa1b2c7bd075616fc15a8e3902da1b241b284b508c2157435a871b0f5e15d456f43658d92272449b8a510af218ea014c3ab0ba61754053846708c62a3470080290b1e1d3c3de8a49139224dc1b285eb146a1224073869286cb15b435581650d92293452880d701a70d9444587f301ca) (ReplayFast.packedGroup 6 0x14d41858e530c360e6c71787ab0a7231e2186c5970c450b8623d87571ece13f41f683f10766203c08ecb930e990436244822903ba06ea05fc30b0a1e180c720858f0bcd026e13d803a80cb000404d810d017e017a01dc30b16e100c6000803b0062024403280910b822e94422848b0bda3aec0c781030ded01961f683eb00be108c05f8b8b0bda0c342e940318b8200ec5d2814d189a31dc5898c4118be00a46368b19080e047401883ed021a15f41d1851918f6153c1858e46806302fc0618065006224f208ec4a10e9d0436000809b088e00e201dc14d00020b84053838b0122043423283f1108a17b407c818f023a3aec214842b08620f6401d81c103c2175c6b38cc11bc613e46e245d78bae1fe46e58cc71b721fee23d827b10191fe601683b7197a215440645d79ac235b46518ced1ad6356c13f85d68fe709ec56f45d78c02175a1dbc28308fa0eda3dec27f017504761f3811d00fd119600083ed0236017a1c5c2e1014e313463b8c2318e20e2c01487bc85c305341708c4d18ee2c4c611802918da101c232838b18e10b862df809105c2211405585ed031e122c75d84291f0a10c2245c3e70915119658c840707da15f400084648f970c2c3018e468b1f1ee445144658a2a11942c783a30e9f0f4c49e46f7885210c22f6c0010bd90b86048800107da0b845e645718a1a18141f9857110950ede05d8f63160905360a68043014a02841db86588d3b18142a646598f96167c2d185a1179a2ce4099c091000204ca222c32903f10ede02180a501420edc2e6807a876f010c05280a1015216fc7cd83b680f711142c5817b06d601ec0fd43b7812201f40008445045e044430a842d179a16841db813385c604cc01d4445812201f41178615088a2f3230ac59f0b5610b2021c0a50086165227cc283090a02ec1cecf1b0765099e27c80368087099c214839d00861964054842b0b8e377c6f08601082e1bda1cec42b04ce02a46f080a119821a7403c839d1b8a101c30a439d9bc618041ce46158c2a0fb21cec00107391bde1f88b888c2b10a430a465987da185604880a5015200041f3853505c3156402f42c9890a29d203cc0a5014200042df850106523acc0fc80790e9e017c1f386f70e41099e17082c904cd165675d848b81221f2c2c0807e84cf173468380a50152099c75d83eb0c2a102429a858109160e7e0108d7e84cf17342e38dc7014a351c2df84170856010c6e48dcf0c0e193c74c8e5300ee16545ad82190c663ce40fd87430e8a12dc13386d31b990b2616483eb08123aec05280a9073e148c3e5439f8a6a16041cf461587d61fcc75d42c985c2171c20b842b0592180c05280a10c2a1034729847b16b6327c64984bd1e71185605080a50c2a180c05280a10b7e103474c8e5308f616545ad8c9f198a33247788f390c9e086425b863303f61d0c13386d28c2b330c6a68de908f614f6287860717a10b26170842b0852108c2e685c70cf2029405080a900860b246f74043814a0284000850106523acc0fc80790e9e017c20483e700863d82164c659082e2efc5e18d19199637d423d86010c9e0b241f683f10766201c40485950eda3bc430a862285930f9c29a853d0b521ad430d85590aae0f6c5538ac713522b3c550843b097612e457682c88bb7176c311424b8b8e1d441258f5885c31a7405085bf05c21fe47cd88450ff210ac20b88691bd61fec6f848698716330c3fd8cc4908b101c2e9438b88fa0fb427e845d104a1e7c724800105060e2a170c69d014217244228dcb1a0e32f44348dc9085600841708d7e90d311f41418bdf0c021dd444380ed017521160508855108a120a42ac47908f6331a422c0a1085621146638cc508f21b12422c42b08f6103441c86011be120e614185a68ff726fc03b47f99632174a3f9c523014a1fca34ec0a90d3a359a3f9c3291d6608ac0fc817b00aa01fa34ec69d0b9a358c0508ca308f6120c21586c51ad51f2e0488e1100fe1e6e1ba817a8e5f11ec241469d814235b4651869d0e5e358c58c840708560fb46b584fd0c022d9234ec0a1194611f42e48d63090610ac29fcd6b0c021a72260c22f1c2105360548c71098205342e68c6c829b053405280a118ee308c620853f18dd17de23e88868a7f11f4286860517a113060548c71029a0284611870718dd05360a685cd0a7e31b40548c710142308c23d840d0a9e1804137ceb304cb08a463a414d814200a40528001029a31b4203806100c61bd43cd414d815202840a68029000231b458c840702220fb42be843304ca0b2c7014265815202840148c6d16320004088840707da15f42198fa5091205360a680a1005202940008265071e1f2a132c6f50981053605480a1005217dc00085bf03fa31b458c840702220fb42be8433029a09dc13281fb0c82271c2a78f2c829b1bd405080a5005231b420383ed163213043a78065072e172422586610afa10cc27e814d060a0ca40f886450e86153c72987ab0e1e31ea0a6c4fd07320e5c05080a90b7e09bc17a82f313d20f4c1d18519029a153c2438c5d16ca307a260c029014a028400084c10f97158c3cd80630f7b101c63644c18e9e0acc3de80650322093c26047bd805231b23d7c6e7034513062df87af05621304137474f82a6016c3a747af863a0ac23cdc15300a61d3e2ac83ec89f3041c27c803a8e03)) (q (ReplayFast.packedGroup 6 0x187441d4969839211e4435896512cf32fc04f8d4892cb1f4472d896387660ff422e411b82362576010895c92c300040868a7710ed25766c6892d891609e600e8c6e8237046c13c89198bc221260108d5a8bc3122c00e8c4c879b180420b8433171215f41e64279909209e22cac3f11ea50eb62398f6510be1d64724864f06b617840cd83ad0daa09dc2ca861e912b16340bd48498212007423b45958e4a1aa203bc41700ed11de01085b90912044c7ae8d931c0e1e1c42482191de2105c1f5859507e211dc5fb484983ee252c0fe8bf707fe3d4a2dcc3ab091603240148c7517c6167630083ff08ef081456043e59bb2171c6ea43c99ad2171c6b64279803a00840ffc1ff091609e21cdcde90b8e37c215ec02103fd09e663b85c718e5044e215811283ff36542e38d908193043443b85b901922eda08dc95d023607fc04f82038042007448c41ff80420074496411b82360726697809f1945046e08d8b6716d6048427e839b1a9e18043278f6517be10343ac8b5b08ea11dc22f84bd097607fc1fc83ad10920d6c2ef8895039107fe7b28e130c0215345b58b6715820ebc0fe820303fe0f2423281f90b3a09e418283e5057a38ba1cdcb690042043469a412196d23aec1f6841707e2008469a810d0736353a08dc09f0002258c08d812107e20ffc5f3805f003a02440144121813e258c2978ccb0c0604844b08cc500d62b024b1c09f1d760fb420b83f112c20e6c6624961813e2ccc086895f804232a24aec9590b8e35442e3895b813e331a4accd4d013e330a4abcd01014232424a6c605129925562d485b108162f324a9c50d0c0a388a4a8ccef015233a24a7c47d08b925361f987ec9297024449fce1100fa07ec2c588b8917b35142e38d42916722cc2e388bc927b094454e4939864a07ea49bc5bf140105661178158926b1814447c54d15be2e4c4474933815a02aa438c8710a9905660fd8085060a0562498c9310146027c69c4931995a029c64e492f8c023672496ccab09163092492ce790cb50436086887680f701ec32c40b7830a061c05b40d781ae2df407e4923992e027c67047779cb61dda3afc48504fe1d7a3f6c50d0fda248623c8b3c923f0ffc1cec39d1cb9169e13f85a68dbf1e3c3e741c983921b7a447c88f101124761ff87ea8233083c08c8f0a923712142ec49199886122c69b48f391e6013a48bc2051e5124062c5817a91eb309c2458cac91a30fc45ca48cb8146027c622848b1a71232660d848b193922fe1ff8205009d17b643f87cf0bd922f6634848b1af922ee698848b187d22ce4598c6491730dac0bd48b7840a3c42459c48b1af522c63cf87e0915f0ffc53a48ad825e26020a7c14f068a22961a781f880ef086403b48a39df2225e17b82d68ee7180c3b985e6834b00dc0d2803c8ebb3e2c117842b0eb919861288660912708a40fb81a10375222e3a88229109921ee12a8109015500ee11481f703f606fc0dd836700750eee27e83bb07d921de11487fd03ee06ec126821690eb0b4c0de46fb822a1e943f44507856a3a6a032c40300ca0faa204c20f014610240538f0b0a0e024437d487197262022435c27d0ff121a624288388b4f12142d3484588ca15321c0c48505060e02406c52f1d75202613d819a819f09ec06748078e4a1662064c5c7000204340c781910b6a03223fcc7cf0fd23db23f8c11d0a991ebe2978ebb092f16fc29784968813000420483ed0ab2018a21ac4fd086a1a223a7c42b1f1608bc75d87170c951d3630086031ba11cce30185bc8def336c0528d008bdb11f47c445d784f61dda2cbc7e90f9e3dba2c8c2bf04b9065e0fe81968227044c75d454984521fc229cc2d310f11426048805c89f3079c14d81a681f30b3c0df403981f2021c01c449795ba0cb43208722891738541138e550fb511965c987b91ed90e2e23c827d0b21092e23c848282273e2c117811f0109033e3008bdf14e238b47248f6c80770b3c714403188f2033a014c14d189a317c0188c710226101c636802907e2171c63980a3184609ec61880a718822c4c2df803b18f614a475d8417073631d4213848b0862210424782c308d2125c63c4113829a317c626803118e2028c611827b014e31045ca803b18f500c60a68c5f189a170401885c70b9a31cc63682e118462e946208c3102260fc41258ebb082e0e2c1cd8c7508ca122e0fe81f7045212260108c5688cb2c4c75d85c718e60fc420b839b18ea109c2188103094617346368409000214047af837b05620a7c06e8053007200dc1e381c114c90f9e2de8e0714e21f443b68e490bb60eba1cdc60117110e2e2df8c7b0a9e0c2c2878e53073638bc5ad87ab18f20ad422f870f096e1422125c5c70b9a31b41f8840305c2308c61885c1174a31cc33c8b1316222c5427e83e7090611d423b838b0dfa148c218824b18ea18043278f531eca2f7c1018e1310be2d6c1d7861f08be2e241e487330ade2bb2125c24b08ca31e422f82c3104e220c01086b918ae1d0c0c4438b89fa310422b85bf18f6153c1c584b3061615fc1cd8e2f0a9231e2089c3eb07da15f427e8c5f0b9a31b41708c23186217045d28c4116260194219838b0a320e8c251810308ca117c4148825105e1edc72487b91eda09dc06e812d0042044c62b83051c65119625b84bd0f5e31e21c5c4fd1882115c2df8c7b0a9e) (q (ReplayFast.packedGroup 6 0x9fc48f8bf68f771b7c0868d5a8dbf1bec05486590f761b7c44985cf0c3a121400e87f70c023d942a6879f01d31ee407447f7891631d23ddc6fb0146007446546df821a178232dc01d18e1132614184850739043608680a911910e761fa839c821b04344bc44c797261ee43dd418d890a3972090c6090a990436090801d005200840c68881101e131c245810c898f363c05188cb090a3d2440083b31b3223444b9410d84fa19e40c98c5718e22c4c08680a318ea13242634121804204846ba86598916007462f44779b72171c6da412180420482154c605125d099e79d82a883ff0fc441141219192028c0908477003a07fa127c2051c1a1b7c0ce41ff87e60f740848193075607fc46585d50fee315c1278221045e196c6c9864f0bb6105c32c840f17ee053c09789a0849f00040fb8e831296085c1cb824d049e099a3fbc1930756032424588bb18e911de0c987f7003a042423b8972919732a42458c229193008437d45db8c9e18141f983b907c2086440b81f703fa176a45dc193075617542e9860507e615341f384650bb206541d646fb80521bec6c74873883a378237dc0290a73007437d4121804204821e5c3cb08fe0ec2090c029024214e449888bb10e634c245dc029014e35e4439c6050fe114e609088731196028c464801d0a7222ea464c01d1191232e01480ab003a232a447c27b111d21ce09080a7013e007401488f50a72122c631453984f624d2090c1210a72029c69a45398052363a090c1210b8e354401485c7014e378a090c53910e6048244dc27b113504860c980291a82352c6a48121014614a464f8d5504f6180c44748f387e2063a439c029003a21ca44dc601111d21ce05386fb891631c22f4c2b5108114e66a68029014e377a07bc0f704b103ce07986fb04b9125e3d18e5b017603b6076845a873318241c9c41d1c4d0aae30485bc831f14bc1f64043843e010a0c6c27d08c903ae2878bd081d309fc05d80eb04b101de0c78393031a0e6415580dc80633bdc29785e8805301dc01886010c0a00a44b48dd680ef21cc0188605005201dc23d801d01d100c603b8707092e00c4014807708f62d4c6ed85390f2d125e03b847b005200740748031806200a46d840e9814a35240a68d65180e01e610288b280870894074402980ee11ec01884571136120c00e86030c0200a42e7804318ea36dc6fa88f3088a01e44ae40438052180c0568113092e153c0528445188207f410788b317c500a63018601005231d46db8df511e6010c222895d92ba3032014c603015a044c24b854f005202942228be3188225760fe88b291e736dc0528d4e892f02ac24b8dbc91670ffc09788f307651a6e34d871c913701dc2dcc47b0819076e23d896510fe3d2203bc031057a16e42e7897b129a21cc0508cbf03b600c415e85b90b9e25ec4a68873014232fc2e58cc308f200746118113198a2f441be84fd19963aec03b8eb28fb31c9444d45db9c260ebc42f8e490bb504ce4aa81328b7316e44b087d8857b0af46a080a1193d16e645985b8917b00846ba48b3814221ce01889788fdb18041d6840c8b7332fc2dc87d883b718040ed45b992be328c1d585d50ba619e400e85b88fb300c43ec860507e621cc050809f003a22f43f68021116522f657d88bc90e71f641f9860500620af44ae87ed193d1f6601888730fb20ffc4c08cb517ce260e00e814c92f736e40508cc68fb300c43ec860112f62606050897892f732fc0edccc50226076a3ecc0310fb2028457d8db892f300740108c5f091635d23ecc2bd0b7e32d464f8855197e0ecc4b2880b10ca2d6c22e821509fa332c22283290fb121ce33c85c712ba02846da42bd813e029465a403180621c1c15e47d98e4207f443942bd806218141f982bd12f200844bb809f12da1fb469a897b09161f64620496d8b9e25b46ca497b9a6a224c6a749778c0a32a4449897692f3173c2e58cc31bd6027c3f68d4c8fb318143ec42bd857a00c44b0c02112c2027c4bd801d12f125ee1f986050916218469a497987e618144308c4092c30fcc30283dd075632a44b089778916331461187d9883a2e2215ec7d900620fcc30282bd08f21fb440081c90fa221aa4aeccc70b8e330a3ecc03103620fcc30287f708f21fb43ec81c88fef00740ff4165907a0ecc40787a70f7205923e0c4bd05861fdc3e04031806225724b9cc6f091636324b4c8930f2f00846c643fd82b60ff229fc6d7097a20821feced908b9076e00e8c22823718041fe403183b614fc01885cb023611e42418417004236446c98f5d07fb2e241fe8bd08a93008469a453f83b6044c244c01d09110fe600e8c4083b700c4449848b0062172c08d84790906007463a81db18e500c608d803112d214fc1fc8d648a7f0b8422b8255015a02ac13f83ab0cf2174c23c853f16f215243d78d5b1ae20afc3cb403182360eac33c85d30062246208dc973023525d60108da692e7173c4b6896f804236524b6c5cf0c3b122c25dc01d18ed046e08d861d1aca046c30e83f984f6115c12a80ad0156042423d85970eae1e8c3e8845b017a02ec1d984b9097603bc1fc804790822eac023461d85c22124170872f08f6122c1d583c9019235ac0edc601079a2f4427e8f80806311e4018827d097a137c43587d112ca0ecc1ff8ba91bb6301c6ee846503b622046c68a7f057e) (ReplayFast.packedGroup 6 0xaf431f80a10052184442a463f8aae02841be8cca8c2319a425f45578aae1ebc2ab847b06fa34622bec23b17d5155e397847b08ae133c05284bd107a0fc41f6857d0a6a1ad42ab8acb107a18442dc42c7858e18fc05089df8042324a31fc2c7014232a2163c2c70c7e11ec010880b9a3215a4686463f9b2e0b1c23d880b097a116c5ad863e901733fc2b48cf68c7f36646c6860f8c16394a163c029000a1714135860f058e26547c589de858f183c01480050b8a09a43978457099e02944ef842b084e0b1c411460f9b2e0294405872f08ae00a400285c504d607ec05083ab0cd212c423d84cf0c1e18fc4ef460f8c1e33641be8cfe858f11ec22b82c7097a20f453783f10d6a14d41f6460f897a221c3078ac693bf277c4f085b893c737cc3038dfa93c3008468c86071a25277e23d80a510160fc41f684fd1ece2d6c6cb89df19fa3d2c67f49df897a221c4eecd930c0e3662405c47b107a0ecc4058b5b13ba12f466c821519fd27766d582151a7900c60188adc93b712f405849d98042367a4ebc7450e1126de4db860b1ab1275623d882f101e15341efcf6707be0eca4e9c60716a5268e30489a2939f121445649cd890a22324e5c3790d1927263e98a80938b14343048bd08a9712f423c854b11f9270e16184bd09f5270616184bd148102c630380b0932f2d4c16184bd132d26fe76b8e7293770a8435982b09347143432a45b580022aea2d7c663134501de2da85af095601da4dcc15b0229267600082e9054204d4359899c81e309740788114936f18243038d56936b181c72349b384fa268241ac8350985138623c84e09363119441749af84f611ec26f49ad8a1a367a30fc27f09bd0c36186819887cf0f9c30f49ab814a33624d4c47b16a5269e3008dfc934b11ec4b149a38dca2584350855d095915de2bb880893431dac2a6499f8c022d4a4cec2d50561266600f8c3a932f2b7c4108473109d2656010801f1871264e3928b6e93232434353480784ee201a4c7ccf10142323a4c6cccd014236fa4c5cb8704762fe2448c3ff158114ee3008890866b180423d870714e22f445a98e1309fa14ec19a49878a5e12f41f683f110792616672809f1935213e36a884e93030b0c4094979897a0b0c058ce530f5a02c23e0c4790f810a8610682a0905700a4000882a92ef12f42a58a9a92e7000401486c19c361b02465c47b11952246327889092db212c2858f7a92d3198c4b042ab9c4a0aaa415c91f105622ca4b0c6e50d49257600f8c329297180c68f49359a0a028464a492f8cc60a9c3728e9491eb083c0d748d18dca1b2a465c27f02c9232628883e2824f1a9409386a08e6b1a943508735095922ee19181f290df001436346c1882621bc0ea833d037a06b4122836f0d81224e13f8ed290d728c40eb8f0c90733cec01247f9857e204a3f6c37305ad1dee7018229056a1dea3ddc56108291b8e00f8c348a0f08ec10786e289a7141c12e43e78e4a283a1e6c6a70d3e0bf455a4137803e134a08dc66d0b89032639282770d4d01ee0fe81f280cb00142e24029805201ec0ff8c930142340c04f8cdd023633b40328d110b8e345423c894d0f7621aa032c02902360eac2ea85d30cf21fe468680c900521fe468683ab023617542e98ced00f607fc64980a11a06344c30087ed081215340e38beb08ca33d4032819509160f9c1e681368ff300a403d81ff1926027c125c5f919b9046e014807b03fe324c04f8cdd0b9e34544a68d0d08f2172c688824b082e046c6898893117507fe68780a3192501ee014807b03fe1ebe0528cdc83ff07fc0148d031a22172c3d78cec83ff07fc01487af1a051eee4b28d0c8f5f09ec014807b0d8a1fe417087d110963432177c01f188107fe0148d0319da00a403d85cf1a2a0bbc689827f0d8a337423d81ff17d60ffc1d987070fa234342de87af0c063462362ccdd014e343a03dc02900f602a4687847b0d8a34442e585c719da20e468a46c5875617543dd85d30cf201ec01480a91a1e11ec3a48d0d0d8a344c064c0c91177044c67a8823803e30c23ddc02900f6173c68a80a91a1e11ec3dd81f91e1607f44598bea8f770c141948d190a1e1c9c3018ea880f700a403d8d028df7007c62f43c98792173c2e58dea8dbf09fc6b645db8fc21d6c44645a7803e31da03dc02900f634442e585c719da169c68a407b80f6175401483ab0bb633b42e986790df633d406486de8df7007c61881130dbf033c68945db8052173c68a848504fe247c0ff8bea80f700a468683ab0dbe34542e78ced00f633d4064848b1a2630c420e85da80f700a468686df1a2a173c6768109015a0eac0e3801f101230c43e7878f1c1a01ec5f543cb83fa2d5a19accdf014a3412177c27f090a18047b28e350f3e384c3ad80bd01760f2c1d986870d120cd42a882ef07fe03f4504813e83ff00041078f0b060a096c3f487a30fa202f40ff83b28dbf09fc242860507e61b7c4008e17101e043c75c440987fe08141f3410d841a398a014c02900421bec05489788053102408685cb00520fcc3dd8823004225dc05186fa8f77102408680210f7625b2411c9b31bbd043608689188813008420447f786820ab2074c7a301d11eee2428801101e1e9c07446df890a09fc502880088131eec36f86fb003a173c05180a9014e365462b8ca91b1a35d469a84850812)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1804382c665132d175e22b810904aa02ac00085d70d6625dc00e830503f604e410f8225162626ec62646b3977635bc35982e91daa197619289ba8baf364c4cf8d9680ef008401d8029000a064c32e85d71df601da2eecc570bf2044c6c6407788f2115c084825501560eac03b8d95039e00740db45d78052001401d8ecd0042177477d85d68cbb00ec01480051df6131c32e802108ae1e7c23c8d951bee37c425e82c3134600746ec81b7044e04e40fb830503fa2a6c4fe87e30fd21f8427e88830fa239241f686b703320fc459b465d804200ec01480051d9a1c1432e879f804217742eb4705800a00a477d803a8cbb11e422b8d951bd600741fd81b68bbb152c13e8465105e27ac4908dda8baf36546fb8977003a0c1409c8c768a0b18046f944c7807612e601480eb800a3b3201dc03b1a3200ec0758d71004225cc6cc40eb807603ac6aa809f13aa332a098ca71110e2b7c3cf8130858f2fcc04f8be6830f06140c380b8807700ec263896d1a1a180c2dc404785aa08c40df403b808e00ec1638d610052000401086c11ae90c565ff81db8c0622ba023c0210076131c23d82c71aea011c6dd870513a636da023c47b005200141de8db90506011c6da85dd104a3d9c28581db1b61011e00e83fb18bd00ee26380ad08ae0b1c055847b0052000401d8021008e03bc25c850510ba0c5416184bd16a6197422d431597760ba476a81d5067a0c540f881b88a0b001401482c708ae19dc2e244b99ade1c1416184bd016235aa08cc2c313b503be0778f511b2d011e13d846508f620bc4f58f6708b6142c25e8dda8077131c16380eb005200140108047077a00840568457015600a40008119119603bc3608b79097200ec6b544b988f6181c2dc8bd10a16359208cc029000226446ca40ef87e2356c08c83ff17ed011e23d827b02ca209c3b585d7105e203c4f587a31ece116c1d880bd0176142c28284b9087603bc023482784f611ec232882f13d63d9c2858d8c86130c24158470593e2380c11481fb03760c8c436465d904e20bc44187b90d721c1454d45b5944216d44ac425384a61972263c0eb14320af426381c901d628a44b98a20945303ac513c02114333374507c09f19251dee23c8764898f03ac0108a210c0603ac3bd80eb098d1dee51282c3097a02c43bd8a26898f00a400283bd12b611e42638a0f1431289e6a7809f198928966a9809f1991256e4ad8d50943320bc22e850b12cd284600f8c7a941f11e426389ea941b322c3048c849417180460a49eb901e20bc4b149e3804234624cec109133927561638dbd04f61194417880f13aa27aa075c0eb13c634624f5c9a51bb9278e07582c7021200846cc899d803a264e4fa8c7a93231b046b6493380423452497c9930b23198c372869e81d7042416380eb13e216446ba88918042340a2c8c029000a22442c8457d969a15f467648918616143c23c821510523a9c2f3c6030bcd16462c883bd13f11646185850f13c627f467a83ad8c06399a075c9330a1e0b1c0148603075a03ac65a8d611b6e340c32a8dbb0b2236d47b2864f10be2e5c5e88db908e614cc153866303fa26422c8cd030caa36ec0148b9717a224bc6dc40eb875a24cc16380eb0616180c287810908ae02ac508859111222672064ce2d0f56032412d4891805200141de8d6f177637cc299823b03fa2244608499d8a1e0c2c508802906fa11e44ce45918a1e0c2c508860300522e5c5e88e5308e638b43d5825b0b221c3413b87250d4e198c4f1c8571a2d26766b68bb7133a37da42bc0211b2d1fe61be84790ff23652075c30b075a143c1638029000a284442b80eb077a35bc2da8dec81d70eb43018029000203ac23c8d6d1bd62edc4354857941a0df423c89f8875b180c28782c7005200141d68d030caa36ec5cb83bd1b710eb63018a0b13c6143c1858a11005200144f583bd1be6283c1138bd11c5e215c1d649e389c2143c4f18bd093d7138418586030a1e00a44f58bd11ca6153423989e30f56119433180c981921c3250bc5f91a19282e163850f061628440848029000a282c50683bd13ea283a508c78113fa344a507c9fb1a2d283600289eb0dba34443fc8d909417138408482c71a2a1fe46ca89f5097527c670187fd045227c40fd4a0787ea387a4fac2271d0627d24f1c30b08ae281c4f14a098fb6286c77c886c940f37c468a86070c6e38bc5868d94940b317c00e8d0293ff27ec4fec2c31e9d27ee00e8c7893f325bc68a49eb8a1e0c2c4f58d1713ef1e0468949f582721f6c4f8c367065d27ae185850f0042365c3c08d928b2325ec6ca85911a2927a60108d9093cf31344f2c01d19d9278e0db89c5803a34524dbc01d1a2124ce163810908ae24ca4c6c66f097d184623d87491a190b1e00280291d420b1a2abc0211b310b1e2ab82c701423322163c029058e09a42ab8611014a354c23d8df3138a376a308c557014233242ab8029058e09a44f185b88aaf155c01482c704d2095430882bd101612f40508255131a333c4d18cd4931b3ce45c0860b0c0e2632405c0a119251846052855700520b1c134847b0c221ebc6a489b716a518462ab8611058d09a60028e0304d21712308c47b101618424f0c50f1bb9202e25e8887003a18fc5e08c7b1bba073c4d18df48c7f182c3038ba918de073c6eb461188f6202a2abc2550aae) (ReplayFast.packedGroup 6 0x25bc29ec5c70a1a14f423980211b320c2c30585d68a7b073c2ab44df89c2155a1cdc1eb001a06b2078c0f107362ea426f8a8d04f2011e50d8227008e390a26fc0f107361e5a1fec66b0ea2068c1178f8b0c961b3430d811703ee0c9472285fc87370e9c36381610b960e6c1fe84790c390ff61cd861d0eca17821cdc3fd12de1d944244161874e3b32078c0f10042177c6cc40f181e2171c2e585bf0616143c12a8637073618bc79c82bf096e09743f286031d4e1c3c3a186d311461b2a078c0f10a7a05840eb41cf8dca198c185850f042a137c414882f04ee3a9c3dc803b04ba1c9415a87830e150586331810908ae03ec185850f175216e40b084730bae17140e78e310c7e134e0ad88d682c30c2c10a8161105e31bc3dc84d28b731b94331830b04aa363415f84fb04ba12dc3f486cf0d96396c3a9821505ae11cc178896083af0c2c6ec85b908f2085426f882f04ee09fc3dc8cbf04ba019c15f81d71b1914f61d383bd0ff2060431b43fd88f225ba1cdc829105e3a9c3dc825d057e179c6ca40f1873603c42e385cb1bf20e2c6b8439b81e214f42e385d507fa197423c839a87fb0c2c1fe8479100a369a29ec0f10b8e172c29e85b99aca13846ec453d8b8e00c429e85b90af918de084825513ea12ec23c84e102c23132317cd5b09c23652078c0f11bea03c431b8dd70cba11e4317465d861608540b0882f18ea1ee4586825c8c6f0c2c28783fd08e611e44ba86030bad18be3088df087fb0c2c10a882f0f72097415f8d9282c30c2c28783fc81e303c423c81611bba37e4308c663097d0586078847908e6143c185860702c237642ebc66312c2164413b872504b6163e2c7870c8afb0e9c00341618afa058425b830b0a1e11e423985d7003a181c4978c768baf0e9c2398031008e001c2dc86630dca25842c886cb069a18bc2cf85b28b7311e423d800b198d15f618586070c6e11cc12a8161096e15f433186e512c21b3c36582f10fd915f623c8d9482c3181c3b840f182c214f46ee8557021209542eb89f5003a2e4c3dc8f6f18aa2c941838a8d01e105862dc857d02c2177a2f6c1811ae1177e12a899c82c30c2c10a8161105d15f62be853d13b115f629e83a700621b742be8e85199515f64f587b90af916e65ed845a8afb36646b885f31bf103c65528ed480ab0c2c078403b8cc63d1a018c0550062286401d87071a1900ee018805500760c22209c9ab19e10c263d78d02807715f40188029000200ec3608cf4807700c42be830900760eac2dc86011a26104c411457d861200c41708cec861300c450c805580aa00c4308857d00ab01544b9803b005200147618031061216d401d847b12ca00140148d610bda3bec6dc457d861200c42fc893480ab0c2401885b50c2200c418485b508f600a402a8193105615f202ac005005200ec7618031061216d42dc86011aea36dc00f805518bd175e417880f134916d64058d02898f09ec28684b98eee3d9a1fcc7750f461f341fc44979c2a073a209c42b045e0fac75d808103ee146422887b080ab08bc21581f707d6020402a8bbc83bf38541138139143607dc19281df1c510f9e417880f067b11e44b143098062285c0148031067a33b401d80050612344c1f38cf5045228c442681fb0e2a17121f3c0310612344c00f811318610c26014803100760014300840d08f20c2219ec031007600a4002833d1a1a0c2413e89b112410cf601d8031005200143bd83099df6345215ec4131c36075419e8209061104c65a9807681df177c6da40779aa602946dd403180ee00c407781310e0e0af20e4c5d71ae904c66a480a51b6103be018845704aa04c426383e7015a11ec05581c9004203bc24b84bd058620fc22d882f0f72096413b86051aca1cec6ec44978c0a376a0e4c3e70392165a1fcc7e91edd0f9e098803100ee18144b341659ade22146b6413182ca00c40988021066a1c1c4b98d64866b1c1c6c6413182ca11ec13d8130839311ec13d849682cb01dc2638a25007600a40b281c90b6a1c144ad416580ee289401d80290e0a0f9a018c077007600c415e872f097205940528d53066a353c21583f8866b0cd415e45df814a35322ebc0a51a69059603b82bd007635044c38dba806300ec22b825502ca175c056872f015614bc1f683f1119620f425e84b91bee199401845d780ee00ec014800503923b342da87e712b516d603b8a2504aa00a43e080210b69059601d8029000a3bec0b2803b005203ac1f3416584aa00ec22b80ad08f609ec05588f302c90f9e03b8a250a96256a134c64f07ce177a03bc077004200ec01485d70cba09a41148b8d1c0607ec0dd832505e6390a32ec03b1aea0ca47c585dd803a315a2ebc077007600a400285d708f611e477d897a8baf177425e85d700ee00ec01480050fd60fc400e85c51d8636dc62f89a3027236c438c83ec8bbb175c2638077007636ec194813913f5175e2638077004235d46cb8d930142268c6548d8d1eba16e2283cab10d6d06de23986a680ef115c08482550156008401d8029000a000403b84c70bae141c23c81b7003a1772283c03b0052000428382290d6607ec18289768a0f00a40008d5b1b2e141c25e891d17ed175e0108457021209540558077098e00ec01480050002175c23c879f036f007477d8d6d176e06dc174865d02711e7e6c98d971b2a)) (q (ReplayFast.packedGroup 6 0x62c2ee436583160d922a2c18b0a8918be0c5862e8d5b062c35640e5831603923e2c18b0f8908ee0c5823a8087062c021460d83161832218c18b086124b60c58f8c826b062c09a40ff831603fa136c18b04d9084e0c58212924f062c5ea491d83163b52480c18b1e6d23ce0c58f7691a7062c493486183163b1a408c18b1c510cc60c58330861f062c18747c383163ba2183c18b060d1af60c58810804b062c01242418316090208bc18b022d17be0c58afc8787062c3e143a383160e8a158c18b0561092623c85ee847f15e435e82f5047d027604e83c30491209e304886083230e942e683bc831706445a6818b003a209c7078b129197142c1f148a58a163d32451c675093a0a64353489984ee39fc40b4885801615f2441c0a31e3121b63d28e7290d70e9c743485d8c0a18aa42cc0a10af9209e4138b82903b09f440e48578c0a1f72424c673065209d241fc32902b905061f88140907b11ec03c457784f615da415c3050bcd09a63008268904f00845a64823800617123bccf11090a1de2253c2c1107503d633580f48943128425383a28737172c1cd480b8cd2288a257c55b095d20160e981bc8bfb17242fe44f389e62162356c0170b961ab23fcc3f51c2d1ab60338e29035d1a362d286ad0a2e1574395468b8d162ad4279846c837f06f412381be85db1a341768585046d1fb617d86b68f2713bc27a846c81a313d4068454389da150a0d0c19f03421a9a18bc317179d1d063a08d4913c2374a3a0c7411bce14446a547418a1a142c6aa45138e821e4c28947eb848e00da3f2c8d3000d05561a780510fca16ac0aa47e580a20f0a124c24903ed1f8e7bb822705ae0b7c07f80a105223baa09cc7e30272011c19382da8fc70b5c16f83270fde3bac01281f88f8308240f181aa8f430c8c0fd43378ed21e8214bc669052e0cda0abc34b02ad125624a865c8f6311f470e8e5c8a8b0bc422285451d65187e23e861e85170b3414582708f3f036406f855f02a91e5e334827281a3034408347779c4211720b2c22d02c91dc673c86448ecb0c7411281fa8e8f006c782473b9b020ffc5fc472d8e5a369469c85111b351cb6396850f0a1634da396c9ad1a7d1cae33a80a908dd18de35a86368e1f2294091470b8e16360c6c3847d194d1c2e3858a6d19591c2e242847b1b4514d639685348e0b08340fc46d980fa240404046b78cea1b622b2c56502a91ace2b285ac82a7157c0a9465f863a0ca43144337866e09ca32ec66708dd18fe333849908d918de27483648c5f154c274857b074516462c88eec8bdb216435245e187ea0f8a2efc3051d1117767c08f0f1d75175e3028e528b731f2475f877e8b230f14738846e8aaf070440e454b85fa17f229ec1230b0204a227dc407078113e62e3820689c30a9c4f744838856120a26fc3a71cd1114e1d38ec286770e5c19d403b8b8e00ea1fec5c70b210a8600b82a087f70ea473443f9802e13e21e4c66d0e550df6004889884cb18144cd425190fe3e22111c1430245078657c83a083bf197c322416584460ac207bc47b06f901562fc80f700aa24b207cc3f5182503de02a85f90f2d03ce20a83e880ab00740b2805501f203dc1d38255141203cc62687e718f503de07c8165006203dc2be40f982ca015412a8a0901f1059602a8165003a011c1d380310f2a31320b2c055008e03e61d38031003a001c004800b17c605946114047844e385407c804683af1804606405580aa00846ad81cf874e00c43ca4055804201546c881d70bba0e9c018874f1eba073a0ebc3a70062155c4d780211e3232a20e7c409030338245fb417d845e10ac0fb864707d6094453c416588f609ec1fc8e5c81e7143c18589fe81e3114c52d40e58b9621aa062c3a70d8d01560628055003a039412a8109097a0b0c27d80f101e6077c63789a303c209940dd40f387f631ea078c3a70d8e264a072c01d01e611e42a58977060a04e40c08c4c80ab031402a801d07f631e2062c055018a03c425e82c309f60084161825505ba115c26784bd11e21b1c6cc40c592de11e402a80c510ae25dc00e83050042363462b89a31f16364a062c0c500aa25bc22b84cf08f2095416e8109075603c425e82c312ee1fac537830507e21ad41f684ab0a4613d40be893b01ca2742078c05510ad03160628055039e253407840c5818a0e9c02a803102c9073e6fb89c31bf1059600380f7801a002c0b28ca281e3075c6ee40c58aae13844fc4055818a015433580f10b8e14343028a330e8e206c2398e2d16b625843e4827701ed031606280f1129a0074079c1e1143631da062c0f1018a007401086e50b8e03cc6ad8c5703d600340d68a1d0bfa09dc15383d91952041c23d839d006e02445fb40f3818a1b942e380550cd603c41ee84570042007462b874908e611ec4b08591195209dc152829f0e4a0fcc5c183fd05523ddc0fb81fd0b310316078894d12dd015607880c50a7a14342ea8055079203cc33181cf08e611ec4b084df1ae20a9c66544df8c16137a0e7c1cf0bd901562868921105220bc3db87b900aa17b229ec50d0a7a25bc4908829105e00843db87b900aa366226fc5c70616175a062c0f10a1a137c4a680f30cc6171c084825513ea16e423989610b220d3400e8b13008603122dcc5c704aa073c4ce40f39bf20c2c0f081bd056a03cc27d44df89be) (q (ReplayFast.packedGroup 6 0x1c9439380f51b310e7e160881c80530e7c5368029150300746834a7f8a1a0e6253bc1c701d90e7e0148d070052122c1cf4a6d805231b2532c1fd0b290ede3b5876e81db2c143e78e5b08fa03b41db4a63804232423bbc7770179295e0488a2d09c70dac03e42cf87e218aa09ac2cf0269037606f80dd013e138a52ac397071e085c528c7dd03f126ee28a83a282f305e413a469583f614044794287853e0a1a2a1c6950a85034600780d092eb0e244dd45ed874e25d2251c4a30bd916be2e385ae8adf19e42b74a4f8c0a2d1a526c66d0d9d26b610689ac949311f42ed406f8c1601ba3f1c36f0fc5275e30389d6908f11f442343218ce60c824cbc0a7132d159625485648a33148c28c49ef813e27ba515c011145526ae0528f1e91a3198c4684771801e26aa391c6710e451c3e052870e85170284145421f843e1dc227dc01509f5285e00687c08e0b0c4c38246c1801a1b024b4c5c712d1272e1a38a168e97029c3a5458d8b1a272a39ac6650e6909463e78250948f1b9433185c70d3e0d344b449d58d9e161436645fd874a39da129c00d0af902be1e089d5015e1b942d182530bf918be504862e823f08bc04240d3813e3aec2c080d3023e05ec11581fa8b0f1b4c366861b1412161c27683a29447160c2c2864a8adf288c23e84851b5d035e15f82c101ad00b636f8db9005a358221bc56f086d20d60e38d1087df33d46cb84bd1b1d011602283ee8dbf1b7c13d827d198d1b7e36f8ca2886f136421b873f906a1cfa521c52707452906390857f0e3928ee1b4802493b70084687481587fa205405745a984fa081472743318c023a8a187c6bd08021014198830f1d750f261e482d313b514de2bd84d10b5214da2b5c83f0a8a18d216ac3270fde15ac0fc42cf85aa0b3c1584293851a0a4c15847ff8a5a2afc3ff832b15150fa629483e894730fdc7a94a358c023d943278e9c946719b423849bf8a1e26fc10a4847908e3c42109c2b10426078e0f181a684930fcc1244a31854e3982517c0a50cde0c9c13142ad8b460ab2516c0910db122e61c78211117128ae0a1805c8f3707e438f8561108505061e3814080ff01fc3cd8080926b173449a40578752015c0034a298f12384c02783b3025a3df229ec0050a790ab62138edc835306ac0d480170559289613e8b84944732dc65c8479196528866528cd304fa32da50bc7131e1128262d185b10995280e08b83c093ff397434489fb8f4e22024fcc40107451f5639287d493eb029c00c857c81e714742d1859f01e527c624c865c93b705740bcc34102f206fc4ed49ef82862eb24f0cb071119018602f8f9d00c1276e79d82b092b7199c389895a8e370bb438d47d58faa1a9a4ecc0bd025a3d5c09449d59dda02bc227892c93a7108c1f549d18ce2164233fc60b0cfd157e2af84aa93870a6479e49bb92ce0dd409149b19a0e26be00e8c6c900b0b2c402499d8ce626724d6c20906da0ac24d5c5d10d81176e13f85db14f908fe1d283d5001e22ac11f8006933f11f422e88251cb63924128499d8652098e139826304e9266e336846f08da145426283a2932f14ac2038401080a126c24683a31326162e2c587be932704ac09283451d79159633485cd0d4e0e9400c80a10f2e03841a38f070ac9179636b85e48e7b107430483f507c1098e17881fb03f23be4012425f84be098c50140d18e8e00f4068873c89c3005c27049919ebe258a4c3ceab02ca07da22ac03d006e11541ed4949824a38dc0944057957e14b45ab832d00ae04a245cc1f903ee0c8c18c88b8925314bc764474b8b7e14ac3a584709173087c1584895960e1a1a444c49b157d21367098e2504c9036e56b80da8e9716fc295863708dd1c8e294846e8d3716fc12f869a8dc311b428a81168d5f08dc31b872a8ad702941398f730049107e3398f150a8a17c21bcc37911290dce3a8864486bf10dc20f42c58ad60d7c357874b058a1b82190c3210e460dcc13a47dd865e0da40fb45a58b4a0d44771461586ee18a2119c493125216a42cf8233129219b42684233892624a420b872b100616ac2d4859f0b7e17242e6846f1312029c1f684d10c2a10bc119884d1b1a32a46ad8d750c0a09ec2328f8b045e207c45c87dd1111213644880211a1a345467686050d9309f442245498a923372119ce9b04661b24426492988d211ac2df892892f713ac1d14977868e0ac2405c283090a239235fc3a9000a0e9400186bf01c104ee1d483a70afe14c2046cf350276023214bc2971015241e7cf8adc91d30d0c33ec325056119ee33d88e50cfa241a33dc6810cf623a239cc667093a1ce237cc3d10df125d61de862892e71e243f0441f8ade107a046c4430119259e1a08369056125967168b5b0f56096c22e86810e19258e4068add0a5e0cb40634961888e0e8a4adc4610d4d256665e8cc1192632d402a8c9e89431284776493b997609f466b4243868604a2046c24301190ab61c8839705591646051801909361642387c32704e907ce18c870e83bb082c10f81f28113193c0448e9883b307640ee82b08beb11b42fa8470926b199c24c8590925f0e3c17c879e8cff142c71345918b2211b228cc67f0a320e8a0c5c27504e205e41a082b08273062c09c429783160a5a2c8c18b0b211f8e0c587e29073062c41c416583160592250c18b094118de0c586368bbb) (ReplayFast.packedGroup 6 0x8466e45458652151413942038406337a05cc0b91d4105e633782d302f103761538533047a00d400d84a901ba200a3ddc5cf04751d2e14d8ea486b310741ac43cf87a60f3a388c3ed1f021eea2eec671082a104424c848d0bba2802359c3450e221aca0c1ce3903061b2a370c57b12f5198633086448c6f19b42378637146505067a9814106b5112e1c88234888f19b44cd851d08dd04c6210813086cb0c2c12d40618926111c24d8365069a018422583ea86cb12342498365046d111e295874b046e280c7b843bf877e0f1422386e086930d241598397042d03b621180ec81eb03d40b849c789e213ac0b149bb825e352a2f7c3eb0bde0fb24d3c3eb07da1084314499f8cea02a4131434d891a18a20afc15f0b660d343fa46819996327c1858cb4816b02d43408cc68bdb0db42f6410b88e211ac333810a9063003c41847f78fea3aac3fb4993845206e24c1c407014e27d44c949779bea1c9c6f84811802a15f21dbc675076d1ad6009857c876f0edc13143a387461ad44cd43b7876e0c4c18e881110c1195e7248f5a8c8f0ac40b286570c8d1a4e34980e0879f0f3c1d14961800200a477643e98fda124c1f48961078125a67cf81fa92bf1e3c70547ed880a27e20e8c1c70869041e0e887ed020d253e1f8806e926f17441fd4577903e15da492c1830b0d0ebe1ff83ae923309d41a08270855b15fc15646298a3a26ea30acedd0c2a18a4323838914f122f63c8882e83eb0dbc1b38389070a07d2403c969100e0ff244dc3f30c49225e68a84791a1d1e5e14c8796830b06142a88ece911b199439b86a090eb3bb425783c08d370c74158415d8ce6057434d89c6903b181430189a68dc300a42df8833085a2074370846e906700a42df8e8e903b1ad427883a28edf0884115802512ce07e20fac21703e9162632286470b1218a2049c2b111e6024a0f1c00d0412078a049c0930db11d5e01486428dbf00a444246c380422faa35bc00b0c251a3600e8bea8d1700a42e0879485ef00a42df846f0b8e09cc4e582f68d07181440083f31065196600f8be2862f02a4346834d062d159614c85648c730b4c701461d814e1832309c5c114d117ae3b087630d0516ae004857c8ab300a42df856d05a912560a8855909290bde054867508da1adc35482f70d861a2a2bbc80f04c9150e25e8a8482f305e4138453986d225da283c2f912cd119e10881f887770d447cf43b785e60be435b42519632108c07a41cd89d6132a0e4c0ef18e106ee0ec81ba837f00a42df82f505f609c20c5c5cf1e4d053618e828b056102e616981bf005216fc0c58f3b04e1012e3a881cd1d9a150c366403980021e3c3d1804b007202e207ac0291d0213ec58c86b509e203b621483a2805303d407680290ba233b207ac0ed0052174448c40ef803a343a076c0f501da16d407780a1029a308c245895e829b03d4076801d0b6903be07a80ed0b6a03bc45e4131884e0e8a077c0f501da19642da40ed81ea03bc09880ed1a06119c14180a91a1e11f40a68cf5038e267c1288b050a1e396c3e68d190f160ca41db414d88ce02a4687847d00520a0c2e685c90ba21f1424589250bd6344c618864f14fe267c52583bb1a1903b601485cd01da008430e8d9481db03d40e480ed029a1f1445e80a9148905366f080a91b6d03b60e48283026203bc08480ad005217342e4845701da02ac0e0814d037a0b2c16982610c72133c3e28df30dae12f4529414d81da071c056810908ae02ac23e8283005217446c985070f4e007472e814d0a71141e41788811039072609880290ba2072428380a90aee260c29c457781520a0c07788b70f9e1e8c0108e5d08fa363a29ccbf714ee3022283c1c901ea22f20e4c0f50cb202a429c8601050600a42e8847d01da3cb45a981c1040a00740de814d05a63042098c0f5005217342e48deb1b6a02a46888ddf08fa03b40e081310c022d4c6f6857710ea3642098c0290b9234446f487c513d103be07a80290b9203bc07a83090052173409880a5014e36e46d980ed01ea04c40528309038e19640e4413181ea0c2401485cd1aa235040548d4b08fa141c0e081c703921f140de8d4f05a6180409845079a8202a46a580ed061112ee27782e28113180404441978dae12f4161850711f903d607a848b032d03d62d580f5038e12ec010827d003e066c3e68e491c5a39041828f6518623e2c68940f581ea027c25d827d19ea007462b84650c263e2c117830514ae16a45fb46138ede364a2d5c577005217246c84577805217242abc0211a2112ee01485cd1b2a0084233c0290b9a345221ac2c10aed0ede2df843508b9065e3e28467005217340cb827d097634520cbc601005217341db801d032e31da1dbc0290b9a34540cbc54d15be391c5c982b5060a06f40fc81c1032d03d607a80290b9a174436f85570f8a0edc662455791361f14245846798ea08ce00e8d1283470ad42ab40f5995203d40678d9281eb09ec01485cd0b9236546c88757023a220440e8d8f014e152467a80f51b2e0b0c53d88410c261fc207ac27b005217346ca811d110217246c88757103a363c12a888d0d0a1b5407a87cb1b3103d601485cd0b921d440d1846701ea24dc2b085ab04663b72446c0290b9a36542df87250e4e36643a880f50e3a119c19281a3112e073240ec47d129e13f444686891b2e)))) (q (q (ReplayFast.packedGroup 6 0x1506005814316a1070e2398b26808b09ec5388e5315be392471682bb056e20240ce825b0386011212cc83104b10cde72e83371c150b3e7068bfc84b328dc2a48259059e15044ed83a91c123c64302867112f610ec5f34541933a36cc1d486711c123c645ff8cb50aee1e4470644d78c1225ea12cc0391b86150416780390a92374c1d48e091e32301c65f8dd30ce20ea42ea82590582218443483e484b309ec420825903fa1fa40fc87a30f4a0c1472e8aad1ce50b3e41882ce871b11cc5a442cf859e1a542a4890b09ae08bc7c581f7060a07f41c685f91ca2372a1c6c54912163e2c18287c90c0a0e347338dcc8f9317e42a444d789ae17e46e5827d1b92151e30483b089af143433c85f917362e746e4860917be389c5e88e1f08762d6c20d84190a8e3b8426b87c8859f00e41678dc28fbf11f445642cf8d2a00e42a480551a19038e45582cf01c51aee1e3885f10291a564ce8890815f171c1ea80ae8a8300e44ce8db0815f003c057452d87ea39f2293c8a9104d116e280867d0d290ec62a683b115bd10ee13d887103662b7a111c32d04462b721d8cb930366066a0e2c27b08f60ec43e787e9101206740e281c30a4d0ec63e88e5b07660ec422d843b08b9149e12c825b05760112289cb23142a1f7a26cc0571b8910ee2b3854109b210ec28942238fbe088c29384628657107c2a443178a5a1ffc19583170d75234601480051cd103ae01480ea90c33b346ed483580561ce441f87970532256a414ce0917c50e6627e83988ff70084686415d82ba04f23bbc671131111262c18f02885f1124217471b82ca24e415844c181c60fc471d438d8c0a1d44335850d0dca234436684b7056a117c1c68e6f1052105c182876d1eb207e438e864d03fa2432234c3f111f50b3e23982ce85570aac39e437d84f61dda01cc0391169045e3388529000200a45ca8ebb06fa101423481171dd900e626080390a5e063c406871b13b500e601c88028e37029c46944c18e3613040c7840714f628da02dc18f1252016c5ab471f8daa1b4238dc65709811a4e055886a8983130440146578a5e0cb456e8b570776258c1bb871e8bbb008420f8d028b0b11ec13d8f2a898300e445a40f5802a2c6408880f488b311cc22c8692894f02844ce439f814618321bec4010ab614a42ee41618ce614a405489f102c10c862c28a0082c30c5c190871a816b08147054039943600e422980b502c214041d38e09098200c41288dc7038e0df20b0c0b50e9e00e42298a1b02c200a41cf886b14d10e7e01486df10c2129a0b0c039016a1d3c22983a702c23bec32b89330ff6071c010839f182220d46f946578cae28fa534ca8f1b911fee6058de9004220d205aca1b016a18b453d8a6d09f7005420385ef09f502d601c8453143602d401487fb10d62a4a3fdc453105a29b401488a3038e007c32c8c5f0afa0ffc00587fb184502d622983a702c23bec05a44a79522303201cca1b150a0e9c3638a1b0072114c253866b113e2a4c3a78df11b6e1dec6e444a788a600e41d386c7016a1d3c6068df11be6129c6db40b58b4e1bec32c820510760b044ca4039874e1b1c50d8453007219ac766889f005202d46d68dcb14d2300a05ac3a7152a18044578f1910a900e622983a70d8e286c05a80391519129e10284a68073008468380e307e200e2229c453151300a44ce40b5874e00c44ce8a9515121dec6fb82c10c0208147b283ff12563c6456f88af0f1202d40274a8980623c645444a95981e1dec5ff4a9394da1bec3bd85a695230e9c4358f191b9220f466248358c0215345c988351eb5195e5ff86571b6900e60108a9117d60f5445584730072345c5498205047a129c68a4039825e00e42cb4a93999208143008f651cce2f443c48aa295232ffc2da82051eca1e247054a8f9806371c32bc1c70cae3d92546c86b074e300c6d68dcd040a0b044208f19197922c64588e5c861b0ffc186486195122a346058be7038e2182546c83d0b3a330a545c601115d2a265ff883d19692186300887089830e9c704803104a2372421584c086fb0e9c704803104a236b43008f6506b621c472483c7197a06641be82e303fa04044304a85874e38245b68a83806228da53dc0310b5529e604988f3127129de2918eba861b08143278601061929b600f8c6c94d309f43008b7a94af38246044a1b89be276a4a7c01f18e9137e26f80290c19242e00f84869147007c63947f3845e07da3edc473129d0cce0e38af7088901161998044868f0b0c3f942db8152228c0158797068e3c2205cc3a5017107d650d87db044e0bcc16d8371072a07d22c4ce790b1118b6014862c909312f457141bb863606ea341c4bd121519fe20e867e8a931524245868285a70b4c42449898a2e262241fc299093a0bda0d1c08f0346380a31ac5c71e4d097e18b863504be20fa529c4b7056a02c2134c3c707e209a2525c80116ea1a2234fc92d0d3d15961d280a116ee1592403cb93024107860f0837c8d07310400e8cdc80770fcc302880708e61a0c795872504ee00ea2a2c5451091253e71583c481af139c06b421b8b9a12a44a7821a948b15a4519c4731155280e1ea823c93f300a400349e9858227b24e5c66712f5266e1fa8a7480f70c1403d484d94e216f4333884c92f70fd470f8aad14e915162a280051d85151633985449007) (ReplayFast.packedGroup 6 0x171c32685fa91f718046f048f58c0a18046eb48d388d23432464c9210a9111a601480010efe14342344897912e341a454c27d040a20da3dfc02d10aa1dac4f5455580aa34621ebc01907ad017e2aa805e897309ec25c458b8122002401b42a385461a9a1dfc9e709160efa2c1c47b115d146e28681d088970ea474944338d3e112a201c40313a51056053852b0c6d042e053852b0f7e2c7c7c084330b3e162c2c1851b024a10540a1810a818303043f748a788f222ba449c3ed1d763e0477f84328f37082c0fb472b8fde3e7c7bc471f8cd20b521bfc37f0f35112e22586e79f3e085c0fd8389065d10f6285843d114e2f4234fc385072208d474146858e3e1a1232bc5cd0cc61b9c34f405b80b6195a292c3eb1d7614943f644718e563a7c11b40f38a5611bc23884e909a2160c079434b8696048a252c47309fa197224fc49f094a24b4446c0ed14ed21ee2e686670b2120d623e88928a0f0b3441a44918c5212442234435856a10d216dc50705b50efe45a8d5a80c3101c00a8061077e2c62438c5cd07ad218604f85fc8c5b18b411d485787ee01ba427c8f303f521061fa806e838b0cb456e8b571f3e07cc39b81c48abf027c06f855f1de50c1e021830680d301340348856907f11ec4df4115883a2b62038ce531c4e1e14038811483770c9411481ba851f20141474835851a09c2413c0211a3d2056302897a812b025403f480b802623d2404c2c315be213c41047d9814617f234ac30503f207ec044c1fd0432193c04487d90c4118ce319827b0d29201e0518e848fef0fd421f47dd80521b023edc485115d112e0fb81f906d2112c3ee47d5890a247a3e4c35b1a350a3e168828e8f2f08147a94787822e3a2a374c52b0d5d097618284fd0f0105761fd832902b901ee3e787e9033201ec12e46e584f60d9235fc27b19551a76303888e8d331a2c360469584fe357a319cca104fa32c2317c9f904751866107879e8bdf0b0460b40678536019a06ac0a90cea148406a45df87ba182c50645dd8e4e226a147c2e905620a3c189813c8b370fdc21f458d8c1226ca2b6ce07083a193c3a287870c65155e2cd802a891b0fd426c4185867e06121f4c5d10fed0f0624683e8866709541994223813e088a16dc83f05b50b962f783c080c30054030414d86260532025c66b00950b1617282c48a8f0e1c4ba42ff85fe24ba293c09f0c31057e2b0815e8a3714ac4c142bd8d160af2283c0a91069037606e84e0876f02a41db418b8752062a230c4610c5d136630588c8898300a42b644358142270a1e1c0a10f2d091e1238506851719bc14540458326011206bc2e501ad0e863938a4a871b182c3048da885ab1c3c16a836f0fdd035619385f10e1e03544298122866709ec49d430983fa3d4a0e8c60507ad0486010804519d901d637486a480af029c02b4045808a155c03a83a90242074401081479e32324a090c021024200e468641218242074401081c700ea051c02b8548828f20243e7878f075238340a34075804201d468741d1804201d40ff812103a2008403a83090a92029c0758d2086132344184406580520192184c0ad10f60482167ca57074a3712090c02100ea0df41c640f19c122ffa03ac021059e01d4078804512160c242a4809f065a2b747c582190666071c09087f1086a03ac3048d2a82433264075812113922612199c9230786348a184c90b008a03c403a82cf1a220c240e38029000a344c1178f8b1d9a07dc1828d1703fa395c7258198861314340188029000218241eb8d06859f03c4184890b008a03c403a850d0982071c0188029000218141eb854d1c3e255c3c88b9307e2066419981fd07420b3a260c029000a3b0c6da43df8a1a0f5e3ed8bd081e320c451b807507be008448583d701e22fac3e4832d16ae15047c581fd07e23d4c68943d78d2a01d41eb89de87bf01142ab43cb879615221ecc021192d0f5e23d843b0b2e1f4472d83de871b267468141479c122faa078c60508110116078804500520fec4ed40f1828e0114014800500ea242c1eb83d9071a15245ab81fd01e10e3613d8ecd0a1a149c1c68f8b060a28cc735438d8a1a37cc53e87e9071a22aa1ecc045144e0f5c0a38075008a242c2938021005200147668d171a260b042ef8f8a87af2a0c02243c38c121fc20a3c147008a00841becd0304b302a468741478042011403a83090a1a13040188d06811711f41be407580721fea022c90b04b2011456e832d1f162d5c78c8075028e170c479808b03e60d440e2c58d0e39051e5ab8add065a3c642e1807511e61dbc1a8834f0e42146c35f4075801607b408081c5006e0f641eb8075024604ac0a38a42838b002c0f686988117171c11586e5011607b41e1888d11e503c642082bf05822052022c5dd04b22d5c0fe890b065a3e2c02b841f007220c40e282af096203c4022854709b2378c405877907ea295a2a3ccd11442201c0ce404580ae242c41884b1083e0abc5ab81fd065a3e2c08486fd0a8e1a745cd8b9d008a372234ec27b08f610ec2c288e50c120fd47048c0c8a8f00b42a38cc481e3015c41880f0838b20c45ab81fd00ae03c42e386650c0a10ec65e83f30bb21a74495847317261f52078c1090dfa0712045cf3f01e2022a0e2cdc31ba632fc5d58ba7038917762ee8258902b3b3468b40458c1201123ffc4791e55)) (q (ReplayFast.packedGroup 6 0x304c1d388770392379c2fd88831bf2332c085833310b612144588d5483930e9c0e4406b83e601ac1118c09074e220c43b8be7181a09ec112422383e601ac1d38877049e088c6ef88831985088e1278223074e036c4418cbd0b3a331206dccc101b63c62127c27b003a344c112c6071089088e1d38e87021f180c087884483e7009c0e2c01d1a31051e4e689fb031901ae01381c500d621dc0a341d9874e300c01882e11e322f9a0a3c1d10c0e0e9c3f8801d1a0e00c40a341d1874e372401882e11e323312035c7c5004e07143018233001e01ac2be86910fe21e94163830b0a1e26e45f5406b801e15f401482e507e201aa0e2c3a7182637bc0e28dcf039300c41708f19199507161d3800f1d0e00a43e2820505ca16546fa41bd8c0e26ca0ccc0290af9054e3018a0a829f005449a408f8ab6102a013ca05004e279a034c02909f5009e013806911a2023a08acdd30c123782087c27b01b5023e06787c5021e023c2a6410f88ca09ec540803101b700740ff40cf98e200c4636408f811e00c447d408f8c023722034c02700d200140148ecd0f8a023c4e880cf18de31e463a8c23186218241a3408f8f8a01a406d8c7118de31d4304808e81b701a43e280cf91ea16f42a68e5b1c4a119413d801d018b286446981fe811f2f7c2de87f116b63894611846900e721842a4406980521f1400082e507e2101c11f80690d1a08cc035c2051ea626da034cbe318ea1e5c6394027804e279a031c12f0375009e4188026808724d400a8671113e17344f8863f093206441e687370e2625a40fc402780d2010c013860d0b5630245f382e11805009e0218063197a31b46e18c0304f614047048267022a009c6e4841d11c5018e021806b011e09ec031854915ba2d5c11281fd033a1f3c3e880730a0207642f481bc80e7301c4258c0880c709ec08480c5001214047048267022a009c47180cf1ba631bc23d811d0b2e12e4472880f0f46054c1d980bd00e60fc408788dd00c607c447040cf84f6131c01388e310e631c2062cc070ae23022047ccbf1846023c2a48add04520d64662408f82122562035c3a91c122f8c5f3827b0346300c60383591819010e0358041011e010c02d814f01b6031408a81991b92033c65e419980b606641708de11bbe26ec0ddc3ff040a22fc43383308333016c4ac4115845206ec0fd40db805a0abc6638dcb1bc612c46a888551159010e047804100d6036c0218cbd18da370c13d81150a922b745ab8229044a009c6e4841d1072103c1fb8a3c822b09ec1278dc28087199402081150a922b745ab832d045207f40e2804303e61cdc47a8721148213f41ae81bd038206643e78e250bc2374c25c8cbe822b04546e9883d197d045608a827b049d04562fc8cc081b700b46638dcb1bb2378c23d83f5073a0f2c2c2408f808201ac02b860d0732036c24a808f197a09ec09781151b86010479d840f1f0608141fb8970822b370c020840f07ee25f2047c60d011e19c46118c6f04f60542047c60d011e32fc13d81a31bae0f941fd408f839209ec1fa86710aee08145c981990382023c08a41c98ce2054208ac1151989054648b857681b70e6430680570ce20104035802d055e331c6e58dd918ee0e7409783f508e611bc28b815112fa0a144bf81a3083a37c2035c06b0936016c2d5814f01b630243bd8c0281b709f43b5882f101e036c64f8d47134a352a06dc67909620abc13e80db197a1f7c6e240db8cf20abc13e87bf139e3302035c3a90c1a0e6470480db00d6308c63684c918dd036e5f38c030ebe301a035c39906e609f40d186790ed6207c21784c90e7a3312034c06b00d2072400c857d01b6006443085490a1a088c13c81d118ed09e613e81a30b1a31d2111c8610a921434111801d003234540e8c5cd03a1088e2a4827d034600740a2ca7f1a2501ae03482791362072403580550a92088c486406b83920514005857d1a1a2fac68a8b77044619942e085490c0a0fcc4a987490b72205c40d881f08e6217c3c2876b04ee1a9c22c8725060a01ac44d414584fa11e41558055138215241118add065a051460842ab84fa002c2be876b105e34345f58223119109e61558463001615f413c43e58b3a0f9224dc27d034623d44d04463801615f468642ab80d2118c15589af00820fd400e8c7118f201542a1854918ee2b74332822903890aae68384630082126c2a48add04520aac63a8609136631dc33281c485570aac689449b8bf2343a231c49b135e118c02a865a8937341c24d84638a922b7419681459e32010c0f981450a7a118a24dc66b0936208c1fa8d0f12a6081440b881f145209dc3b5449b8b82343c286852d1a2a1b1c4458d110b3a344a1ccc0570a9101a603483738c1a036e637807b803a3432034c64d00821ddc338837300d2222400c849b167e11b406d851f0f261342034c64d073208a43388e03011e0ad40e0807b0fa23894034826518d901a6712878f07ee0814034442f9b9216346e5437392420f741fd83990ea208a40c48373106610ba1ccc67109ae30c46898d070e7a0fd440b8e13076611cc1cc846e89af19c44d7801d09ae31d2490c671167e13f430283f7040a0f8c40b87891c92013c0ce812d04ee38f2326c64d07522ddc5f5464d8c9a243600e8be28c9b0ea45bb4635875238222fdc3a90c69171e31181c1078e) (q (ReplayFast.packedGroup 6 0x22ac2398ddb15663432119c8ab148a11cc68c8ab31bf508a60c981dd803e22d406e81dd0452121c35e87c302260fc40fe823300da00846948f531a4908ce0108d271ea634b2114c06701a107760ee89da843f0e944a141dd83ba278a068c1eb07aa03420eec1dd0ff5085e15a87331cb61c9c301877308be1c2412b84b70e861a12091c021024507d60b2864883e700642028401079e12820eec50b0c0a17441eb41d984120c8c15841d18c0617720e5c3ab14d506163b081848393006c1f441c58c0a09220dec5cf054506462d086568313004c317414d8cde05320bcc0670d5901a6128806882c7198c28341618752201a008c0110a4d057619d800e804f064c013415783ea003a033c1e900cd0456245800e81df1abc4cf84fd1055036e18c846681ab1684213852481830ea433381ca8173109c75d40438616395a007c00f189a2794007c027001e0f2401380430172009c00780c100860c5c33a8c7918ea31ec3878a5301a9010e00780db00860304013867501520ea46368c6f01de31d4304897b1051036e013800f01b6009c0608115001e31e40ae8c74822b009c2b5800e8087009c00780db008503be3cc815681b715ac06d4043801e009c08a816107ba003c2a480c10c0a009c0548c7918ea010c63d80ef0a2231dc70387271d4e275a0b0c0c1001e009c6378c7918ea05840aec6af133e097463d41578cea02a411481570a6e058c2fa8ad50afe06220abc237144611c2091c6051295035601382370a42058c2a9867501520c9c38785f101aa057416888530526048c0ee815682bb19d405483270e1e17c47b9885306960aca077c9f10a6e18fa021c0a90086097a060c027001e03043cc863901b70edc06d899281830074689800f004e045407785490c12030400e8d190a2206f208ac67505a90306007802701520b4c06040ef803a03bc0078027015205e468b40ef81de00746868027001e1abc4cf84fd060a27dc68c40ef803a009c00780a901821aac3068114818302a476882ed02b9003e0778c7101de30c40078031004e05e43e280ef18f2030407781c9032212f40e280ef001e009c4d4865515ea14342858c8d0a9230ac33482990be10726077802718f209bc0e280270c121954286832a838b03bc0608c6e837b0e4c68940ef8f8a03ba08ac1791a3903be00780c1003a344c1ac8d0c81b708a43fe87650596162415840c1818231c407780c18f8a003c018802702f2003c01380c118f231d406d8c7b0e8a181c6188e530f5a12f44d48af50d72308c21a8c768183007468b8115004e003c00e80c11a2619a40188d1905aa098c66e83050ef9030608a801d1a26003c01383ab1a32225c57f860714ea396c1f8821507d6337420b80c0828b353c38f8df0822b009c00780db8062267205cc2290fdd02d675d83eb055a100430a400f804e003c63680b90c72009c63880b90f3231ec63c82290fde30c462084bd1e722d6c05a860f18dd02e606d80b9004d036e63a80db18ea009c3b285b7186231e463d8745074a31c401384bd099e045463984f918ee16943938ada822b12f4303865506c2143c36b8c410e3e31da06dcc79004e31c420f8c411862114c4d18c6e801f1f1400740b5804e08a40fd831d1cea1ff406d82171cf2087c3478f54801f003c11f8a80801f003c01380b91501003e0de80b5001e373c6e48dc30cfe3712007c0b5037a003c6f38de11bbe04546e9856d1bc9003e05a8027074a003c7918549003a051205ac1bd1502036c1d3802704aa003c743802905ca0fc40e28603003a15342da87af17d61e4405a41bd804e1e640de802701de00741958145828a34320dec453004d068e28c83ed1d76109c21841918bbe28343038c7e821f180c3008dc0819f124c294878706420f0203dc4910c6d01c60fe83051c9901ae1d48882804f279c50280710752220c013806b18f601ec6114071804e01ac6388c7b00e231bc305850b00f6308c06788610f8a31b463a8a0717c622e46188979060e31e2067c07b184631bc2a48c71019e31b402a8c30819f002c285860b04f221c463b407b8f8a1a7463a407198f60e9c3e28c750c0e1fc46118f19013e31046388c7b0a1e0c2c2a780cf17c601c43c0807b18f1033e06d8011019e15f203dc3a700f616a463b407b83221b74636840918e501c643b8c7480d701ac013807b0752220c08781c500e209f40d181bd198a00740e441bd837a01c630583a900e22c240538e870f8a07440ec8df1139630320ecc60b07523a1c0e8841d0d3a2bbc5f341d18f8a32f434e8dc880e3182c2a4830b0a2201c20e4c27b0346344a087cddd021e32fa03dc0ef0f8a01ac03d81f30cfe08ca087c27b03461a746eb406b80d6009c0e484570b56043c0e241c980d60e9c01380db039207442d581d9044a2e946a380311a95089666080311979088e1d3803116ed076630187f083a3036c1d38de71b9e35541708ba5199507260e4830b0b56180c2de87a501de143c01889b91a0d07266f385551b9d042e2c78e4081b701a4408406b821601ac11f80db03b230242fd8579056a303c41d81fd10ee07e460683051369036e035810b039215e415a823f074e21dc2fd86dd03a23784303888f01b507461d381d1150200c41708f19199202c425e8c92839301ac2bc82b511522712085c06b004e15e415a823f1b9e) (ReplayFast.packedGroup 6 0xd649980350026016401089db011b11f413f860516ca17dc2eb83f713da3a6444a84ff0a061dd453382c10ece06cc3b184db016e1ef439f843701ae194c2f14059802600d42e8801b181218141ef8058806b0ab400f8021050a004c6d9847d0ad2174400d83a5015a06c43028b650bee175c1fb854d0b7a381c1ef84ff0a061dd43c58a670f221f4c712876d030e17ac01a80bd027e02ec13b82810fea1d1c0fe81c1009a188c221808d06c6194415c81b481771aac2f581870a9a1e4400d85d1112a1a2405d86db0d621cc407e87a9155e39943d98eb50eaa0d541888439009a07f410081c91d560e0c1a982d914be29841da8a5c827f0fdc30289e104ee1fd43a381fd038228e402685e506be11043ce40358036174426a84db09ba21d434382770e8e00d40b78947095e250205ec1e51b79016623e856904fe18145b285d713da38d427f87750f160aec05e8689067e016409f4013831a004c1d48007031a00a411d418d831a3764165818d0492015c10182d104fe301c3ea8dc285a324dc124c18d0492080c165812304fe15343dc8365104d092609182cb031a0b444f682bf17da1f6c684418d831a06261d48188831b24cc165824905a6181413f8adf1ca60afc3ba8beb19ba063468342d38752174473481d90493029c12442d180362a62165c3a908ae00841be8794819f174406742c780521ad2159c28511210abe5f28c010e0e2ff2156c28517fd0aae0568cc485472a2433985c5000a15120a0c1c102810a160068757050a1c1415188f312150a8e38281f703f6082434d429b9bce01b46f14297864e029409442938a1e080a144c47b0ad203e453a428585123a9213cc5cb051207a40d6426f819a304a136c0cd1ab1099e054863484bf1c9c31d85d684bb0c7c13a424b878a3bb41e987ec848f3b346a9423f804202b4649423380621b12116ce671bc9045e1e3853a819f045c49a8671022e033c391421b8c062c1c41a41e3922624541f540ad82c202b20ecc02113c62fac686859b19b901ee051807a82d70ea408d414d893a14cc270802b048e199c0d0834f1e11040e1d4866d153d02b60d881030b7e00a4056826d052a09cc13881e302d60532081c017043e02b414a80a1043502b603981031b5a08b408181d9015a01cc68382bf1a8e204c6e7422d820608ca0a6c31d029a0b7a10dc31d04e6170c00341038206276a0ecc6b7047d067e0b281d8820700c400b8103052a067c109c80b041e1bd42df81a7172209c41798212833f005c0188103052e02b4039822c8207005c08180310c85040e11d82a10496005c4858103006202b4039825111e6087c003857d03f60dac03e819f09c20a9c017879e833f133c07d80d30e82067c341821a84a3005c14d82ff0359092e00b8613121608fe150874b049d08b6010819f9a32225c0ed8bea820700c400b8103000e17042e1821f0e9608ac0fb81fb135a0d9c1b586cd0da602142768448820700c4128810282d7005c1c781010c320fe2081c031015a005c150821f0e96067c1cd81af0496040c2be825e8207005c01882a1043e067c3a5839b00e60c8c0ec837506ee0dbc09581030cc6128c7cb86d2820708b4081816b1f2e1b42116c0df0abe118427986d0833f087c0568017054e067c12e822d047e097e40e825e84bb09dc0fd830504ba08fc069425d8a9a1ee412d825d13c6143c6a0425f8b7a3894010895d07e61dfc0378ce6833f1d2c10f8a17054200c400b8323047607640fc8547033e032c0d2425d972e36e2128c0170c85093e47981d983f607640fb424b82ca1d4c0ee893d0c8902b60b080ac84930ea43ca424781461274518423f806215f211bc091145508ce0398a6c815b276c03980ad146e08cc1078b570042092a119c073146e00c400b860507e629c436182330a660a9c0fe8a28846718144538932815b005c05680310afa1fea114c8e9109d087e1508a170e960ac210dcdf71822229c6f2417984ee0e6a033c0670b96005c1b48179048e28ec0d540ad946e01ce03980ad024107967668dba818b1dfc5728b3c815b01cc056890b03ca086c47a8e070042394c40c85fd16b6031210dc5d10d7a10140f985a11119079600c85d10542261c104874b0e3507760b2864a835313643eb836481a7181411b40738fb208a403940c3841207940d4407393b601cc06181dd095208f43e385650b9a3a041ea8ee5080a21ac1e9809f01da295406980850ede1aa476586a6842f059433081f683bb1f1c202823d0b9a12a47408565036222ac1e7821f0b9a109c30880b4818701cc48580c304a205c20a9c5a108521492061c01900e6242c089821b03ba21ac36f809f042e29540f985a108523aec25980d309fa15fc04287e304660f5445584730186117401e8825038239245e88f5b02a508ce35186d10cee12fa10fc8610865086e039801910b1085e1f683eb085214d20cdc76f03ed01ce3fd80730f8e0fc40cd8de7087e21846a5419b8436278a039c9db03ba01cc10f89e30a1608fc10b8233038e182c5388e490042066c13e8d02847f182c2de80ad1cb638941d28021018a3822119c857181d085e72f8c0a80e7280c4ed81dd00e608cc6d88dd91bba09f468685f30fc222ac3ad84731da5038e10b889c80e7181407180728467048c11942378c063772119c3a50b923a847298b5b0466))))) (q (q (q (ReplayFast.packedGroup 6 0x3f614280fd02d60134009810f031616f43e88e5b1b6626946d6415387d60fb428a80ec81fb05ac02682850d7a1f0c1f881fd1b6a3d4c6db40b38f86083435e840102a6093c49687ed053a05a435440758cc61af4200801b0b9e127c07e829d00e90216076817511e6021202cc0b308561d7402c853482d7013414281130df503ce05380f282cf182c465404d809a08fa0acc2851969034e54381eb073622ac1ea8a5b02b1013602687bb002501363fd804d0026173c00680d701fa242a026c04d146e1b0c1fa80d30026387c53a8289004213f42398d0f0cba029c0ec410d94ea129470f40038cca173c2e28003143e1f04086871a823f003408f404d8ff6013448580130d86008400d85cf10ae047c68c41598d2e17fa026c90b0026173c00d82b302b218140b589db07ee006c00985cf0cce25ac24c8a9902ce3bb42268411085a158403f81bd01ae29e4043803310fa07f40268789102e278c26c880282d70e9400985cf077a3e2c18280c1045905661d28c09126a199c4b58499014e0fc47768bf3089a10442b086a704ee06a477d8c1281fb1f0407e411f942e035c07ec0fd0207083411440fd833606ba06bc1e71439030e11282528177285c00681f703f23ac44b381ae806b07ac1cd83d50a960342009c0ad13be00d400980b7858e08ea046c47b151501662c0811e806b0a14009803500b2172c04680b702fa303a05bc47d018602dc05d827f01ae03f43a781b281fb0bbc00f891f18d9035e081818c817736b4545801f01761cba05bc47d017209fc05b80d70c3e061a06bc18f1a8d02e605c8dac818711f41d38bff180609fc1f3826f0f723b3453e8c10811b24cc00987c30d7a101442181fd07e201642e58035074e11f40ac817904fe0cdc0468ecd01fa354c4e08cdc811b11f400987c303fa1af41f88405108605e413f833702d6172c14280c308ae004c04681e301ae242a0bcc28500da36f407e8d4102f20cda0acc03508fa004c02c85cb074e0a145ff827f04de3b3460882c113da075c3a7865881af1f0c10686bd02a6093c3f681e902d20f442ff405981ae016401a80131bd605640becdcb08f61cbc545801f1be210ac63b415980261af43e183f103fa3d4c6f8817d1aa2382c00f878d18ee1e14059842b09fa05620bec75d0b4d035e01a805900260acc13f80d702fa067c0d9c47d0366247c72e8dc90eea2f7a0d9cd471516353a0cfc013006a016415980d702fa02dc0c6c32d101a14bc56e8711112608ac063417d820609fc23e817d123e1ec400f84fd016631b20bec01f02fa31020c3cd55123e373a081c13f016f086c6e783ff016d035e13f847d00261af43e183f103fa0cdc06b810302df353c7a98d4c8207004c06b87c30d7a101442181fd07e203f410d8df51ea637ba06bc47d04fe1af41f887c303fa0cdc2e883a701ae040c0b5c21b1aa9040e6a68a49048d035e09f875d0436284205dcdb70856317a02ccc0f006a004c14280bb0e5e2ffc01080d703ae016206bc42b0cb103566058f53181902f60fe84f6817700d400982ad180602ec6058a49182102ee2e8827f08fa0e9c766826e811b172c1d385c5011a19da01ac9330176004c1428035090a02f46048db304fe2a2c0b58de0817b12140098285019e02e413f826f1516076c457801f1bea044c2a740b9862a36f201ac0bb006a276a046c7c3041a1af40cf80d503d21bac17587ec806b004c1428103019e023401a8dcf1b9a180c4f44035819e040c00d830f0d7a1f0c10e83f1080200d40fe87ed0c5202f405c8ebb058210a442d87e90f1e035c00f8e0b1881035e0eb806d0bde27b2067c5cb07f502ee05d8ddf00260a140678485181636d413f81db123e37bc30e8d4c819f004c6e3801b0d7a1f0c06783f103fa01b46f740bb817605bc06b84851516302206bc16f0176004c06b8dc482df02ec313801302de12140c3827f0bb6137c242826f031a105448f818f83b635520c6c505115d061e1428bff07fe1804164416f8176004c26f8285011a189c06b874d13da0afc68340d78d7a29943e140bb80260a1405d848501ae30246f08db304fe05ae0ed891f1bce04fc6a540d7890a004c14280d7181a36dc13f85db1be6105448f8d4e81af004c089890a817702ec06b8dc4827f063c406852f065a2b74320837e81af035c6f040fd8a5e264206bc0130f861af42028843041208340fe83f10ba20e9c1428c091b660a6c766871b1bca0e1c160896310b6352c4af87e88177004c05d847301ae37240898a6c81af006c35e87c3019e0fc40fe80d700da37d206bc01b0ba202e412540bd80da37ea05cc51d017102ee0098285011a09fc2ed80bb1be630346e484150036033c136897713fd02ee00980bb02fa29b205dc5d102d6044c4ca408d9b5a006c35e87c3019e0fc40fe806d1b7900d6053852b132e11aa009c62d011a37640098035011a370c24280ad0962103c6e98031180e1e541ff88f8816f09fc0188485076639f440784fd0f4e1ee44ec408d806a02340098de30e0e372a046c0b7006a004c20780bb004202343028a711c26284c68540bb815a12c4142856f004236cc3028a730e0e18ac47c86f70f2902de01a8013050a02b415780b70042181402c40b79236301201ac0350ff5016623e827f1ca62d942fb89ed112a1dd42b382c1056e136c3de87290985) (ReplayFast.packedGroup 6 0x6b43a5827705f600dc0438605131635dc1018cab025e096c4b98048828f000c4188795081e051c2e083a904a212c438588f903961cea0acc003055104ce0ac8133022a0aa20acc15902670114099416984fa031a0afc0c701e505663028d8d092e003a0a7c045008d051e3028d80826718146b241318c0a316208fc60519ed043625880fc8217231407388d481fb133c38583ef1205034e06980e380060482069c60b13c5031e7c580710fe502f62de8e5b1b2e33d41f782c3104214fc5598adf0daa21446ca40b18006358c0228dce811301144f14075800635d469a8d7f1b22365c6ca8ca917ee09fc0a3406383f6091475d8407080a3d7c1bf80c70c823bdc42183bb00ea08d202dc11301ae30ba02ac3ed1e2e0faa023c193022a00ea013c047004d00ee6ba802b9b2600ec6c68601074e00ac031866b00aa1b7444f8ecd1b2a35fc014877b0c1a363a02ac66b1b2201543f88e9914e232a43b3885f0112365434a8e4680ab064c6bf80b11b1e00c402d8d3500aa33d2058c39f01f902262e687c7095209a411e4063807600ac4ee80631b1901fe41a811d110101be185850f0215018e6cc806f1afe1fc4654884504ee09f46ca866300c501be1d3806f1b221b746ca877b0e4e363c33684150b8a34d4014830b0c6e13f4085406f8b3a21145fb827704f632a467a844b1b1e103402a8473164634d2031c5cd0f8e12a477286a68077364c015806f0c1219ac01d889f1b22018c6c78f650d22217c0448e5b1c4a1824234883080c7182403580fc807733d46bf83f300c6363c02a803b0a9236441848b5680c735fc67a83f3003a315c1ee83a900ae15240588d910c9e02f420b806b195201fc0318bf680ff0244704813312aa01fc2d183da817b18241dc83e10432205c05e81f681630ea433586dd1d9a3654014827d02a20602044c54916ae0cb40448adc80770fcc30480b10a922d5c0fe803b1b2a09f43ff40b187e6254c4a6850d0e92205c6ca8a4f08e61aea037cd93071a00ac058806f1b1e3664285854d1ca61ee43c587ab01a6038c6ca40d39b32173442b8bf7002a10f2037cd99071a19b42a68e530f721eac0698d9504fa1c9c3e5889d04be28942a482b508e61b5403784fd0f061c22069c7b9172621ec654827b0dca06742a48205014e053c5fb40b1805635fc6cc8cf507e6007462b80b10a1615cc0e28055114a11cc6ca85491952034c6c8859d1ea62fdc0fe823681a70ff4523803b0b6607f4102856103de2fda058cd7f07e636646c780b11b22167421f8bf716121522058cd8f075235fc1f98d990bf6365413e83a10352121465489311e3101be3368abc8057064c0ab8d750056064c0ab8d8d0326055c03786091b2501be0c981571b2e064c0ab854d0f7201bc6c980b1195233d447e8d9510f617342548d8f07de046440486651b3101be0c9815700de32a4058c27b096a33d2037c02b00de064c0ab8d8d1afe363c05180b108962fda058c3f5021a1b246ca406f8326055c6c9819302ae16f471287d10a9a1e440158d8d1afe20041f985f9071611d42398549108a09dc5918bf70bc22bbc102806f117e140c20c8185125500ae0c981571aea064c0ab8d9301a6064c0ab802b1b2e03f40588d8f073e27d443d8d991a6a1f2c6ca40b1908a09dc13e8d950f8e12a42e683f1080e2fdc102892b0e4a1a9c3328d99023233d2015c19302ae365c0c9815701a603f4069819302ae04c4069819302ae15345c9811f108a363c6ca839f0e7200ac6cc84b709fa02c412b8780826335fc1c58d95044635fc538885f0b7a1f442a68b9317ee16741ff82051eb60ebc2e38d90823f09f43188e4681fb1fc465440f398ae035e00e8cf481ab18046d040d38326055c7ae40cf8c0232ba066c6011a75030e3008bfa817318046c240b3898a0e8a056c447091e0e8a03dc66f131a00a4131831309820a2c03d84210c8d023e2a68b9314ea2bac1f883c703c1023623c8482810b28b47088541164610940474059868a1422026c50b0525010e00188b480270a0c066400380261eec056800300860eac02680c3008602b4001808d050a01641d5804d0026173c33383fb01e6332c664868107590166056800302b1010e00180ad14c6013400985cf017607f4046800301721af405a83f108020aac0698f53015a0f62001c0430026173c026800307f601640e78013021e04da02cc01f0026043c63640038006023402c80211a2e0b04042881313c50216010804d0466094a02cca370087000c0268013011a1af420080b9016a01640698013009a02d435e815f0f8607f41f8804302de02cc04240439c161e343c48e2d019e3d4c6f680431bdd033e2ba8df481730e9c3f34059809a1af43e181fd07e2004c060808d016a035402c8658816b1f0c10686bd080a100400d80b5143e26b408f40b58d7a057c3e1820d080a10042e780b5084e04c449685ed02d21aa414e8216811b013400985cf0c2102164a78f53114501d63e1820d04121af42028401003601d40af80d703220ac404287ec8007004c14280fd02d602e4067800317fe36b46d9808d1b6d02e60b58285059636b46d9847b017105ae009804d0f861af410680fd0036287c2008405135a034c08fc1dd084e047c098405980361af420085cf00b2034a08fc92d0df103f614286fb002603f4087c5cf023d)) (q (ReplayFast.packedGroup 6 0x17041d387f31f1608bc0ae808f01220214093810c80bb1bc422a4033805e0e3c1c3805900be02641d48131074e152407d872d065e3e2c62b8cf502ee134a017c05f013204c401d837b075204c404c805f01b600ec02c83a70e5a03ec2a48009008203fc1088e83024207e429c89e7068a0d04487805d119a239c0ba8551006600bc47b88c709ca0b9c08840ff82ca03fc46b83950262315c0ad8cf481b7036c09d837b02ca1e84158413b80be0264098803a80b3017c09880f300be02641d4813100b20e1c0ac808f02de33d404884cf07de23c409d858b05c623140f680e71e6223540bd8add045e00ee01d83be82770ea409883a50b82041408087350219016602c879b08b504861c780591d0503fe74181fb06d60ac203ec39707520e942e185c105f2249c4f786a10aba1c0202fc05f00fa024448540d98b86060a016c3a507b6279c1d48005074e2f1430d86e1005a27bc06c874102aa05d2016c3a9074a1c042d785ad005a23ac47388ed0cf61bfc6fc40cb81be0ea42e189250195037e1d2830106061bb4375845481970e5c1c383a9000a170c36789d50c36132c27784e91202249c17c80df005a237c46780e7118102461d485c3011e05bc36789d50996073425d408f86020c0c2c5407d8042023c1d480991a1e01246818ced058201147178adf1a32394c182830b04ee09ec5ad85490a26324a02fc05f00fa023e0108d1680fb0124485807d013204841d283a7004202446818d1919da341c68682c112da023c64981c315bd02461d48d0e80fb242c0488059127d017e04c83a90262170c07f813f0276279c0488e1100fa05cc16b858715ba04c404c82d701220014004805f019504ee09f80ff01320ea409880050b860024022890b0122384403e817305ae017c2c380cb81963a5c1bd82b080bf04ec0a5805e82770ea42e183a70a6204ec2bd86d2829323e44848617120904fe07f890b0752170c0488a2d00fa04fc1bc858681ff242c02cc00911e6084402c81f8819705241218508813304cc0a7816b0132242c048813f0db200142e1876f01fe09ca04cc13302d6170c0028275123209c4004831d05620264105856300ba07dc06587ea82d7053c0b58159121505ae1cb814f000a170c138827302d6242a0bac8e711b2065446d414f829e04c4079414f829e05d4099839707220e244798a2c82eb00142e1815d04e205ae0b5816f85ea0bcc2c5416b86ce00242dd82b1068614220aec091068205644b384e30561056617d82f90b15053e00285c304e609d4099813119ea12241788091027e1dbc516413f86de0dc403e413d83fa0272099c5c305a902e61b780b882631704091c6c10229044619c8238801f1a64007401388fa004a083c04914e1040e72d87d10679035602485bc81a701245c040cf80921032066c795001d030e024843a8177242c62b800f10f2242c62b828f001d02e6052825c813b0124796408789e212b203dc313052204f2024c07b009218b408a407b813a0126043804900f5027608a81d50d160af400681ad02ba0bc411381b880f7180c6cc403f82261abc28e899f06260edc04e85b10842269c1208451089e00fc083807b0202197c0fa409d8d5e027405c862881671abc31480a901661bb41668a4c810f000c043890a817319d41db80a9138e1e4c01f408b84aa00aa02ac11100a9021e04380490246022c04381151b19022e08a80490c16034c6cc40878c0204540898a5880eb07dc07f81f8809700a400289bd1f15012602481150092122c04380498092043c045804b00ea0c94196832909be035405c85d1043e1a4a03ac10f09be035403a80b9839e02e203ac10f1e16137c06a8075019e030c0fc81fd001a174435e806307e213f4291852f049603342398e0b117a117203ac10f09be03540fc81cf0172174435e80630a4607ca025c08b0092012c7858f8b03f208340fd8165041200340f3814f1d4a0bec0d2404b8092022c09980bb005217442e585cf0c1a043c38584b1027e1d3c76082a300960b741f784cf00ea29bc4f98cf506f6068c0738103020a2512025c00d06360e9c3a8813103e205940f381a705e2012a05dc2a3021e0e9c37e8ecd09be0b741f784cf0fce171438a87190176285c0f8810302623a942ea803505fa0bec258870b159225145668a6f158a139c162414f8052094a099c04901160c9410f8017033104c60ef864a81170124087808b13ce18043a78d5c81170124045810f094e0476098804681170124087808b03f6053c11784530265022e08e8049021e0ca438a871702663aec32081f7097e07f4014860d0115053e024811d06da07e40fd81fd048a08d4151875106ae022a08ec049021e047422281330fe603ca099c047077d047e1028bf6823b012408e810f094e180408f8131822603ca08fc14f1ab9047602484df03fa0124098808b133a0ca433980690e3a0d444b4408b8092043c098811f022620b46c78049021e04fc69a89e7195235d4319811d0b2e067441787a30f9a3654716808a8263043c229811f0226279c6c78d7f021e32a41708d74823f053c1df410f800600e2024c133021e01240018131003a047a0a3c1031239043e0998049010d040e18d867c810f1a2c15e823b02b90126245813302b21fcc1178f8b054607f4107820902062b741828003001a043c0f381470052) (q (ReplayFast.packedGroup 6 0x20c7394025805200040d781ad049a074c0a34023804a34340268d07006207fc013800319ea2d2c5a787c51a260fcc1ac8b170bb2106420d848108fe008a025c2e90269009e0268d070096003c0188ced03fe09ec0858cf502ae003c013404d809a000c3b88cf4809b0efc007811519ea01cc68180c3192500d613e810a804b009401a8771022900d601a800319e900d601a8cf48097003c6814039841a04d201acced004a01cc01a803900a2003c50780aa807300940608d1504fa049201ac00f1121009601a802519b6027c648800f1a0202dc679800300a233aa01ac233004b003c05b8d070062340c67a8003007207fc676809b1a31003e007805b006228dc00780a51006003c0258035008a009406a8e5b00b634645198214809700946888035001e071c02d804b004a00a4000804d08e625841e3806500c6146c3e44065809a11cc4b083c7006a003c0e3804b004a01a4083835b1c923d6c5f7404d806a003c0e3805b008a0094026806900ca018a026c05b006a003c0228025014a00a400080630196146c0268d1e80cb041c0658e490a1e3d6c5f84063814a152202dc02504b1012e00780250152012c031805b0dc5018e01a800f008a0094025899880b700940508c9300ca19a401a8025014a016c0098ce280b700d4032826b03f207f4334800f0096143c42385a6801f00940078cf4806b0efc0018025001e00d40188cf304aa263c209800100b633f40318d8d00d21af43e18be907e207f4705878f10ca0cc467d827901a1018e1df8003004a003c01a8255131e104c01480050a1a036c1038d9480b70efc0018025001e00d412a841300520a8c11d8cff00b636345f4850f1cbd00d6012800f0152095467c800312a100960078021004a02a46c74025804a19a403240258042003c6ca80250062028465380a51a6602a438580db0122143c25e8d8b01d63622012c025006a0084014800f01420004654808f0a3611f406d8b5b1b1a085427e8d9907da11141948062806b003c4b74025804a095403b8029000a3a82012c0a51aa212f401a80a1014a327a007c0290002045440280c5035606b413081b9004a08c400740c583aa045205bc7dd0229020e3db808680cf040c06a4053802e34d46cc805303fa019c6ba857d0616028c6c7850f006235fc35e80dd07e23654393810110c601c2033c01710b1014e37e8d3500a6363405b8bf7002e14cc0fc87c303ee36546bf80670e4e0ffc6c88a351b26020c4c38a5102ca00a414a81bf0f3d020e00b81990541014e0298d9500be0c14185815a80bf1bf40298d95029a363c06288a10a660a9c270815d0a22017c392880b17ee0fdc42e808308e6068433183ee818b389472d8953018a35fa029c51100a6179c4508e251cb602141f883f31afe3dfc0628d8e80a7005c1858d7500a6166c5fb415d8a2217442668d7e82b70f0c6ba415988e6032a0aac47b0195053e6ca81891ab635d413e815f0115052e6bc80311ae505266ba81a91a69050e654827b1ae904fe1fa8e0b156e123209dc72701bd044623c81108257027c008412783ee07e418c816480eb0ac4105807480930124426412580922112037c04900dd02f602480bc818b01240624121809226a208bc04909690446024899a821b01243fc410b80920ec2082c0490bc1040602489648107012404140ff809216e2064c049019103f60248b9681f701243bf40e7809214fa06fc0490b31036e0248b6481b3012453a40d380922b7a065c04917a10266024882081230124443408f8092394a043c0491c0d021602483e280fb012431040718092189202fc0490e1901760248e6680b3142c488816680a7028414a821280a301243f8403d80e207ea01dc0490a9900de00e809318ad00d606988fe8067174401a402f8092160a016c3f1022d004600480070b8208ec02f8099026200ec017805900be02641d485c300120214016801105ea0c0c082810100ba3e5c3674011805a13f402f8131010a279c019802f01320e941d38009006e00f41e3801100a235fa008c3a9074a27bc008829f09e2154c25540518092293c6bb87f1195500de01b8085006600bc02c805f01320ea409885c300120be417989ef11be230467a805d01ce249446740378262017c1d28d7f074e04c404c805f010a279c019827713de00dc01684fd005e01640048a4f078e00f41798cf50196017201bc6bf1aed00b60428033005e0e1c02c805f01320ea40988005074a170c0048cf5011e017406f80510c361c04016892513aa132c0e684ef007a01f438588c311de039c3f2402d87522824004802f0132017c02c808500ba037c1c782f305e205b401b803d09d600b2028c009005e026402f8059010a00cc047805d01be0ea40988005074a170c2e086cf0d960bcc06c82f105ea00dc01e812b024a052c0288053010e07dc352863d0e161acc0a4405d875204c416e84cf07de0174478408f875200141d2810113de00440a1829f1292167c2d084aa80bb0ea409883ef099e33d41c78387074a170c2e0809100ba023c17c82fb118a00f407388d502fe167c04385b31ee901761d2830106061bbc02e409187520e94086408f87520fbc2678cf5074a170c2e0808f09621a842ae84ad0b4213d40bf810a811f0ea41d285c30b821a9407e4085805e0e5c1c3805900be0ea409883a50b86) (ReplayFast.packedGroup 6 0x35fc00d847d00ce32a200dc0051b1a00046c7801b00b2366200dc0011b1e36540028d8d10ba34d400e8bf7022235fc5ab832d0036012c27e845d1d7e021200dc3a5069e006c483401d9b2a00046c780051b1a00446bf801d1a6a04ac3838ca8803b25346c640018002030400e8bf704ce053a00ec0010752007400dc01b000d007600e8675000a363402080011ab6047c1fb80231952164459f807b0ab213f47ca8085113238f2011c0051b1a0fdc0208d5b023e00040608d95050622dc01187cf1b321e3c70583988047081409d401d9aea00040608d950752007462b80070036356c0b4802c800303cc6bf8005000200c401180370066099c02340339b32363408f80330aae365201bc0230062366400080051b1a32a4023826717ee047c01b813f1a6900de65480051b1a0fcc5fb811f0ef23654333809b04ee17c40a140238752008a018c00107520a8c6ba808b0047014c6ad40018fe600c46cc80051b1a0fcc0008d5b03fa00cc6ca866700de1e445c9819d0046199c16d82d504ce32a469a8e0b17ed00ce1f981d10e4e219406f87d11c4a09f402786751ae900c60008d5b0fe607f40028d8d0ce20a8c0378b93033a008e035814280031fcc0fe80051b1a083c0e58bf700023664338805700de34d43c88e0b02c232a2000c0051b1a01b40008d94800b00cc01880050dd234d40198023195200cc0188037000a1abc28e86e9133e13f4182831d0626137c6cc803f1b2e03cc04980b30846025201fc00f007d012671f88be807f1e0406a886d17f500de01f8005800a008c01980371aea050c092403f80620026004803e806300c40198d8e80030004024409f800202b204dc00102a10266000816281230004078408380020b3a03fc00108b101f60008f1880ef0004223407180022052037c0010aed01a6000828680cf00042fe4065800228a2031c00104c5017e000813880a700043ca404f80020992026c00101c1001e00080068097000409440398002199c24786a509da11b201bc0331ab500c6018803380020e9c24580cc80630004018899d1b3200e406a8e5b00660c4c18e832708ae033c23c8d951a6a3ce41f78163006e33d2018c005006100ce0198d75000200e4131866900ce365201cc02b1afd009e2878026806700041298255006304746ad402d8116356a015c00110d500260048029800215f2012c0011061008e0008884803b007c06b4011800205c2007c001002100161298001805a013400080b71b210006026801d004a115c0118029001e1aac0738001000a04546ca8665017900160008025003a008c00780e7058612f401880050052026404880d30daa11cc13b8039006637c2000c00f00620004002804d004a008c6cc8df5022a00e413b8116801f00040268029001e048c6cc400f809600140268025001e04540158d5a8097013401480eb0d82365a018c04d003a00c401481231afd00ce33286a4800302dc002804d1b2600740188d7f004a00cc6ad808f1c5a00e413b825b000207f43e14001803a3d9442f864f00520004198807d07e21c0c0ac83c4807300a40008062806700140268025001e00aa002c7c5007200cc00e804d004a008c0148005009636643f38ecd1b2a039c6cb404b809a00740128023009636540278ca908fa20d443f80e91101013e37e804d004a027c69a80531b1a0c2c02f404b8dfa0134014823b17ee00740188d7f000a3c0405a88571b1900e602680250046003c0c98115007236640328d9500d2012c4c0804f0285019600e8193022a0134012807f0e4e32a4037804f813e34d201cc01d032604540268025004600a40028ecd1df6365c0cb8d948067013408a8d5a805b00cc01c88ab08e6013c026802d004a00740118029000a356c0328d9504fa27047668d9680cb21bc0274033806600e2027c039009a00b402780331ab5013e026802d1b3200b401c804d001e007401280230052013c69a809f1952050c2cb807f1cb6365403482c31092270441b8d8d08e63a0408f404f809a00b4012801d00460c2c28789fd00d202fc6ca4039809a00b400e80311afd00b600080e50229009600e84570046003c01680250042052a012c025007200b400e800f115611cc0278d751ac236c402285691b79013e00e8025115611cc01c802d0046003c6ba8d6100e6043c65a8dbd0122004c37d84bd1b7636e408980ae804b00940078db4807300b40018076805b00940078001022a03946da4025803a008c00780290002009402781150f8a00e46db8dbb1eca12f43ac885f012211cc4b0802d0789013e0268076804b013400e8457001e02dc0a5401d80460084032801d001e00946ba87dd1ac1009605180a70046013c6548c9f194600e46648981022e0094665404f809e020c6bf80c11b2a09fc01480050096046c6cb402584ee0092027c09b04ee09fc04180a7005200046ad8d351b2a06bc405866703fa2fdc09788b307fe013c239878f0d4e219439280708137020c04d866d014e003c01483fb097e36646c683f30291026e01181171b2d020e3ee83be803b007400787c5008d007600e8077801e35d2034c029000a0ef46cb401d80ca028c011800f003a315c0a180c70055019605b804d1b1d018e0d781ad03fa050202dcd670006363a025c117004500e6000802905d200e40d78593009501360108022804f)))) (q (q (ReplayFast.packedGroup 5 0x37d428780cb08f600ac6e44007800a00740008003077e00341d38007002a19bc03183050032004c015801b025e009c6f18dc50dba06ec6ef401b97be03545ad87d1001e300c4d28c088033000408780190002043c6f3847b019d0056000810f002a379c5ef80d516b61f444d280198056373a00ac0150056003c60480f718050056009802b025e00542878dc515fe1e3c45f4015802a0c1403186691bc605546e540158f02379441f8dcc800f001400e800100060efc011800d0d5e267c27e8305000e004400a80130f0237dc60880c1025e39cc0248dcc802b043c609812f1ce61ed40158789117e02c2008c023003a005400d40078002043c003801313c5001e357851d0a2a042400885b1000d0046357851d133e01dc04f80b308e60d346e5801900f2303a006c0310046000400183bf003a00140098145002235443348063060a0c7418980331a961abc27e851d0f02354c04c809f001a0ac2019c10717be384c5ad802b134a351a008c01d000a1ba438f8a2f0022378c6fb8dcb02423452009c08700260e0401d8ea7172603bc45b80828063000400183bf003a043c0028d550e3e00446fc88690161008e0008005003a007c083808f16b6384c05d8c71134a0094636401d803a008c00e8a04805b007c0004023800a0004001805113cd0076000800500060efc00e83a7000201446da8db7012200ac0e3830d1b59007602885d50002043c1d380911b7a00ac1028dad07020ffc23b8db9020e027406c8e1304ee11ec6d98001021e199c01c815307e23b940db83b28037100c1d380010cea0edc357899f0c5200644e3839703c6007400d84bf091e0a3417b401d8de617fa00dc0030ba6171200cc313063a01d2006c5b10d5e145404b800c802b018400a40118022000400181b11ef21cac1a48385071e1a7c02f89aa802b101c58c801501ea015200bc00f17cd003611080ed0101001e0768094800b277c000c0010262001c0068115000300040128d7e8003005c65480011b1e001419a4017800a363400c8d7f07e600146c6801d1a6a000400c8d7f0036005c0078bf6802f363c07d88170a1a043423980231ab6005c153853303fa0192011c0411c921e2408f88bf033a04b413b800b00990076005801d003235fc0958bf7000a36341fa80231ab6041c08f80648047007400c8d7f000a36340958bf707ea006c29981fd00ca041a00ec01b04ee0a7c14c82a7054a35d46ad8047024e059401e401990c200046c7801b0aca35d43e383f1003200146c68d35105a217407f80fb1b32206c0a4830b0f0a09dc03f401b800a363400e8bf707ee00146c680011b1e365400e8bf70222) (ReplayFast.packedGroup 4 0x11cc5f18be7181e198c047807d00d2170409280c904ee0c1435381fb03f20d4447940278002022400a401d8002008400e40238a16041200ec00101c634640438819003a142c0828bea803b004400080031bb635940228ddd00ba007c1828c6f1f16375c08c8d0c802300041d38021005a0044618401b946e000200cc00f00261fec00c80178012005c3a08087103204142fc8bf28033000c15180451ac1005e00b8dbd10822ffa00bc00508f625b407c80d8800b0014099894280270e9c008c07d000f044c003400d9862023468a4009801a0004009800907560062004c013001201ac65e8011198e199c03880168023004400080350029006664980731a0d004e00a80510023006400980250002002400885490cea0054022801b0162003c0388c128037002421f801b07ee007200dc0d50cea006a008c675000200540d880110e1e09dc17882df017204f445d401d801e300a00dce250fa2013c00440198cda00340048025001e341c0388bea8027003468140118cea17c2004c013002201ac0048006802b010c00040118022004e0068d0c8023004403580068023004448580008023000408780030fe63e2c117875d08560d0c70886e6801b00840004007803a001c002800d002637844cf83050d5e13f400880d510da3032009c001021e)) (q (ReplayFast.packedGroup 3 0x2400183a7000203543e88e5b134a2d5465a4001802a00040d8871f1ef21fbc0fe8245013a006413b89ab1df208d4010801f0019000e0008003077e001c0008045010e20640028db1004636f2002c009005e0012004c0090002004400b80450e82021c40c81050ff5005e00880070002000c6b08d6500270a8c00b400b801600246e98001002604da005c0091812006c0038db300120fd400081b100b601146f387f7010e38ec2a4876909fa0a5c09688be800f001c00489db0001001e000890b003a002c0038c07005e32fa005c01d0002002c01487fa803b009c0008015010e206400e850b003e25b42b4810501fa) (q (ReplayFast.packedGroup 1 0x1c005800117fe000c5f38005074e250a002c01b00160004603800700262ffa001c001000e2ffc1518c1301aa396c0838e1312da26946034001800e) (ReplayFast.packedGroup 0 0x12800f0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33638 : (runProg 6 (evenMask 217) (s33638,get4 s33638 0) p33638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h54 h57 h68 h69 h75 h85 h99 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s33638 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u54 Z1111 54),Z5306,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1951,Z6985,Z1951,Z1951⟩,(R u54 (R u49 Z2682 49) 54)⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3849,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1326,Z5707,Z1326,Z1326⟩,⟨Z2154,Z7149,Z2154,Z2154⟩,Z2965⟩,⟨⟨(R u68 Z605 68),Z4648,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1457 96),Z6092,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2305,(R Z7343 u75 75),Z2305,Z2305⟩,Z3109⟩,⟨⟨Z777,Z5120,Z777,Z777⟩,⟨(R u32 Z1636 32),Z6396,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),Z7589,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3684,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u85 Z1177 85),Z5505,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2006,Z7042,Z2006,Z2006⟩,(R u54 (R Z2756 u50 50) 54)⟩,⟨⟨(R u65 Z440 65),Z3871,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,Z5770,Z1350,Z1350⟩,⟨Z2177,Z7202,Z2177,Z2177⟩,Z2994⟩,⟨⟨Z663,Z4848,Z663,Z663⟩,⟨Z1505,Z6162,Z1505,Z1505⟩,⟨Z2334,(R Z7381 u75 75),Z2334,Z2334⟩,(R Z3156 u117 117)⟩,⟨⟨Z922,Z5161,Z922,Z922⟩,⟨(R u96 Z1657 96),Z6548,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),Z7614,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3415⟩⟩,⟨⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R u32 Z1219 32),Z5624,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),(R (R Z7073 u35 35) u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2833⟩,⟨⟨Z488,Z4072,Z488,Z488⟩,⟨Z1375,Z5836,Z1375,Z1375⟩,⟨Z2212,(R (R Z7258 u35 35) u99 99),Z2212,Z2212⟩,Z3032⟩,⟨⟨Z697,Z5026,Z697,Z697⟩,⟨(R u96 Z1546 96),(R Z6240 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R (R Z7435 u35 35) u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R Z3210 u118 118)⟩,⟨⟨Z989,Z5224,Z989,Z989⟩,⟨Z1761,(R (R Z6598 u35 35) u99 99),Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z7729,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3454⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3813,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1283,Z5656,Z1283,Z1283⟩,⟨Z2110,Z7120,Z2110,Z2110⟩,(R Z2892 u118 118)⟩,⟨⟨Z510,Z4428,Z510,Z510⟩,⟨(R Z1412 u75 75),Z5870,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u48 Z2255 48),(R Z7301 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3077⟩,⟨⟨Z738,Z5067,Z738,Z738⟩,⟨(R u32 Z1580 32),(R Z6288 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),(R (R Z7513 u35 35) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u68 Z1025 68),Z5263,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6710,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7778 u35 35) u99 99),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3635,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u85 Z1122 85),Z5362,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1959,(R (R Z7002 u35 35) u99 99),Z1959,Z1959⟩,(R u49 Z2693 49)⟩,⟨⟨(R Z375 u4 4),Z3856,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1335,Z5727,Z1335,Z1335⟩,⟨Z2159,Z7167,Z2159,Z2159⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z618,Z4668,Z618,Z618⟩,⟨Z1482,Z6112,Z1482,Z1482⟩,⟨Z2311,(R Z7354 u75 75),Z2311,Z2311⟩,(R Z3126 u57 57)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5137,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),Z6440,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),Z7595,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3701,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u85 Z1187 85),Z5537,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2018,Z7050,Z2018,Z2018⟩,Z2790⟩,⟨⟨(R u65 Z452 65),Z3875,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1354,Z5801,Z1354,Z1354⟩,⟨Z2182,(R (R Z7218 u35 35) u99 99),Z2182,Z2182⟩,Z2998⟩,⟨⟨(R Z669 u69 69),Z4900,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1510 85),Z6176,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2338,(R Z7392 u75 75),Z2338,Z2338⟩,Z3165⟩,⟨⟨(R Z931 u81 81),Z5174,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6570 u35 35) u99 99),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2477 112),Z7629,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3432⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3762,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z5633,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z7082,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z2838 u115 115)⟩,⟨⟨Z495,Z4124,Z495,Z495⟩,⟨Z1383,Z5840,Z1383,Z1383⟩,⟨(R Z2236 u99 99),(R (R Z7263 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3044⟩,⟨⟨Z705,Z5053,Z705,Z705⟩,⟨(R u96 Z1556 96),(R Z6256 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R (R Z7453 u35 35) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3233⟩,⟨⟨Z1004,Z5240,Z1004,Z1004⟩,⟨Z1830,Z6624,Z1830,Z1830⟩,⟨(R u113 Z2551 113),(R (R Z7737 u35 35) u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u3 Z307 3),Z3820,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨Z1296,Z5679,Z1296,Z1296⟩,⟨Z2130,Z7125,Z2130,Z2130⟩,(R u113 Z2928 113)⟩,⟨⟨Z519,Z4460,Z519,Z519⟩,⟨(R u32 Z1426 32),Z5887,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),(R Z7309 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3082⟩,⟨⟨Z742,Z5071,Z742,Z742⟩,⟨(R u96 Z1600 96),(R (R Z6314 u35 35) u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),(R (R Z7533 u35 35) u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1030,Z5267,Z1030,Z1030⟩,⟨(R Z1919 u69 69),(R Z6919 u75 75),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2668,(R (R Z7783 u35 35) u99 99),Z2668,Z2668⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1129 85),Z5413,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1974 u118 118),(R (R Z7007 u35 35) u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u54 Z2742 54)⟩,⟨⟨(R u68 Z380 68),Z3861,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1339,Z5738,Z1339,Z1339⟩,⟨Z2166,(R Z7178 u75 75),Z2166,Z2166⟩,Z2984⟩,⟨⟨Z634,Z4708,Z634,Z634⟩,⟨(R Z1491 u21 21),(R (R Z6133 u35 35) u99 99),(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨Z2315,(R (R (R Z7364 u35 35) u75 75) u99 99),Z2315,Z2315⟩,Z3135⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5142,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1649 96),Z6504,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2458 48),(R (R Z7599 u35 35) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3708,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1191,Z5583,Z1191,Z1191⟩,⟨(R Z2026 u99 99),(R (R (R Z7059 u35 35) u75 75) u99 99),(R Z2026 u99 99),(R Z2026 u99 99)⟩,Z2807⟩,⟨⟨Z472,Z3879,Z472,Z472⟩,⟨Z1358,Z5815,Z1358,Z1358⟩,⟨Z2186,Z7224,Z2186,Z2186⟩,Z3009⟩,⟨⟨Z677,Z4916,Z677,Z677⟩,⟨(R u32 Z1520 32),Z6196,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2342,Z7412,Z2342,Z2342⟩,(R u54 Z3176 54)⟩,⟨⟨Z936,Z5185,Z936,Z936⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6578 u35 35) u99 99),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z7697 u35 35) u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3437⟩⟩,⟨⟨⟨Z287,Z3767,Z287,Z287⟩,⟨(R u96 Z1242 96),Z5637,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z7091,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u54 Z2844 54)⟩,⟨⟨Z501,Z4212,Z501,Z501⟩,⟨Z1397,Z5849,Z1397,Z1397⟩,⟨(R (R Z2240 u75 75) u99 99),Z7274,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,(R Z3050 u115 115)⟩,⟨⟨Z719,Z5059,Z719,Z719⟩,⟨(R u96 Z1560 96),(R (R (R Z6260 u35 35) u75 75) u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),(R (R Z7458 u35 35) u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3248⟩,⟨⟨Z1016,Z5252,Z1016,Z1016⟩,⟨Z1858,Z6648,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z7765,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3829,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R Z1304 u81 81),Z5692,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2135,(R (R Z7138 u35 35) u99 99),Z2135,Z2135⟩,(R u113 Z2936 113)⟩,⟨⟨(R u3 Z529 3),Z4492,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1440 96),Z5951,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),(R Z7321 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3094⟩,⟨⟨Z749,Z5093,Z749,Z749⟩,⟨(R u96 Z1604 96),Z6328,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),(R (R Z7538 u35 35) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3320⟩,⟨⟨(R u85 Z1070 85),Z5287,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1924,(R Z6931 u75 75),Z1924,Z1924⟩,⟨Z2672,(R (R Z7791 u35 35) u99 99),Z2672,Z2672⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,Z5459,Z1148,Z1148⟩,⟨Z1980,(R Z7037 u75 75),Z1980,Z1980⟩,(R u54 Z2749 54)⟩,⟨⟨(R u68 Z391 68),Z3866,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1343,Z5746,Z1343,Z1343⟩,⟨Z2170,(R Z7184 u75 75),Z2170,Z2170⟩,Z2989⟩,⟨⟨Z650,Z4757,Z650,Z650⟩,⟨(R u85 Z1500 85),Z6148,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2329,(R (R (R Z7369 u35 35) u75 75) u99 99),Z2329,Z2329⟩,Z3150⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5146,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z6524,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2466 48),(R (R Z7604 u35 35) u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3395⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3724,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u32 Z1210 32),Z5601,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),(R Z7066 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2813 u51 51)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3883,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1369,Z5829,Z1369,Z1369⟩,⟨Z2193,Z7245,Z2193,Z2193⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z690,Z4989,Z690,Z690⟩,⟨(R u32 Z1531 32),Z6212,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2346,Z7416,Z2346,Z2346⟩,(R Z3205 u118 118)⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5197,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1753,(R (R Z6592 u35 35) u99 99),Z1753,Z1753⟩,⟨(R u112 Z2485 112),(R (R Z7702 u35 35) u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3446⟩⟩,⟨⟨⟨Z292,Z3774,Z292,Z292⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5649,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2084,Z7099,Z2084,Z2084⟩,(R Z2887 u118 118)⟩,⟨⟨Z506,Z4296,Z506,Z506⟩,⟨Z1408,Z5859,Z1408,Z1408⟩,⟨(R u48 Z2247 48),(R Z7294 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3055⟩,⟨⟨Z724,Z5063,Z724,Z724⟩,⟨(R u32 Z1575 32),(R Z6278 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),Z7485,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3261⟩,⟨⟨(R u68 Z1021 68),Z5259,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1864 68),Z6672,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2646,(R (R Z7773 u35 35) u99 99),Z2646,Z2646⟩,Z3514⟩⟩,⟨⟨⟨Z336,Z3842,Z336,Z336⟩,⟨Z1309,Z5702,Z1309,Z1309⟩,⟨Z2144,(R (R Z7143 u35 35) u99 99),Z2144,Z2144⟩,Z2946⟩,⟨⟨Z565,Z4596,Z565,Z565⟩,⟨(R u96 Z1450 96),Z6060,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),(R Z7325 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3103⟩,⟨⟨(R Z772 u75 75),Z5110,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1608 96),(R (R Z6366 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),Z7581,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3328⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5302,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u54 Z1936 54),Z6963,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R Z2676 u115 115),(R (R Z7795 u35 35) u99 99),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u54 Z1113 54),Z5309,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1954,(R (R Z6992 u35 35) u99 99),Z1954,Z1954⟩,(R u54 (R u49 Z2686 49) 54)⟩,⟨⟨(R Z351 u67 67),Z3852,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1327,Z5712,Z1327,Z1327⟩,⟨Z2155,Z7150,Z2155,Z2155⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨(R u68 Z606 68),Z4652,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1458 96),Z6102,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2306,(R (R (R Z7344 u35 35) u75 75) u99 99),Z2306,Z2306⟩,Z3115⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5122,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),(R (R Z6414 u35 35) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),Z7590,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3339⟩⟩,⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u35 35),Z3688,(R (R (R u3 Z113 3) u4 4) u35 35),(R (R (R u3 Z113 3) u4 4) u35 35)⟩,⟨(R u85 Z1178 85),Z5507,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2007,(R (R Z7044 u35 35) u99 99),Z2007,Z2007⟩,(R u54 (R Z2757 u50 50) 54)⟩,⟨⟨(R u65 Z441 65),Z3872,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,Z5785,Z1351,Z1351⟩,⟨Z2178,(R (R Z7206 u35 35) u99 99),Z2178,Z2178⟩,Z2995⟩,⟨⟨(R Z665 u69 69),Z4854,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1506 85),Z6164,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2335,(R Z7384 u75 75),Z2335,Z2335⟩,(R Z3157 u117 117)⟩,⟨⟨Z926,Z5164,Z926,Z926⟩,⟨(R u96 Z1658 96),Z6560,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),Z7615,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3417⟩⟩,⟨⟨⟨Z261,Z3759,Z261,Z261⟩,⟨(R u32 Z1221 32),Z5625,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z7074,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z2834 u115 115) u117 117)⟩,⟨⟨Z489,Z4096,Z489,Z489⟩,⟨Z1376,Z5837,Z1376,Z1376⟩,⟨(R Z2214 u35 35),(R (R Z7259 u35 35) u99 99),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3035⟩,⟨⟨Z702,Z5028,Z702,Z702⟩,⟨(R u96 Z1547 96),(R Z6244 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),Z7438,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3211⟩,⟨⟨Z990,Z5230,Z990,Z990⟩,⟨Z1762,(R (R Z6599 u35 35) u99 99),Z1762,Z1762⟩,⟨(R u113 Z2518 113),(R (R Z7733 u35 35) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3456⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3814,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1284,Z5658,Z1284,Z1284⟩,⟨Z2113,Z7121,Z2113,Z2113⟩,(R u113 Z2921 113)⟩,⟨⟨Z511,Z4440,Z511,Z511⟩,⟨(R u32 Z1419 32),Z5871,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2259 48),(R Z7304 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3078⟩,⟨⟨Z739,Z5068,Z739,Z739⟩,⟨(R u32 Z1581 32),(R Z6290 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),(R (R Z7522 u35 35) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u68 Z1027 68),Z5264,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6892 u35 35) u99 99),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7779 u35 35) u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3637,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u85 Z1124 85),Z5368,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1971 u118 118),(R (R Z7003 u35 35) u99 99),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u49 Z2698 49)⟩,⟨⟨Z377,Z3858,Z377,Z377⟩,⟨Z1336,Z5730,Z1336,Z1336⟩,⟨Z2162,Z7169,Z2162,Z2162⟩,Z2978⟩,⟨⟨Z621,Z4676,Z621,Z621⟩,⟨Z1485,Z6114,Z1485,Z1485⟩,⟨Z2312,(R Z7355 u75 75),Z2312,Z2312⟩,(R Z3128 u57 57)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5139,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),Z6496,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),Z7596,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3703,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u85 Z1188 85),Z5540,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2019,Z7052,Z2019,Z2019⟩,Z2795⟩,⟨⟨(R Z455 u75 75),Z3876,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1355,Z5806,Z1355,Z1355⟩,⟨Z2183,Z7219,Z2183,Z2183⟩,Z2999⟩,⟨⟨(R Z670 u69 69),Z4903,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1511,Z6180,Z1511,Z1511⟩,⟨Z2339,(R Z7393 u75 75),Z2339,Z2339⟩,(R u54 Z3166 54)⟩,⟨⟨(R Z932 u81 81),Z5178,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1712,(R (R Z6571 u35 35) u99 99),Z1712,Z1712⟩,⟨(R u112 Z2478 112),Z7632,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3433⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3763,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1236 96),Z5634,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z7084,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z2839 u115 115) u117 117)⟩,⟨⟨Z497,Z4148,Z497,Z497⟩,⟨Z1388,Z5841,Z1388,Z1388⟩,⟨(R (R Z2237 u75 75) u99 99),(R (R Z7264 u35 35) u99 99),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,(R Z3046 u115 115)⟩,⟨⟨Z706,Z5056,Z706,Z706⟩,⟨(R u96 Z1557 96),(R (R (R Z6257 u35 35) u75 75) u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R (R Z7454 u35 35) u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3234⟩,⟨⟨(R Z1010 u4 4),Z5242,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1832,Z6626,Z1832,Z1832⟩,⟨(R u113 Z2552 113),(R (R Z7738 u35 35) u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3491⟩⟩,⟨⟨⟨Z308,Z3821,Z308,Z308⟩,⟨Z1299,Z5681,Z1299,Z1299⟩,⟨Z2131,Z7127,Z2131,Z2131⟩,(R u113 Z2930 113)⟩,⟨⟨(R u3 Z520 3),Z4464,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u32 Z1430 32),Z5926,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),(R Z7310 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3087⟩,⟨⟨Z743,Z5072,Z743,Z743⟩,⟨(R u96 Z1601 96),(R (R Z6315 u35 35) u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),(R (R Z7535 u35 35) u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u68 Z1031 68),Z5272,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R (R Z6923 u35 35) u75 75) u99 99),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2669,(R (R Z7784 u35 35) u99 99),Z2669,Z2669⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,Z5414,Z1133,Z1133⟩,⟨(R Z1975 u118 118),(R (R Z7008 u35 35) u99 99),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u54 Z2743 54)⟩,⟨⟨(R u68 Z385 68),Z3862,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1340,Z5743,Z1340,Z1340⟩,⟨Z2167,(R (R (R Z7179 u35 35) u75 75) u99 99),Z2167,Z2167⟩,Z2985⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4720,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u85 Z1497 85),(R (R Z6134 u35 35) u99 99),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2319,(R (R (R Z7366 u35 35) u75 75) u99 99),Z2319,Z2319⟩,Z3141⟩,⟨⟨Z883,Z5143,Z883,Z883⟩,⟨(R u96 Z1650 96),Z6508,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2461 48),(R (R Z7601 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3392⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3710,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1193,Z5586,Z1193,Z1193⟩,⟨(R Z2028 u99 99),(R Z7060 u75 75),(R Z2028 u99 99),(R Z2028 u99 99)⟩,(R Z2808 u51 51)⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨Z1359,Z5816,Z1359,Z1359⟩,⟨Z2187,Z7238,Z2187,Z2187⟩,Z3018⟩,⟨⟨Z678,Z4926,Z678,Z678⟩,⟨(R u32 Z1521 32),(R (R Z6198 u35 35) u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2343,Z7413,Z2343,Z2343⟩,Z3181⟩,⟨⟨(R u3 Z944 3),Z5186,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6580 u35 35) u99 99),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z7698 u35 35) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3439⟩⟩,⟨⟨⟨Z288,Z3769,Z288,Z288⟩,⟨(R u96 Z1245 96),Z5640,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z7092,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u54 Z2852 54)⟩,⟨⟨Z503,Z4228,Z503,Z503⟩,⟨Z1401,Z5852,Z1401,Z1401⟩,⟨(R (R Z2241 u75 75) u99 99),Z7275,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,(R Z3051 u115 115)⟩,⟨⟨Z720,Z5060,Z720,Z720⟩,⟨Z1572,(R Z6264 u75 75),Z1572,Z1572⟩,⟨(R u112 Z2375 112),(R (R Z7459 u35 35) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3255⟩,⟨⟨Z1017,Z5253,Z1017,Z1017⟩,⟨(R u68 Z1859 68),Z6664,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2574 u118 118),(R (R Z7769 u35 35) u99 99),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3506⟩⟩,⟨⟨⟨(R u3 Z319 3),Z3830,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R Z1305 u81 81),Z5694,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2136,(R (R Z7139 u35 35) u99 99),Z2136,Z2136⟩,(R u113 Z2937 113)⟩,⟨⟨(R u3 Z530 3),Z4512,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1444 96),Z6032,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),(R Z7322 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3098⟩,⟨⟨Z764,Z5097,Z764,Z764⟩,⟨(R u96 Z1605 96),Z6340,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),Z7578,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3322⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5292,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u54 Z1930 54),(R (R Z6937 u35 35) u99 99),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2673,(R (R Z7792 u35 35) u99 99),Z2673,Z2673⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3666,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1170 u21 21),Z5480,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1991,Z7038,Z1991,Z1991⟩,(R u54 Z2750 54)⟩,⟨⟨(R u68 Z392 68),Z3868,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1347,Z5749,Z1347,Z1347⟩,⟨Z2171,(R Z7186 u75 75),Z2171,Z2171⟩,Z2990⟩,⟨⟨Z651,Z4763,Z651,Z651⟩,⟨(R u85 Z1501 85),Z6156,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2331,(R Z7373 u75 75),Z2331,Z2331⟩,(R Z3152 u117 117)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5147,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),(R (R Z6533 u35 35) u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2467 48),Z7605,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3397⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3733,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨(R u32 Z1212 32),Z5603,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),(R Z7067 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2821⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3884,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1371,Z5830,Z1371,Z1371⟩,⟨Z2202,Z7247,Z2202,Z2202⟩,Z3026⟩,⟨⟨Z693,Z4996,Z693,Z693⟩,⟨(R u32 Z1532 32),Z6218,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2347,Z7419,Z2347,Z2347⟩,(R Z3206 u118 118)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5203,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1755,(R (R Z6594 u35 35) u99 99),Z1755,Z1755⟩,⟨(R u112 Z2487 112),(R (R Z7703 u35 35) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3447⟩⟩,⟨⟨⟨Z293,Z3793,Z293,Z293⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5652,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7100,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z2888 u118 118)⟩,⟨⟨Z507,Z4352,Z507,Z507⟩,⟨(R Z1409 u75 75),Z5862,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u48 Z2248 48),(R Z7297 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3056⟩,⟨⟨Z735,Z5064,Z735,Z735⟩,⟨(R u32 Z1576 32),(R Z6280 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),(R (R Z7492 u35 35) u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3262⟩,⟨⟨Z1022,Z5260,Z1022,Z1022⟩,⟨(R Z1865 u99 99),Z6696,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2647,(R (R Z7774 u35 35) u99 99),Z2647,Z2647⟩,Z3515⟩⟩,⟨⟨⟨Z346,Z3845,Z346,Z346⟩,⟨Z1315,Z5704,Z1315,Z1315⟩,⟨Z2145,(R (R Z7144 u35 35) u99 99),Z2145,Z2145⟩,Z2958⟩,⟨⟨Z588,Z4620,Z588,Z588⟩,⟨(R u96 Z1451 96),Z6062,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),(R Z7326 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3104⟩,⟨⟨(R Z773 u75 75),Z5116,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1628 32),(R (R Z6368 u35 35) u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),Z7582,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3331⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5303,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1937,Z6967,Z1937,Z1937⟩,⟨(R Z2677 u115 115),(R (R Z7796 u35 35) u99 99),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u54 Z1114 54),Z5312,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1955,Z6994,Z1955,Z1955⟩,(R u54 (R u49 Z2687 49) 54)⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3854,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1330,Z5720,Z1330,Z1330⟩,⟨Z2156,Z7151,Z2156,Z2156⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨(R u68 Z611 68),Z4660,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨Z1466,Z6104,Z1466,Z1466⟩,⟨Z2307,(R Z7345 u75 75),Z2307,Z2307⟩,Z3120⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5127,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),(R (R Z6416 u35 35) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),Z7593,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3340⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3697,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u85 Z1185 85),Z5508,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2013,Z7045,Z2013,Z2013⟩,(R u54 (R Z2759 u50 50) 54)⟩,⟨⟨(R u65 Z449 65),Z3873,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1352,Z5788,Z1352,Z1352⟩,⟨Z2179,Z7208,Z2179,Z2179⟩,Z2996⟩,⟨⟨(R Z666 u69 69),Z4875,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1507 85),Z6166,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2336,(R Z7385 u75 75),Z2336,Z2336⟩,Z3158⟩,⟨⟨Z927,Z5167,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6564,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2475 112),Z7617,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3418⟩⟩,⟨⟨⟨Z262,Z3760,Z262,Z262⟩,⟨(R u96 Z1229 96),Z5630,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z7075,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z2835 u115 115) u117 117)⟩,⟨⟨Z491,Z4100,Z491,Z491⟩,⟨Z1378,Z5838,Z1378,Z1378⟩,⟨Z2218,(R (R Z7261 u35 35) u99 99),Z2218,Z2218⟩,Z3037⟩,⟨⟨Z703,Z5036,Z703,Z703⟩,⟨(R u96 Z1548 96),(R Z6250 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),Z7441,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3222⟩,⟨⟨Z991,Z5236,Z991,Z991⟩,⟨Z1763,(R (R Z6600 u35 35) u99 99),Z1763,Z1763⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R Z7734 u35 35) u99 99),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3460⟩⟩,⟨⟨⟨Z299,Z3816,Z299,Z299⟩,⟨Z1286,Z5662,Z1286,Z1286⟩,⟨Z2116,Z7122,Z2116,Z2116⟩,(R u113 Z2924 113)⟩,⟨⟨(R u3 Z517 3),Z4444,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1420 32),Z5872,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2260 48),(R Z7305 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3080⟩,⟨⟨Z740,Z5069,Z740,Z740⟩,⟨(R u32 Z1582 32),Z6308,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),(R (R Z7531 u35 35) u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1028,Z5265,Z1028,Z1028⟩,⟨(R (R Z1897 u5 5) u33 33),Z6906,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7780 u35 35) u99 99),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3639,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u85 Z1126 85),Z5381,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1972,(R (R Z7005 u35 35) u99 99),Z1972,Z1972⟩,(R u54 Z2736 54)⟩,⟨⟨(R Z378 u4 4),Z3859,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1337,Z5731,Z1337,Z1337⟩,⟨Z2164,Z7171,Z2164,Z2164⟩,Z2982⟩,⟨⟨Z622,Z4696,Z622,Z622⟩,⟨(R Z1488 u21 21),Z6116,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2313,(R (R (R Z7362 u35 35) u75 75) u99 99),Z2313,Z2313⟩,(R Z3130 u57 57)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5140,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),(R (R Z6498 u35 35) u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),(R (R Z7597 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3704,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u85 Z1189 85),Z5541,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2024 u99 99),(R Z7054 u75 75),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z2797⟩,⟨⟨Z459,Z3877,Z459,Z459⟩,⟨Z1356,Z5810,Z1356,Z1356⟩,⟨Z2184,Z7220,Z2184,Z2184⟩,Z3005⟩,⟨⟨Z671,Z4904,Z671,Z671⟩,⟨(R u85 Z1512 85),Z6190,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2340,(R Z7394 u75 75),Z2340,Z2340⟩,(R u54 Z3167 54)⟩,⟨⟨(R Z933 u81 81),Z5183,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1723,(R (R Z6572 u35 35) u99 99),Z1723,Z1723⟩,⟨(R u112 Z2479 112),(R (R Z7688 u35 35) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3434⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3764,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z5635,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),(R (R Z7086 u35 35) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2840⟩,⟨⟨Z498,Z4172,Z498,Z498⟩,⟨Z1390,Z5842,Z1390,Z1390⟩,⟨(R Z2238 u75 75),Z7268,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R Z3047 u115 115)⟩,⟨⟨Z715,Z5057,Z715,Z715⟩,⟨(R u96 Z1558 96),(R (R (R Z6258 u35 35) u75 75) u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R (R Z7455 u35 35) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3235⟩,⟨⟨(R Z1014 u4 4),Z5245,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R Z1844 u4 4),Z6632,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2556 113),(R (R Z7739 u35 35) u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3493⟩⟩,⟨⟨⟨Z309,Z3823,Z309,Z309⟩,⟨(R Z1301 u81 81),Z5684,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2133,(R (R Z7128 u35 35) u99 99),Z2133,Z2133⟩,(R u113 Z2933 113)⟩,⟨⟨(R u3 Z521 3),Z4468,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u32 Z1431 32),Z5930,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),(R (R (R Z7311 u35 35) u75 75) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3088⟩,⟨⟨Z747,Z5083,Z747,Z747⟩,⟨(R u96 Z1602 96),(R (R Z6316 u35 35) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),(R (R Z7536 u35 35) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u68 Z1035 68),Z5280,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6924 u75 75),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2670,(R (R Z7785 u35 35) u99 99),Z2670,Z2670⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3660,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,Z5417,Z1138,Z1138⟩,⟨(R Z1976 u118 118),Z7033,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u54 Z2744 54)⟩,⟨⟨(R u68 Z386 68),Z3863,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1341,Z5744,Z1341,Z1341⟩,⟨Z2168,(R Z7180 u75 75),Z2168,Z2168⟩,Z2987⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4732,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1498,(R (R Z6135 u35 35) u99 99),Z1498,Z1498⟩,⟨Z2326,(R (R (R Z7367 u35 35) u75 75) u99 99),Z2326,Z2326⟩,Z3144⟩,⟨⟨Z894,Z5144,Z894,Z894⟩,⟨(R u96 Z1651 96),Z6512,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2462 48),(R (R Z7602 u35 35) u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3393⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3716,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1199,Z5591,Z1199,Z1199⟩,⟨(R Z2029 u99 99),(R Z7061 u75 75),(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R Z2809 u51 51)⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,⟨Z1360,Z5825,Z1360,Z1360⟩,⟨Z2188,(R (R Z7239 u35 35) u99 99),Z2188,Z2188⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z679,Z4932,Z679,Z679⟩,⟨(R u32 Z1522 32),(R (R Z6200 u35 35) u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2344,(R (R Z7414 u35 35) u99 99),Z2344,Z2344⟩,Z3190⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5189,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1749,(R (R Z6588 u35 35) u99 99),Z1749,Z1749⟩,⟨(R u112 Z2483 112),(R (R Z7699 u35 35) u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3441⟩⟩,⟨⟨⟨Z289,Z3771,Z289,Z289⟩,⟨Z1254,Z5641,Z1254,Z1254⟩,⟨(R u112 Z2074 112),Z7094,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2865⟩,⟨⟨Z504,Z4232,Z504,Z504⟩,⟨Z1404,Z5856,Z1404,Z1404⟩,⟨Z2242,Z7289,Z2242,Z2242⟩,Z3052⟩,⟨⟨Z721,Z5061,Z721,Z721⟩,⟨(R u32 Z1573 32),(R Z6270 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),(R (R Z7460 u35 35) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3259⟩,⟨⟨(R u68 Z1018 68),Z5257,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u68 Z1860 68),Z6668,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2628,(R (R Z7770 u35 35) u99 99),Z2628,Z2628⟩,Z3510⟩⟩,⟨⟨⟨Z334,Z3831,Z334,Z334⟩,⟨(R Z1306 u81 81),Z5697,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2138,(R (R Z7141 u35 35) u99 99),Z2138,Z2138⟩,(R u113 Z2939 113)⟩,⟨⟨Z531,Z4536,Z531,Z531⟩,⟨(R u96 Z1445 96),(R Z6040 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),(R (R (R Z7323 u35 35) u75 75) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3100⟩,⟨⟨Z770,Z5103,Z770,Z770⟩,⟨(R u96 Z1606 96),Z6348,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2409 48),(R (R Z7579 u35 35) u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3324⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5293,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1931,Z6961,Z1931,Z1931⟩,⟨Z2674,(R (R Z7793 u35 35) u99 99),Z2674,Z2674⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3668,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R Z1172 u21 21),Z5498,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1993,Z7039,Z1993,Z1993⟩,(R u54 Z2754 54)⟩,⟨⟨Z403,Z3869,Z403,Z403⟩,⟨Z1348,Z5752,Z1348,Z1348⟩,⟨Z2172,Z7189,Z2172,Z2172⟩,Z2991⟩,⟨⟨Z657,Z4773,Z657,Z657⟩,⟨(R u85 Z1503 85),Z6158,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2332,(R Z7375 u75 75),Z2332,Z2332⟩,(R Z3153 u117 117)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5152,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),(R (R Z6535 u35 35) u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),Z7608,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3399⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3735,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u32 Z1215 32),Z5617,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z7068,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2822⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3885,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1372,Z5831,Z1372,Z1372⟩,⟨Z2205,(R (R Z7248 u35 35) u99 99),Z2205,Z2205⟩,Z3028⟩,⟨⟨Z694,Z5001,Z694,Z694⟩,⟨(R u32 Z1533 32),Z6224,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2348,Z7421,Z2348,Z2348⟩,Z3207⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5211,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1758,(R (R Z6596 u35 35) u99 99),Z1758,Z1758⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7704 u35 35) u99 99),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3451⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3794,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5653,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7104,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z2890 u118 118)⟩,⟨⟨Z508,Z4372,Z508,Z508⟩,⟨(R Z1410 u75 75),Z5865,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u48 Z2249 48),(R (R (R Z7298 u35 35) u75 75) u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3074⟩,⟨⟨Z736,Z5065,Z736,Z736⟩,⟨(R u32 Z1578 32),(R Z6282 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),Z7497,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3264⟩,⟨⟨(R u68 Z1023 68),Z5261,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1871,Z6698,Z1871,Z1871⟩,⟨Z2648,(R (R Z7775 u35 35) u99 99),Z2648,Z2648⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3847,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1316,Z5705,Z1316,Z1316⟩,⟨Z2146,Z7145,Z2146,Z2146⟩,Z2959⟩,⟨⟨(R Z590 u4 4),Z4632,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1452 96),Z6064,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,(R Z7328 u75 75),Z2295,Z2295⟩,Z3105⟩,⟨⟨Z774,Z5118,Z774,Z774⟩,⟨(R u32 Z1629 32),Z6380,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),Z7585,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3333⟩,⟨⟨Z1095,Z5304,Z1095,Z1095⟩,⟨(R u54 Z1940 54),Z6982,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R Z2678 u115 115),Z7814,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3633,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R Z1116 u21 21),Z5348,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1957,(R (R Z7001 u35 35) u99 99),Z1957,Z1957⟩,(R u49 Z2692 49)⟩,⟨⟨Z353,Z3855,Z353,Z353⟩,⟨Z1333,Z5724,Z1333,Z1333⟩,⟨Z2158,Z7155,Z2158,Z2158⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨(R Z614 u75 75),Z4664,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1476,(R Z6108 u75 75),Z1476,Z1476⟩,⟨Z2308,(R (R (R Z7353 u35 35) u75 75) u99 99),Z2308,Z2308⟩,Z3121⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5133,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),Z6418,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),Z7594,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3699,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u85 Z1186 85),Z5514,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2017,Z7046,Z2017,Z2017⟩,Z2787⟩,⟨⟨(R u65 Z450 65),Z3874,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1353,Z5798,Z1353,Z1353⟩,⟨Z2180,Z7217,Z2180,Z2180⟩,Z2997⟩,⟨⟨(R Z668 u69 69),Z4893,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1509 85),(R Z6172 u75 75),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2337,(R Z7387 u75 75),Z2337,Z2337⟩,(R u54 Z3163 54)⟩,⟨⟨(R Z930 u81 81),Z5173,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6569 u35 35) u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2476 112),Z7627,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3420⟩⟩,⟨⟨⟨Z267,Z3761,Z267,Z267⟩,⟨(R u96 Z1232 96),Z5632,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z7081,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z2836 u115 115) u117 117)⟩,⟨⟨Z492,Z4104,Z492,Z492⟩,⟨Z1380,Z5839,Z1380,Z1380⟩,⟨Z2227,(R (R Z7262 u35 35) u99 99),Z2227,Z2227⟩,Z3041⟩,⟨⟨Z704,Z5039,Z704,Z704⟩,⟨(R u96 Z1549 96),(R Z6252 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),(R (R Z7444 u35 35) u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3228⟩,⟨⟨Z993,Z5239,Z993,Z993⟩,⟨Z1818,Z6620,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R (R Z7735 u35 35) u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3465⟩⟩,⟨⟨⟨Z300,Z3817,Z300,Z300⟩,⟨Z1292,Z5671,Z1292,Z1292⟩,⟨Z2122,Z7124,Z2122,Z2122⟩,(R u113 Z2927 113)⟩,⟨⟨Z518,Z4452,Z518,Z518⟩,⟨(R u32 Z1425 32),Z5883,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),(R Z7306 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3081⟩,⟨⟨Z741,Z5070,Z741,Z741⟩,⟨(R u96 Z1599 96),(R (R Z6313 u35 35) u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),(R (R Z7532 u35 35) u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u68 Z1029 68),Z5266,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1899,(R (R Z6908 u35 35) u99 99),Z1899,Z1899⟩,⟨Z2667,(R (R Z7781 u35 35) u99 99),Z2667,Z2667⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u85 Z1127 85),Z5389,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1973 u118 118),(R (R Z7006 u35 35) u99 99),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u54 Z2737 54)⟩,⟨⟨(R Z379 u4 4),Z3860,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1338,Z5733,Z1338,Z1338⟩,⟨Z2165,(R Z7175 u75 75),Z2165,Z2165⟩,Z2983⟩,⟨⟨Z628,Z4704,Z628,Z628⟩,⟨(R Z1490 u21 21),Z6120,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2314,(R (R (R Z7363 u35 35) u75 75) u99 99),Z2314,Z2314⟩,(R Z3131 u57 57)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5141,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),(R (R Z6500 u35 35) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),(R (R Z7598 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3706,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u85 Z1190 85),Z5558,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2025 u99 99),(R Z7055 u75 75),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z2801⟩,⟨⟨Z471,Z3878,Z471,Z471⟩,⟨Z1357,Z5813,Z1357,Z1357⟩,⟨Z2185,Z7223,Z2185,Z2185⟩,Z3006⟩,⟨⟨Z676,Z4910,Z676,Z676⟩,⟨Z1515,Z6192,Z1515,Z1515⟩,⟨Z2341,(R (R Z7402 u35 35) u99 99),Z2341,Z2341⟩,(R u54 Z3175 54)⟩,⟨⟨(R Z934 u81 81),Z5184,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6576 u35 35) u99 99),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),Z7690,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3436⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3765,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1241 96),Z5636,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z7087,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u54 Z2841 54)⟩,⟨⟨Z500,Z4204,Z500,Z500⟩,⟨Z1395,Z5848,Z1395,Z1395⟩,⟨(R (R Z2239 u75 75) u99 99),Z7271,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,(R Z3049 u115 115)⟩,⟨⟨Z718,Z5058,Z718,Z718⟩,⟨(R u96 Z1559 96),(R (R (R Z6259 u35 35) u75 75) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),(R (R Z7457 u35 35) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3236⟩,⟨⟨(R Z1015 u4 4),Z5247,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1857 68),Z6640,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2557 113),(R (R Z7740 u35 35) u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3495⟩⟩,⟨⟨⟨Z310,Z3824,Z310,Z310⟩,⟨(R Z1302 u81 81),Z5687,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2134,(R (R Z7137 u35 35) u99 99),Z2134,Z2134⟩,(R u113 Z2934 113)⟩,⟨⟨Z522,Z4488,Z522,Z522⟩,⟨(R u32 Z1432 32),Z5942,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),(R Z7313 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3093⟩,⟨⟨Z748,Z5091,Z748,Z748⟩,⟨(R u96 Z1603 96),Z6320,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),(R (R Z7537 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3318⟩,⟨⟨Z1037,Z5284,Z1037,Z1037⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6928 u75 75),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2671,(R (R Z7786 u35 35) u99 99),Z2671,Z2671⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1147 u118 118),Z5453,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1977,Z7036,Z1977,Z1977⟩,(R u54 Z2748 54)⟩,⟨⟨Z389,Z3864,Z389,Z389⟩,⟨Z1342,Z5745,Z1342,Z1342⟩,⟨Z2169,(R Z7182 u75 75),Z2169,Z2169⟩,Z2988⟩,⟨⟨Z645,Z4751,Z645,Z645⟩,⟨Z1499,(R (R Z6136 u35 35) u99 99),Z1499,Z1499⟩,⟨Z2327,(R (R (R Z7368 u35 35) u75 75) u99 99),Z2327,Z2327⟩,Z3147⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5145,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z6520,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2465 48),(R (R Z7603 u35 35) u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3394⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3719,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨(R u32 Z1209 32),Z5597,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),(R Z7065 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2810 u51 51)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3882,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1362,Z5827,Z1362,Z1362⟩,⟨Z2189,Z7241,Z2189,Z2189⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z680,Z4984,Z680,Z680⟩,⟨(R u32 Z1523 32),Z6208,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2345,Z7415,Z2345,Z2345⟩,Z3191⟩,⟨⟨Z967,Z5192,Z967,Z967⟩,⟨Z1750,(R (R Z6590 u35 35) u99 99),Z1750,Z1750⟩,⟨(R u112 Z2484 112),(R (R Z7701 u35 35) u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3445⟩⟩,⟨⟨⟨Z290,Z3773,Z290,Z290⟩,⟨Z1255,Z5648,Z1255,Z1255⟩,⟨Z2083,(R (R Z7098 u35 35) u99 99),Z2083,Z2083⟩,Z2876⟩,⟨⟨Z505,Z4236,Z505,Z505⟩,⟨(R Z1407 u75 75),Z5857,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u48 Z2243 48),Z7291,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3054⟩,⟨⟨Z723,Z5062,Z723,Z723⟩,⟨(R u32 Z1574 32),(R Z6272 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),Z7467,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3260⟩,⟨⟨Z1019,Z5258,Z1019,Z1019⟩,⟨(R u68 Z1863 68),Z6670,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2645,(R (R Z7772 u35 35) u99 99),Z2645,Z2645⟩,Z3512⟩⟩,⟨⟨⟨Z335,Z3832,Z335,Z335⟩,⟨Z1307,Z5701,Z1307,Z1307⟩,⟨Z2141,(R (R Z7142 u35 35) u99 99),Z2141,Z2141⟩,Z2942⟩,⟨⟨(R u3 Z532 3),Z4572,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u96 Z1446 96),Z6044,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),(R Z7324 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3101⟩,⟨⟨(R Z771 u75 75),Z5104,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1607 96),Z6360,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2410 48),Z7580,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3326⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5298,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u54 Z1934 54),(R (R Z6962 u35 35) u99 99),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2675 u115 115),(R (R Z7794 u35 35) u99 99),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3670,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u85 Z1175 85),Z5501,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2002 u35 35),Z7040,(R Z2002 u35 35),(R Z2002 u35 35)⟩,(R u54 (R Z2755 u50 50) 54)⟩,⟨⟨(R u65 Z437 65),Z3870,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1349,Z5760,Z1349,Z1349⟩,⟨Z2176,(R (R Z7193 u35 35) u99 99),Z2176,Z2176⟩,Z2993⟩,⟨⟨Z660,Z4779,Z660,Z660⟩,⟨Z1504,Z6160,Z1504,Z1504⟩,⟨Z2333,(R Z7376 u75 75),Z2333,Z2333⟩,(R Z3155 u117 117)⟩,⟨⟨Z920,Z5160,Z920,Z920⟩,⟨(R u96 Z1656 96),(R (R Z6536 u35 35) u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),Z7611,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3756,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1218 32),Z5623,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z7071,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2823⟩,⟨⟨Z486,Z3886,Z486,Z486⟩,⟨Z1374,Z5834,Z1374,Z1374⟩,⟨Z2208,(R (R Z7257 u35 35) u99 99),Z2208,Z2208⟩,Z3031⟩,⟨⟨Z695,Z5007,Z695,Z695⟩,⟨(R u32 Z1535 32),Z6228,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z7422,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R Z3208 u118 118)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5217,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1760,(R (R Z6597 u35 35) u99 99),Z1760,Z1760⟩,⟨(R u113 Z2508 113),Z7708,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3452⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3810,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1281,Z5654,Z1281,Z1281⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7119 u35 35) u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z2891⟩,⟨⟨Z509,Z4424,Z509,Z509⟩,⟨(R Z1411 u75 75),Z5868,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2254 48),(R Z7299 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3075⟩,⟨⟨Z737,Z5066,Z737,Z737⟩,⟨(R u32 Z1579 32),(R Z6284 u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),Z7498,(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1024,Z5262,Z1024,Z1024⟩,⟨Z1879,Z6704,Z1879,Z1879⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7776 u35 35) u99 99),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3848,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1317,Z5706,Z1317,Z1317⟩,⟨Z2151,Z7148,Z2151,Z2151⟩,Z2962⟩,⟨⟨(R Z591 u4 4),Z4644,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1456 96),Z6076,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2300,(R Z7331 u75 75),Z2300,Z2300⟩,Z3108⟩,⟨⟨(R Z775 u75 75),Z5119,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1631 32),Z6392,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2430 112),(R (R Z7588 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3335⟩,⟨⟨(R u54 Z1108 54),Z5305,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u54 Z1943 54),(R (R Z6983 u35 35) u99 99),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R Z2679 u115 115),Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33638 ok33638)
