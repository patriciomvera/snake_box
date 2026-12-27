import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s23568 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 9371783745845017919518) (lf 2113542) (lf 2113542)) (node (lf 7852171301) (lf 17247649818) (lf 7852171301) (lf 7852171301)) (node (lf 14832853205) (lf 1107963581578231822) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 97316510998665) (lf 9150566940944269787182) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341815) (lf 1157559257807093828) (lf 4228341815) (lf 4228341815)) (node (lf 136354744303784) (lf 747687700647411738) (lf 136354744303784) (lf 136354744303784)) (lf 3178869)) (node (node (lf 270361) (lf 9150666036628746534988) (lf 270361) (lf 270361)) (node (lf 14564270217) (lf 74774038659080) (lf 14564270217) (lf 14564270217)) (node (lf 140204444672215) (lf 9002893903664964468772) (lf 140204444672215) (lf 140204444672215)) (lf 7822257235954015617040)) (node (node (lf 24741897609229) (lf 1157515273583230988) (lf 24741897609229) (lf 24741897609229)) (node (lf 185823505580115) (lf 76973196591116) (lf 185823505580115) (lf 185823505580115)) (node (lf 2105473) (lf 1125993373519167530) (lf 2105473) (lf 2105473)) (lf 8043537106642709839900))) (node (node (node (lf 9740205152083657170950) (lf 9150666011339979096094) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16577454263) (lf 909817295487451172) (lf 16577454263) (lf 16577454263)) (node (lf 14967070927) (lf 7382188054) (lf 14967070927) (lf 14967070927)) (lf 3440961)) (node (node (lf 47830433718279) (lf 8043735278220454035508) (lf 47830433718279) (lf 47830433718279)) (node (lf 17114325167) (lf 17247862866) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574799) (lf 1125991174495322138) (lf 69826572574799) (lf 69826572574799)) (lf 3391869)) (node (node (lf 125356406538405) (lf 9150666041026793046100) (lf 125356406538405) (lf 125356406538405)) (node (lf 128656686547147) (lf 7453367386077380771848) (lf 128656686547147) (lf 128656686547147)) (node (lf 16712114393) (lf 1098968476817408036) (lf 16712114393) (lf 16712114393)) (lf 9372080975723843518480)) (node (node (lf 846771849111306380) (lf 88520215674894) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134155184283844) (lf 909805195020681230) (lf 134155184283844) (lf 134155184283844)) (node (lf 3318163) (lf 1126007667170328644) (lf 3318163) (lf 3318163)) (lf 7527109337371195686940))) (node (node (node (lf 112711552868493) (lf 8043618180232095678508) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622837) (lf 909818394999078950) (lf 16711622837) (lf 16711622837)) (node (lf 1810649) (lf 909818389160312854) (lf 1810649) (lf 1810649)) (lf 3391821)) (node (node (lf 972878685320454280) (lf 9372062982216054931510) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1515681) (lf 141303753916526) (lf 1515681) (lf 1515681)) (node (lf 2007283) (lf 1098989367538040858) (lf 2007283) (lf 2007283)) (lf 6346382602065745772560)) (node (node (lf 22542605918217) (lf 9372081028500401651824) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 1125974681821495304) (lf 121509793849485) (lf 121509793849485)) (node (lf 9372081034555501134042) (lf 909818389697478694) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 7600896311467144855576)) (node (node (lf 855780697969082534) (lf 10804740118) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14564384981) (lf 9224110705267177717774) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 9076897073632771997770) (lf 3244303) (lf 3244303)) (lf 9298140883638609985564))) (node (node (node (lf 9961593105864873598982) (lf 9150666019036560490540) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094124077) (lf 141298653347882) (lf 4094124077) (lf 4094124077)) (node (lf 1876133) (lf 1126007667169984534) (lf 1876133) (lf 1876133)) (lf 3490145)) (node (node (lf 120958896832669) (lf 9372026955618059157562) (lf 120958896832669) (lf 120958896832669)) (node (lf 116561924391109) (lf 639585921259388936) (lf 116561924391109) (lf 116561924391109)) (node (lf 139104664461525) (lf 7453232293481722200100) (lf 139104664461525) (lf 139104664461525)) (lf 8043492064049366286352)) (node (node (lf 1400875) (lf 909815644542287880) (lf 1400875) (lf 1400875)) (node (lf 7583965261) (lf 6125057699778824273932) (lf 7583965261) (lf 7583965261)) (node (lf 1153060609606975676) (lf 882798990956462122) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 6346391615862070296604)) (node (node (lf 11879686313) (lf 17247879190) (lf 11879686313) (lf 11879686313)) (node (lf 67626072694811) (lf 7453367389375915655182) (lf 67626072694811) (lf 67626072694811)) (lf 3244315) (lf 9371729702649489375262)))) (node (node (node (node (lf 1543626759) (lf 9150503881753393463326) (lf 1543626759) (lf 1543626759)) (node (lf 16443220149) (lf 17247879194) (lf 16443220149) (lf 16443220149)) (node (lf 14832804045) (lf 1125977980356362254) (lf 14832804045) (lf 14832804045)) (lf 3244331)) (node (node (lf 3557007385) (lf 9298239972726016966702) (lf 3557007385) (lf 3557007385)) (node (lf 4228309023) (lf 111061479604298) (lf 4228309023) (lf 4228309023)) (node (lf 15772246187) (lf 90165456699418) (lf 15772246187) (lf 15772246187)) (lf 3252619)) (node (node (lf 1319065) (lf 9372062994310682837068) (lf 1319065) (lf 1319065)) (node (lf 13490495625) (lf 7453223270889304653832) (lf 13490495625) (lf 13490495625)) (node (lf 135805995245751) (lf 909817292064899108) (lf 135805995245751) (lf 135805995245751)) (lf 7600977371862391160848)) (node (node (lf 59927477723149) (lf 1157518572118163468) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158341) (lf 738668406630432782) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056881) (lf 9076707919149887209540) (lf 1056881) (lf 1056881)) (lf 9297933718055750565916))) (node (node (node (lf 109961364504713) (lf 9371765736944066543656) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825655833) (lf 90170758889508) (lf 3825655833) (lf 3825655833)) (node (lf 14967038111) (lf 747687700647411734) (lf 14967038111) (lf 14967038111)) (lf 3178821)) (node (node (lf 10256632915856673923078) (lf 9150566944242804670516) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 499761) (lf 17247879250) (lf 499761) (lf 499761)) (node (lf 8523735087) (lf 93465870680090) (lf 8523735087) (lf 8523735087)) (lf 3539325)) (node (node (lf 25841275035655) (lf 9372081013107238862932) (lf 25841275035655) (lf 25841275035655)) (node (lf 44535388921925) (lf 9002893888271801679880) (lf 44535388921925) (lf 44535388921925)) (node (lf 69827377979451) (lf 7231889380094826070054) (lf 69827377979451) (lf 69827377979451)) (lf 7526974227183351070744)) (node (node (lf 25841409253391) (lf 747686058359308302) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254295) (lf 1098956382188814350) (lf 65426915254295) (lf 65426915254295)) (node (lf 3449251) (lf 111057922834506) (lf 3449251) (lf 3449251)) (lf 8855274910680699322396))) (node (node (node (lf 112161729937549) (lf 9298077842039919706156) (lf 112161729937549) (lf 112161729937549)) (node (lf 1531963) (lf 91270270517286) (lf 1531963) (lf 1531963)) (node (lf 1777873) (lf 882798990016725014) (lf 1777873) (lf 1777873)) (lf 3195219)) (node (node (lf 50031738740763) (lf 9298077849736501100602) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105505) (lf 1157562559563251828) (lf 2105505) (lf 2105505)) (node (lf 2007157) (lf 134148203888666) (lf 2007157) (lf 2007157)) (lf 6862891436130552741904)) (node (node (lf 101716168335525) (lf 141304022384673) (lf 101716168335525) (lf 101716168335525)) (node (lf 990906280989769868) (lf 6272532573176966791180) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9298289549712696230074) (lf 9076707902657212792870) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 9150503878454858579992)) (node (node (lf 855780147877691534) (lf 141298384551958) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564368585) (lf 747675608972312590) (lf 14564368585) (lf 14564368585)) (node (lf 3490065) (lf 137447141638226) (lf 3490065) (lf 3490065)) (lf 6862945487022662680606))) (node (node (node (lf 95668115996815) (lf 7600896323561772761134) (lf 95668115996815) (lf 95668115996815)) (node (lf 8389107765) (lf 141298653577258) (lf 8389107765) (lf 8389107765)) (node (lf 974959) (lf 1098989367538040854) (lf 974959) (lf 974959)) (lf 3244397)) (node (node (lf 52228882915351) (lf 8855365009061525962828) (lf 52228882915351) (lf 52228882915351)) (node (lf 14430101705) (lf 747672307484508168) (lf 14430101705) (lf 14430101705)) (node (lf 9298276040563618513076) (lf 9002758795676143108132) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 6862963493724590800912)) (node (node (lf 163831125213227) (lf 88519813742600) (lf 163831125213227) (lf 163831125213227)) (node (lf 7583965201) (lf 9224110704167666089996) (lf 7583965201) (lf 7583965201)) (node (lf 2089087) (lf 9224254835848416624682) (lf 2089087) (lf 2089087)) (lf 6862900449926877265948)) (node (node (lf 16174686377) (lf 141303753916438) (lf 16174686377) (lf 16174686377)) (node (lf 122060556427466) (lf 9002893891570336563214) (lf 122060556427466) (lf 122060556427466)) (lf 3375389) (lf 7527091324072197799966)))) (node (node (node (node (lf 13745036271623) (lf 9298086841542593069086) (lf 13745036271623) (lf 13745036271623)) (node (lf 65424767508503) (lf 137449758998554) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832738461) (lf 9076897040647423164430) (lf 14832738461) (lf 14832738461)) (lf 3391789)) (node (node (lf 151736094523416) (lf 9372080992216517935150) (lf 151736094523416) (lf 151736094523416)) (node (lf 12819325111) (lf 141300801060938) (lf 12819325111) (lf 12819325111)) (node (lf 62129722466349) (lf 1125990074983677978) (lf 62129722466349) (lf 62129722466349)) (lf 3473785)) (node (node (lf 1315079681447624741) (lf 9150666037728258162766) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 181424653697099) (lf 9224110701968642834440) (lf 181424653697099) (lf 181424653697099)) (node (lf 1117028513516011702) (lf 90167201906724) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 8043708236831480463376)) (node (node (lf 103915460059301) (lf 88520081948684) (lf 103915460059301) (lf 103915460059301)) (node (lf 6241820741) (lf 78070828679182) (lf 6241820741) (lf 6241820741)) (node (lf 2105585) (lf 1098986069003223108) (lf 2105585) (lf 2105585)) (lf 7600842270470639566876))) (node (node (node (lf 1155085) (lf 7527055302971760164908) (lf 1155085) (lf 1155085)) (node (lf 8120639529) (lf 1157559255659610148) (lf 8120639529) (lf 8120639529)) (node (lf 761945) (lf 90165456699414) (lf 761945) (lf 761945)) (lf 3293509)) (node (node (lf 1253401) (lf 9297996782744185028662) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 141304022384722) (lf 1564849) (lf 1564849)) (node (lf 1974385) (lf 107759387836442) (lf 1974385) (lf 1974385)) (lf 3539327)) (node (node (lf 3154436103) (lf 9298239994716249522262) (lf 3154436103) (lf 3154436103)) (node (lf 42336231399437) (lf 909801898767892488) (lf 42336231399437) (lf 42336231399437)) (node (lf 1702428837122097210) (lf 9076563787469136674854) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 8043492068447412797464)) (node (node (lf 61026049777679) (lf 909815644944941070) (lf 61026049777679) (lf 61026049777679)) (node (lf 16577716439) (lf 6272631653468280750094) (lf 16577716439) (lf 16577716439)) (node (lf 3178761) (lf 1126010965704982602) (lf 3178761) (lf 3178761)) (lf 8043681221830785957916))) (node (node (node (lf 17043571204103) (lf 9371873825534146887724) (lf 17043571204103) (lf 17043571204103)) (node (lf 12685107371) (lf 1157559255793827878) (lf 12685107371) (lf 12685107371)) (node (lf 1712289) (lf 93465870680086) (lf 1712289) (lf 1712289)) (lf 3342675)) (node (node (lf 1270064576834289691) (lf 8043744288718243676218) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1459212463857270853) (lf 630578720125583368) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1675405039931916340) (lf 135247849947162) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 7895909104260166680592)) (node (node (lf 11879653543) (lf 725157614459142152) (lf 11879653543) (lf 11879653543)) (node (lf 61028197556239) (lf 639588120282644492) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329366109) (lf 1098969576328806438) (lf 68727329366109) (lf 68727329366109)) (lf 8043744270026546003992)) (node (node (lf 7583703085) (lf 107760797122582) (lf 7583703085) (lf 7583703085)) (node (lf 16711884953) (lf 9076545759876487626766) (lf 16711884953) (lf 16711884953)) (node (lf 3293461) (lf 1126035154961088594) (lf 3293461) (lf 3293461)) (lf 8043555122140730982430))) (node (node (node (lf 113261375897743) (lf 9298077843139431333934) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685107373) (lf 909834887673495620) (lf 12685107373) (lf 12685107373)) (node (lf 15369576617) (lf 135247849734166) (lf 15369576617) (lf 15369576617)) (lf 3285391)) (node (node (lf 86441664369572614550798350) (lf 9298113888429124780108) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1646665) (lf 74772293795848) (lf 1646665) (lf 1646665)) (node (lf 2023543) (lf 7453250307880231714852) (lf 2023543) (lf 2023543)) (lf 9297933711458680799248)) (node (node (lf 129205167038635) (lf 1125988426656464904) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448465) (lf 9002758782482003574796) (lf 14027448465) (lf 14027448465)) (node (lf 69826975227999) (lf 9002920928561263624234) (lf 69826975227999) (lf 69826975227999)) (lf 7822131141761518780444)) (node (node (lf 1990837) (lf 91270269943834) (lf 1990837) (lf 1990837)) (node (lf 137453853434058) (lf 909805197302775822) (lf 137453853434058) (lf 137453853434058)) (lf 3490079) (lf 7527109338470707314718)))) (node (node (node (node (lf 40134926016521) (lf 8855419026968287068190) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416639143) (lf 765702107411333156) (lf 12416639143) (lf 12416639143)) (node (lf 6376087583) (lf 107756703137814) (lf 6376087583) (lf 6376087583)) (lf 3522875)) (node (node (lf 17044108140551) (lf 8043618184630142189620) (lf 17044108140551) (lf 17044108140551)) (node (lf 12819292335) (lf 1157562556744679498) (lf 12819292335) (lf 12819292335)) (node (lf 1639371844329504812) (lf 91266713174042) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3219847)) (node (node (lf 99517413531813) (lf 8043744303011894837332) (lf 99517413531813) (lf 99517413531813)) (node (lf 129206509478091) (lf 9002758780282980319240) (lf 129206509478091) (lf 129206509478091)) (node (lf 13872528070710259286072) (lf 1125990074984054820) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 9371927853336512643088)) (node (node (lf 6936768500368374268044) (lf 88520082178060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1098999269854716100) (lf 1107963581577740302) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3227907) (lf 1098986069003436100) (lf 3227907) (lf 3227907)) (lf 6863008536317934354460))) (node (node (node (lf 42334217805837) (lf 9371729710346070769708) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639129) (lf 765703206922960934) (lf 12416639129) (lf 12416639129)) (node (lf 1827037) (lf 1107975676205760534) (lf 1827037) (lf 1827037)) (lf 3244363)) (node (node (lf 101165808427144) (lf 9298140897932261146678) (lf 101165808427144) (lf 101165808427144)) (node (lf 1548465) (lf 137449758998636) (lf 1548465) (lf 1548465)) (node (lf 13577380161132188794928) (lf 1126007667169984538) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 7526956208386795044880)) (node (node (lf 11678318759) (lf 9372026973210245202010) (lf 11678318759) (lf 11678318759)) (node (lf 100344237589254090412032012) (lf 1098953083654389768) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139105067163835) (lf 882796793812254758) (lf 139105067163835) (lf 139105067163835)) (lf 8043591147639215128600)) (node (node (lf 105015105904807) (lf 1098966829294845966) (lf 105015105904807) (lf 105015105904807)) (node (lf 8120901717) (lf 738668411462385678) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 1126010965705195594) (lf 3244301) (lf 3244301)) (lf 9371864809538799108124))) (node (node (node (lf 43433863667727) (lf 9371900847131911159852) (lf 43433863667727) (lf 43433863667727)) (node (lf 138001528610987) (lf 1157532867782803498) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990891) (lf 107759387836438) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 6241361947) (lf 9150566947541339553850) (lf 6241361947) (lf 6241361947)) (node (lf 117111747322053) (lf 7231763262812585050120) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104933028069) (lf 137447141654554) (lf 139104933028069) (lf 139104933028069)) (lf 9371648630159615164432)) (node (node (lf 11879653541) (lf 747686057956655112) (lf 11879653541) (lf 11879653541)) (node (lf 13893197967) (lf 76971317084172) (lf 13893197967) (lf 13893197967)) (node (lf 114852675792886373586534460) (lf 1098969576329035814) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 9372026936926361485336)) (node (node (lf 11879702701) (lf 10805198870) (lf 11879702701) (lf 11879702701)) (node (lf 52232909905947) (lf 765690009226657806) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408153) (lf 1126034055449444462) (lf 3408153) (lf 3408153)) (lf 7600842271570151194654))) (node (node (node (lf 82209907429036952849072140) (lf 9298086850338686091310) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091061) (lf 107762944933956) (lf 16980091061) (lf 16980091061)) (node (lf 16711753897) (lf 135247849947158) (lf 16711753897) (lf 16711753897)) (lf 3457393)) (node (node (lf 999903581619609742) (lf 9298122895628379537484) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1646789) (lf 765686706262458376) (lf 1646789) (lf 1646789)) (node (lf 8523800663) (lf 7453367401470543560740) (lf 8523800663) (lf 8523800663)) (lf 6862999522521609830416)) (node (node (lf 128655344107691) (lf 141296639590412) (lf 128655344107691) (lf 128655344107691)) (node (lf 16174948553) (lf 9076680866765797359628) (lf 16174948553) (lf 16174948553)) (node (lf 1153061709118619870) (lf 1098971775352061994) (lf 1153061709118619870) (lf 1153061709118619870)) (lf 9150296715071022415900)) (node (node (lf 1990843) (lf 107762944606234) (lf 1990843) (lf 1990843)) (node (lf 6241869853) (lf 9224281842053018107918) (lf 6241869853) (lf 6241869853)) (lf 3227941) (lf 8043618172535514284062))))) (node (node (node (node (node (lf 1006706695) (lf 8043681222930297585694) (lf 1006706695) (lf 1006706695)) (node (lf 12416622757) (lf 10805411866) (lf 12416622757) (lf 12416622757)) (node (lf 14832853197) (lf 78072708431886) (lf 14832853197) (lf 14832853197)) (lf 3424553)) (node (node (lf 7674566190327676371080) (lf 9298140893534214635566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228341807) (lf 1157560357318737988) (lf 4228341807) (lf 4228341807)) (node (lf 136355549610152) (lf 765702099425329178) (lf 136355549610152) (lf 136355549610152)) (lf 3277173)) (node (node (lf 270353) (lf 9298239989218691383372) (lf 270353) (lf 270353)) (node (lf 1646729) (lf 74774172876808) (lf 1646729) (lf 1646729)) (node (lf 140204444672183) (lf 9076680879959936892964) (lf 140204444672183) (lf 140204444672183)) (lf 8043618164838932889616)) (node (node (lf 59926403964965) (lf 747686058225090572) (lf 59926403964965) (lf 59926403964965)) (node (lf 185823505596499) (lf 1107962482066604044) (lf 185823505596499) (lf 185823505596499)) (node (lf 1056895) (lf 909834882371895364) (lf 1056895) (lf 1056895)) (lf 7527046286976412385308))) (node (node (node (lf 110512261177481) (lf 9298239963929923944478) (lf 110512261177481) (lf 110512261177481)) (node (lf 16577388711) (lf 1157536165915082788) (lf 16577388711) (lf 16577388711)) (node (lf 17114587355) (lf 134148203429910) (lf 17114587355) (lf 17114587355)) (lf 3506497)) (node (node (lf 30238650327047) (lf 8855392017465150701620) (lf 30238650327047) (lf 30238650327047)) (node (lf 516153) (lf 7382646817) (lf 516153) (lf 516153)) (node (lf 69826572574767) (lf 882798990016725018) (lf 69826572574767) (lf 69826572574767)) (lf 3416479)) (node (node (lf 125356406571173) (lf 9298239993616737894484) (lf 125356406571173) (lf 125356406571173)) (node (lf 128657491853515) (lf 882780299258789896) (lf 128657491853515) (lf 128657491853515)) (node (lf 9445854497302812229816) (lf 1107975676206366756) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 5829873772398985314328)) (node (node (lf 846773498580074636) (lf 141296773808142) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1098999269854716100) (lf 78070828711950) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3326211) (lf 9076897070334237114436) (lf 3326211) (lf 3326211)) (lf 7822257242551085383708))) (node (node (node (lf 112711552966797) (lf 8043699245025388494892) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416524441) (lf 1157536166049300518) (lf 12416524441) (lf 12416524441)) (node (lf 1810641) (lf 91264968343574) (lf 1810641) (lf 1810641)) (lf 3457357)) (node (node (lf 32437673631771) (lf 9372080996614564446262) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105529) (lf 137449758998638) (lf 2105529) (lf 2105529)) (node (lf 16846348531) (lf 1107996566926999578) (lf 16846348531) (lf 16846348531)) (lf 6420169578360718196752)) (node (node (lf 10920724719606218145800) (lf 10805583898) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 121509793800333) (lf 639588114377064460) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372081034555501134010) (lf 909818391442309158) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 8043618169236979400728)) (node (node (lf 792729753094504590) (lf 90170758299670) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14564384969) (lf 6272640660667535507470) (lf 14564384969) (lf 14564384969)) (node (lf 3408145) (lf 7382859858) (lf 3408145) (lf 3408145)) (lf 9371927859933582409756))) (node (node (node (lf 113810124972175) (lf 9298239971626505338924) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124061) (lf 93469293772842) (lf 4094124061) (lf 4094124061)) (node (lf 16443547845) (lf 111056177938454) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 990895282853224588) (lf 9298276008120105762874) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125358017413317) (lf 9076437670186895654920) (lf 125358017413317) (lf 125358017413317)) (node (lf 139104664461493) (lf 747687703600218148) (lf 139104664461493) (lf 139104664461493)) (lf 9297870661063897497616)) (node (node (lf 32438747504683) (lf 88519813513224) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448785) (lf 6272631652368769122316) (lf 5436448785) (lf 5436448785)) (node (lf 9445872513900345000124) (lf 882798992835510314) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 6420178592157042720796)) (node (node (lf 11879686289) (lf 134151224066070) (lf 11879686289) (lf 11879686289)) (node (lf 67626072629275) (lf 882783597793673230) (lf 67626072629275) (lf 67626072629275)) (lf 3277083) (lf 6862999530218191224862)))) (node (node (node (node (lf 2617368583) (lf 9298077834343338311710) (lf 2617368583) (lf 2617368583)) (node (lf 16443154597) (lf 134151224066074) (lf 16443154597) (lf 16443154597)) (node (lf 16980353237) (lf 1098956382189502478) (lf 16980353237) (lf 16980353237)) (lf 3260715)) (node (node (lf 5704491033) (lf 9372026949020989390894) (lf 5704491033) (lf 5704491033)) (node (lf 4228243487) (lf 111061479817290) (lf 4228243487) (lf 4228243487)) (node (lf 137454725709994) (lf 90167201529882) (lf 137454725709994) (lf 137454725709994)) (lf 3408249)) (node (node (lf 1319057) (lf 9372081008709192351820) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 738665111182671880) (lf 1663051) (lf 1663051)) (node (lf 140204310192311) (lf 9002920925262728740900) (lf 140204310192311) (lf 140204310192311)) (lf 8043699229632225706000)) (node (node (lf 90671650296583557193433100) (lf 882794047046451212) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5704933445) (lf 747675606019391502) (lf 5704933445) (lf 5704933445)) (node (lf 2105599) (lf 9224281871739832057924) (lf 2105599) (lf 2105599)) (lf 9371720694350722990108))) (node (node (node (lf 109962438246537) (lf 8043618178033072422952) (lf 109962438246537) (lf 109962438246537)) (node (lf 3825639449) (lf 141298250907684) (lf 3825639449) (lf 3825639449)) (node (lf 17114587343) (lf 765702099425329174) (lf 17114587343) (lf 17114587343)) (lf 3195205)) (node (node (lf 10256777031044749778950) (lf 9298140896832749518900) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 96718788214909369626001440) (lf 141303619682386) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 7449731119) (lf 1098971775351734298) (lf 7449731119) (lf 7449731119)) (lf 3359103)) (node (node (lf 3154452519) (lf 9298140915524447191126) (lf 3154452519) (lf 3154452519)) (node (lf 59928820162635) (lf 9076680864566774104072) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727731871803) (lf 765703201621360678) (lf 68727731871803) (lf 68727731871803)) (lf 8043483061248158040088)) (node (node (lf 61026049810471) (lf 1157516373229092878) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426781003799) (lf 1107963581577773070) (lf 65426781003799) (lf 65426781003799)) (node (lf 3482023) (lf 111058057052234) (lf 3482023) (lf 3482023)) (lf 9150422815860589019164))) (node (node (node (lf 112161730035853) (lf 9371864818334892130348) (lf 112161730035853) (lf 112161730035853)) (node (lf 67623924883483) (lf 141298385125414) (lf 67623924883483) (lf 67623924883483)) (node (lf 2105561) (lf 909820588183601174) (lf 2105561) (lf 2105561)) (lf 3227987)) (node (node (lf 1270046982769180699) (lf 9371864826031473524794) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9445588753034933305504) (lf 1126035157578367094) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68727597867093) (lf 135247849734170) (lf 68727597867093) (lf 68727597867093)) (lf 7526974222785304559632)) (node (node (lf 92919941079177) (lf 137449759055994) (lf 92919941079177) (lf 92919941079177)) (node (lf 990906280989720716) (lf 7453124193896525578252) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9372076526007534436538) (lf 9224281855247157641254) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 9371864807339775852568)) (node (node (lf 3288719377) (lf 93469293232150) (lf 3288719377) (lf 3288719377)) (node (lf 16711885013) (lf 747675610717143054) (lf 16711885013) (lf 16711885013)) (node (lf 3522833) (lf 134148204118098) (lf 3522833) (lf 3522833)) (lf 8043537107742221467678))) (node (node (node (lf 113260302041231) (lf 8043618181331607306286) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107757) (lf 1157559256062263338) (lf 8389107757) (lf 8389107757)) (node (lf 909351) (lf 7248429078) (lf 909351) (lf 909351)) (lf 3260781)) (node (node (lf 34636696870927) (lf 9150512914241415659596) (lf 34636696870927) (lf 34636696870927)) (node (lf 1687752) (lf 765686706262425608) (lf 1687752) (lf 1687752)) (node (lf 9150688575524852891828) (lf 9076545771971115532324) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 7527046280379342618640)) (node (node (lf 163831125229611) (lf 141296371875848) (lf 163831125229611) (lf 163831125229611)) (node (lf 14027448525) (lf 7231871351402665394188) (lf 14027448525) (lf 14027448525)) (node (lf 69827243729007) (lf 909820588720734250) (lf 69827243729007) (lf 69827243729007)) (lf 7379409283991684235292)) (node (node (lf 12550856885) (lf 137449758998550) (lf 12550856885) (lf 12550856885)) (node (lf 137453853442267) (lf 9076680867865308987406) (lf 137453853442267) (lf 137453853442267)) (lf 3391773) (lf 8043600158137004769310)))) (node (node (node (node (lf 22541666164743) (lf 9371873817837565493278) (lf 22541666164743) (lf 22541666164743)) (node (lf 65425170161687) (lf 141304022384666) (lf 65425170161687) (lf 65425170161687)) (node (lf 16980353181) (lf 90162369609750) (lf 16980353181) (lf 16980353181)) (lf 3506477)) (node (node (lf 151738242007064) (lf 7822239241346715402292) (lf 151738242007064) (lf 151738242007064)) (node (lf 12819325103) (lf 1157559258209747018) (lf 12819325103) (lf 12819325103)) (node (lf 68726792233005) (lf 882796790993436698) (lf 68726792233005) (lf 68726792233005)) (lf 3506553)) (node (node (lf 160531650773029) (lf 9298239990318203011150) (lf 160531650773029) (lf 160531650773029)) (node (lf 181425459003467) (lf 7231871349203642138632) (lf 181425459003467) (lf 181425459003467)) (node (lf 1144050111280234678) (lf 90167336124452) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 8043735258429244735504)) (node (node (lf 95119232770189) (lf 141296640081932) (lf 95119232770189) (lf 95119232770189)) (node (lf 7852433477) (lf 78072573509646) (lf 7852433477) (lf 7852433477)) (node (lf 3162371) (lf 1107993268392181828) (lf 3162371) (lf 3162371)) (lf 6862999529118679597084))) (node (node (node (lf 24740957921293) (lf 7600842279266732589100) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639513) (lf 1157560355171254308) (lf 8120639513) (lf 8120639513)) (node (lf 1056857) (lf 90167201529878) (lf 1056857) (lf 1056857)) (lf 3342661)) (node (node (lf 1677910025) (lf 9371846809433940754486) (lf 1677910025) (lf 1677910025)) (node (lf 1564833) (lf 17247879276) (lf 1564833) (lf 1564833)) (node (lf 62129856946257) (lf 107759522054170) (lf 62129856946257) (lf 62129856946257)) (lf 5756068777307456864272)) (node (node (lf 10846928735012546469894) (lf 9372026971011221946454) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 59929625469003) (lf 909801898902110216) (lf 59929625469003) (lf 59929625469003)) (node (lf 1702429936633724986) (lf 7453367402570055188518) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 7527046284777389129752)) (node (node (lf 97318524510375) (lf 88520216166414) (lf 97318524510375) (lf 97318524510375)) (node (lf 135254830153943) (lf 7231862345302922264590) (lf 135254830153943) (lf 135254830153943)) (node (lf 3211529) (lf 111058057265226) (lf 3211529) (lf 3211529)) (lf 7822338307344378200092))) (node (node (node (lf 25840603766799) (lf 8043735273822407524396) (lf 25840603766799) (lf 25840603766799)) (node (lf 16845873339) (lf 1157560355305472038) (lf 16845873339) (lf 16845873339)) (node (lf 9445732885817342951584) (lf 1107978974740693014) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359067)) (node (node (lf 1286173) (lf 9298122885732774887482) (lf 1286173) (lf 1286173)) (node (lf 178125984563269) (lf 9002641686692668473352) (lf 178125984563269) (lf 178125984563269)) (node (lf 1675407238955171892) (lf 137447141638170) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 8043483056850111528976)) (node (node (lf 101716168335497) (lf 88519813021704) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448523) (lf 9076437672385918910476) (lf 14027448523) (lf 14027448523)) (node (lf 68727329366077) (lf 1107976775717765158) (lf 68727329366077) (lf 68727329366077)) (lf 9298140881439586730008)) (node (node (lf 3288670225) (lf 141300398063638) (lf 3288670225) (lf 3288670225)) (node (lf 1794139) (lf 9224119712466432475150) (lf 1794139) (lf 1794139)) (node (lf 3326229) (lf 134148204118124) (lf 3326229) (lf 3326229)) (lf 9297933719155262193694))) (node (node (node (lf 1187857) (lf 9371864819434403758126) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 1157536168062566468) (lf 12685107357) (lf 12685107357)) (node (lf 16712081609) (lf 137447141425174) (lf 16712081609) (lf 16712081609)) (lf 3309935)) (node (node (lf 86441664369572614550765582) (lf 9371900864724097204300) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 48933166948361) (lf 74774172844040) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523817079) (lf 765702102109732900) (lf 8523817079) (lf 8523817079)) (lf 9371720687753653223440)) (node (node (lf 129205167055019) (lf 1157562552315494408) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432137) (lf 765688907970199564) (lf 14027432137) (lf 14027432137)) (node (lf 115457138711704186634616894) (lf 9076707904856236048426) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 7895918118056491204636)) (node (node (lf 1532087) (lf 141298384551962) (lf 1532087) (lf 1532087)) (node (lf 6241869909) (lf 909805197436993550) (lf 6241869909) (lf 6241869909)) (lf 3522847) (lf 7600896314765679738910)))) (node (node (node (node (lf 9740061028098951421958) (lf 9150566932148176764958) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 16577405111) (lf 1157518573728776228) (lf 16577405111) (lf 16577405111)) (node (lf 8523604055) (lf 111055640674326) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 30238650343447) (lf 7822338320538517733428) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 7248429089) (lf 12819292319) (lf 12819292319)) (node (lf 1639378441399271468) (lf 91266847391770) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3244411)) (node (node (lf 125905692598437) (lf 8855419056655101018196) (lf 125905692598437) (lf 125905692598437)) (node (lf 129207314784459) (lf 7231889363602151653384) (lf 129207314784459) (lf 129207314784459)) (node (lf 13872528070710125068344) (lf 90167336337444) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 9150666003643397701648)) (node (node (lf 846773498580123812) (lf 141296640311308) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120960776315076) (lf 738668406630465550) (lf 120960776315076) (lf 120960776315076)) (node (lf 3252619) (lf 1107993268392394820) (lf 3252619) (lf 3252619)) (lf 8043600157037493141532))) (node (node (node (lf 1207006483456327693) (lf 7822230229749414133804) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16711622839) (lf 1157518573862993958) (lf 16711622839) (lf 16711622839)) (node (lf 1827025) (lf 1125990074983677974) (lf 1827025) (lf 1827025)) (lf 3260747)) (node (node (lf 118757994471560) (lf 9150666024534118629430) (lf 118757994471560) (lf 118757994471560)) (node (lf 1548449) (lf 141304022384748) (lf 1548449) (lf 1548449)) (node (lf 140753663295664) (lf 111056177938458) (lf 140753663295664) (lf 140753663295664)) (lf 7822104113566684741648)) (node (node (lf 12215189671) (lf 9372081016405773746266) (lf 12215189671) (lf 12215189671)) (node (lf 100344827939109294114897932) (lf 1107960283043348488) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140204578791643) (lf 9002893904764476096550) (lf 140204578791643) (lf 140204578791643)) (lf 9297969744653746339864)) (node (node (lf 96218744414351) (lf 1107974028549603342) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973385241) (lf 738668411596603406) (lf 5973385241) (lf 5973385241)) (node (lf 3293453) (lf 1098989367538335818) (lf 3293453) (lf 3293453)) (lf 8043735265026314502172))) (node (node (node (lf 9961448981879765196806) (lf 8855419034664868462636) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16845856939) (lf 909820594022334506) (lf 16845856939) (lf 16845856939)) (node (lf 16242262244) (lf 107759522054166) (lf 16242262244) (lf 16242262244)) (lf 3408225)) (node (node (lf 85837127663781805736280076) (lf 9298140900131284402234) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907840344261) (lf 7453124191697502322696) (lf 125907840344261) (lf 125907840344261)) (node (lf 139104933028053) (lf 1126035154961088538) (lf 139104933028053) (lf 139104933028053)) (lf 6346391609265000529936)) (node (node (lf 12416524453) (lf 765700456466169864) (lf 12416524453) (lf 12416524453)) (node (lf 14966972559) (lf 76973061914636) (lf 14966972559) (lf 14966972559)) (node (lf 139105067245757) (lf 9076897053841562697766) (lf 139105067245757) (lf 139105067245757)) (lf 9298275989428408090648)) (node (node (lf 11879702697) (lf 10805411862) (lf 11879702697) (lf 11879702697)) (node (lf 52232909840411) (lf 765690009360875534) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424537) (lf 1126035154961088622) (lf 3424537) (lf 3424537)) (lf 8043564129339985739806))) (node (node (node (lf 82209907429036952849072136) (lf 9371873826633658515502) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12684992669) (lf 141300398391364) (lf 12684992669) (lf 12684992669)) (node (lf 136355549839560) (lf 137447141638166) (lf 136355549839560) (lf 136355549839560)) (lf 3482023)) (node (node (lf 1318945) (lf 8855419052257054507084) (lf 1318945) (lf 1318945)) (node (lf 13490495625) (lf 882780298318921736) (lf 13490495625) (lf 13490495625)) (node (lf 8523800631) (lf 882795692421578788) (lf 8523800631) (lf 8523800631)) (lf 7822230214356251344912)) (node (node (lf 128655344124075) (lf 88520081489932) (lf 128655344124075) (lf 128655344124075)) (node (lf 14027399313) (lf 909804096046317580) (lf 14027399313) (lf 14027399313)) (node (lf 9445881521099733975230) (lf 1107978974741020714) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 9297870667660967264284)) (node (node (lf 133053390700724) (lf 111061479538714) (lf 133053390700724) (lf 133053390700724)) (node (lf 6241820701) (lf 78072574001166) (lf 6241820701) (lf 6241820701)) (lf 3260709) (lf 8855274911780210950174))))) (node (node (node (node (node (lf 1543577607) (lf 7600977379558972555294) (lf 1543577607) (lf 1543577607)) (node (lf 16443187381) (lf 17247862810) (lf 16443187381) (lf 16443187381)) (node (lf 16980353243) (lf 1098956382189486094) (lf 16980353243) (lf 16980353243)) (lf 3457321)) (node (node (lf 7674638256168252850312) (lf 9371927869829187059758) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341791) (lf 1126007669787672644) (lf 4228341791) (lf 4228341791)) (node (lf 16846250187) (lf 882795691481792538) (lf 16846250187) (lf 16846250187)) (lf 3309941)) (node (node (lf 1319071) (lf 9372026965513663807564) (lf 1319071) (lf 1319071)) (node (lf 14027399365) (lf 6125057697579801018376) (lf 14027399365) (lf 14027399365)) (node (lf 136905775308983) (lf 9224254832549881741348) (lf 136905775308983) (lf 136905775308983)) (lf 9297996761853464100880)) (node (node (lf 59926403964941) (lf 1157516373094875148) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 1098955282677874700) (lf 1744981) (lf 1744981)) (node (lf 1056893) (lf 909834884116725828) (lf 1056893) (lf 1056893)) (lf 7822194192156302082076))) (node (node (node (lf 110512261243017) (lf 9372026940224896368670) (lf 110512261243017) (lf 110512261243017)) (node (lf 135802505322663) (lf 90170758676516) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038159) (lf 135247849275414) (lf 14967038159) (lf 14967038159)) (lf 3522881)) (node (node (lf 47830836371463) (lf 9298113875234985246772) (lf 47830836371463) (lf 47830836371463)) (node (lf 516145) (lf 10805428306) (lf 516145) (lf 516145)) (node (lf 62129856700463) (lf 909820588183601178) (lf 62129856700463) (lf 62129856700463)) (lf 3473789)) (node (node (lf 1368103) (lf 9372026969911710318676) (lf 1368103) (lf 1368103)) (node (lf 128657491869899) (lf 882780301003620360) (lf 128657491869899) (lf 128657491869899)) (node (lf 2056315) (lf 1125990074984284196) (lf 2056315) (lf 2056315)) (lf 6346382606463792283672)) (node (node (lf 1433647) (lf 88520215707662) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 78072573542414) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 9224471022924181962820) (lf 3350935) (lf 3350935)) (lf 7896044218846057807900))) (node (node (node (lf 94568470151309) (lf 8855355984270085161004) (lf 94568470151309) (lf 94568470151309)) (node (lf 16711622825) (lf 91270270304294) (lf 16711622825) (lf 16711622825)) (node (lf 2105565) (lf 91266847391766) (lf 2105565) (lf 2105565)) (lf 3490125)) (node (node (lf 50029859676187) (lf 8043681238323460374586) (lf 50029859676187) (lf 50029859676187)) (node (lf 1450145) (lf 141304022384750) (lf 1450145) (lf 1450145)) (node (lf 2023667) (lf 7248429082) (lf 2023667) (lf 2023667)) (lf 6641530507245635469328)) (node (node (lf 10920724719606218129416) (lf 93469293944874) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 990906280989769924) (lf 6051171644292049518604) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9372081034555501002938) (lf 909818391576526886) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 7822338305145354944536)) (node (node (lf 855780697969082510) (lf 141298250317846) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 16711885015) (lf 7231871352502177021966) (lf 16711885015) (lf 16711885015)) (node (lf 3440913) (lf 134148204101714) (lf 3440913) (lf 3440913)) (lf 9372026939125384740892))) (node (node (node (lf 113811198713999) (lf 9372026947921477763116) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107771) (lf 141298653560874) (lf 8389107771) (lf 8389107771)) (node (lf 16443547813) (lf 111057922768918) (lf 16443547813) (lf 16443547813)) (lf 3539297)) (node (node (lf 17044242358287) (lf 9371864833728054919240) (lf 17044242358287) (lf 17044242358287)) (node (lf 125358554284229) (lf 9224011622776840503304) (lf 125358554284229) (lf 125358554284229)) (node (lf 139104664330421) (lf 747687705345048612) (lf 139104664330421) (lf 139104664330421)) (lf 9371657637358869921808)) (node (node (lf 1342104577880981547) (lf 88519813726216) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7583965257) (lf 738667310205927436) (lf 7583965257) (lf 7583965257)) (node (lf 1153060609606779068) (lf 9002893906963499352106) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 6641539521041959993372)) (node (node (lf 16174686381) (lf 141303619682326) (lf 16174686381) (lf 16174686381)) (node (lf 104576584825608357357895706) (lf 882783599538503694) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293467) (lf 7822230222052832739358)))) (node (node (node (node (lf 2617434119) (lf 8043708244528061857822) (lf 2617434119) (lf 2617434119)) (node (lf 1098981675520925860) (lf 135250735710234) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832803997) (lf 1107963581578461198) (lf 14832803997) (lf 14832803997)) (lf 3309867)) (node (node (lf 5704687641) (lf 9298276001523035996206) (lf 5704687641) (lf 5704687641)) (node (lf 8523341871) (lf 141300801044554) (lf 8523341871) (lf 8523341871)) (node (lf 68727060930637) (lf 90167335747610) (lf 68727060930637) (lf 68727060930637)) (lf 3424633)) (node (node (lf 1351717) (lf 8855392031758801862734) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 738665113061720072) (lf 50033081294923) (lf 50033081294923)) (node (lf 1144050661371822294) (lf 9076707901557701165092) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 9298077826646756917264)) (node (node (lf 90673421238059478307651596) (lf 1157532865769537548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7852433491) (lf 882783596853772302) (lf 7852433491) (lf 7852433491)) (node (lf 2105597) (lf 107759387951172) (lf 2105597) (lf 2105597)) (lf 6862972507520915324956))) (node (node (node (lf 109962438312073) (lf 8855355982071061905448) (lf 109962438312073) (lf 109962438312073)) (node (lf 8120639541) (lf 90170758905892) (lf 8120639541) (lf 8120639541)) (node (lf 14966972575) (lf 882795691481792534) (lf 14966972575) (lf 14966972575)) (lf 3227973)) (node (node (lf 10256777044238889312262) (lf 9372026952319524274228) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564861) (lf 141303753916498) (lf 1564861) (lf 1564861)) (node (lf 69826438094895) (lf 909834881834975258) (lf 69826438094895) (lf 69826438094895)) (lf 3383707)) (node (node (lf 3691323431) (lf 9371927891819419615318) (lf 3691323431) (lf 3691323431)) (node (lf 51132458688581) (lf 9224254817156718952456) (lf 51132458688581) (lf 51132458688581)) (node (lf 69827243499579) (lf 765703203500408870) (lf 69827243499579) (lf 69827243499579)) (lf 6862900447727854010392)) (node (node (lf 61026049810447) (lf 765700456868823054) (lf 61026049810447) (lf 61026049810447)) (node (lf 65427317907479) (lf 1125977980355690510) (lf 65427317907479) (lf 65427317907479)) (node (lf 3514795) (lf 1098989367538106442) (lf 3514795) (lf 3514795)) (lf 9297996768450533867548))) (node (node (node (lf 918828892453732493) (lf 8855364991469339918380) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11585104751533025091626) (lf 91270270533670) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1777825) (lf 93463991631894) (lf 1777825) (lf 1777825)) (lf 3277139)) (node (node (lf 1270064574955225115) (lf 8043708259921224646714) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1613893) (lf 1157562559697469558) (lf 1613893) (lf 1613893)) (node (lf 68727597867061) (lf 7382859802) (lf 68727597867061) (lf 68727597867061)) (lf 7600761199080276983824)) (node (node (lf 11342766245) (lf 725156514947497992) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 639588118403596300) (lf 1695823) (lf 1695823)) (node (lf 2072701) (lf 91266713534502) (lf 2072701) (lf 2072701)) (lf 8043735262827291246616)) (node (node (lf 3288703017) (lf 141298653020182) (lf 3288703017) (lf 3288703017)) (node (lf 14564368537) (lf 747675610851360782) (lf 14564368537) (lf 14564368537)) (node (lf 3178773) (lf 135247849963602) (lf 3178773) (lf 3178773)) (lf 6862963501421172195358))) (node (node (node (lf 113261375783055) (lf 8043699246124900122670) (lf 113261375783055) (lf 113261375783055)) (node (lf 8389107741) (lf 1157560355573907498) (lf 8389107741) (lf 8389107741)) (node (lf 974887) (lf 7382646806) (lf 974887) (lf 974887)) (lf 3309933)) (node (node (lf 52228882915343) (lf 9298086866831360507980) (lf 52228882915343) (lf 52228882915343)) (node (lf 1753288) (lf 882780298318888968) (lf 1753288) (lf 1753288)) (node (lf 9298262528114529304756) (lf 9224119724561060380708) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 7600833256674315042832)) (node (node (lf 102816082665643) (lf 1157559253780561928) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448521) (lf 7453232280287582666764) (lf 14027448521) (lf 14027448521)) (node (lf 69827243663455) (lf 909820590465564714) (lf 69827243663455) (lf 69827243663455)) (lf 7526983236581629083676)) (node (node (lf 1499317) (lf 141304022384662) (lf 1499317) (lf 1499317)) (node (lf 1126021967399051466) (lf 9224254820455253835790) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3473693) (lf 9371765731446508404766)))) (node (node (node (node (lf 22541666230281) (lf 8043735266125826129950) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633159703) (lf 747687708901818404) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087639) (lf 91262015455254) (lf 6376087639) (lf 6376087639)) (lf 3359031)) (node (node (lf 151738242203672) (lf 9371765743541136310324) (lf 151738242203672) (lf 151738242203672)) (node (lf 12819325087) (lf 1157560357721391178) (lf 12819325087) (lf 12819325087)) (node (lf 1639378441600868428) (lf 909818389160312858) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3539321)) (node (node (lf 160532187643941) (lf 9372062995410194464846) (lf 160532187643941) (lf 160532187643941)) (node (lf 181425459019851) (lf 7453232278088559411208) (lf 181425459019851) (lf 181425459019851)) (node (lf 2039929) (lf 1098968476817178660) (lf 2039929) (lf 2039929)) (lf 8855419019271705673744)) (node (node (lf 103915460059277) (lf 88520082161676) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704738771141) (lf 78072707727374) (lf 134704738771141) (lf 134704738771141)) (node (lf 3187075) (lf 1126007667170099268) (lf 3187075) (lf 3187075)) (lf 8043591149838238384156))) (node (node (node (lf 42333143965709) (lf 8855220876281263800364) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639157) (lf 1125990077601628196) (lf 12416639157) (lf 12416639157)) (node (lf 729121) (lf 90167335747606) (lf 729121) (lf 729121)) (lf 3162443)) (node (node (lf 3825410071) (lf 9371864823832450269238) (lf 3825410071) (lf 3825410071)) (node (lf 2105535) (lf 141303619682412) (lf 2105535) (lf 2105535)) (node (lf 62129856946225) (lf 1098986069003108378) (lf 62129856946225) (lf 62129856946225)) (lf 6346364587667236257808)) (node (node (lf 100617059377319) (lf 9298276023513268551766) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710733) (lf 74774039117832) (lf 59928551710733) (lf 59928551710733)) (node (lf 140204713140467) (lf 882796791933206566) (lf 140204713140467) (lf 140204713140467)) (lf 8043564126041450856472)) (node (node (lf 97318524510351) (lf 88520216379406) (lf 97318524510351) (lf 97318524510351)) (node (lf 8120901719) (lf 7453223274187839537166) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 1098989367538319434) (lf 3326217) (lf 3326217)) (lf 8043699236229295472668))) (node (node (node (lf 43432789811215) (lf 8855392013067104190508) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325099) (lf 1157562554328760358) (lf 12819325099) (lf 12819325099)) (node (lf 1925349) (lf 909834881834975254) (lf 1925349) (lf 1925349)) (lf 3539291)) (node (node (lf 1946378253) (lf 9371909862027747311674) (lf 1946378253) (lf 1946378253)) (node (lf 178126521434181) (lf 6051171642093026263048) (lf 178126521434181) (lf 178126521434181)) (node (lf 136905641320629) (lf 134148204118042) (lf 136905641320629) (lf 136905641320629)) (lf 8855139796094808195088)) (node (node (lf 12416524455) (lf 141296371154952) (lf 12416524455) (lf 12416524455)) (node (lf 14027448463) (lf 76971317051404) (lf 14027448463) (lf 14027448463)) (node (lf 114852675792889672658288700) (lf 1125991174495682598) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9371927857734559154200)) (node (node (lf 7583703081) (lf 111061479538710) (lf 7583703081) (lf 7583703081)) (node (lf 51133398278219) (lf 7231889366900686536718) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211543) (lf 135247849963628) (lf 3211543) (lf 3211543)) (lf 9371720695450234617886))) (node (node (node (lf 9346855575561) (lf 8043708253324154880046) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 107762944720964) (lf 12685058221) (lf 12685058221)) (node (lf 16712081577) (lf 7382859798) (lf 16712081577) (lf 16712081577)) (lf 3342703)) (node (node (lf 104464343359630) (lf 8855401037858544992332) (lf 104464343359630) (lf 104464343359630)) (node (lf 14027399365) (lf 1098953083653898248) (lf 14027399365) (lf 14027399365)) (node (lf 69827109511255) (lf 765702103988781092) (lf 69827109511255) (lf 69827109511255)) (lf 7527055287578597376016)) (node (node (lf 102266259734699) (lf 725157614727577612) (lf 102266259734699) (lf 102266259734699)) (node (lf 16174948557) (lf 882782498282045452) (lf 16174948557) (lf 16174948557)) (node (lf 115457138711704186097745982) (lf 93465736790058) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 8043492070646436053020)) (node (node (lf 16308986039) (lf 93469293232154) (lf 16308986039) (lf 16308986039)) (node (lf 6241869901) (lf 9002920913168100835342) (lf 6241869901) (lf 6241869901)) (lf 3178789) (lf 7822257243650597011486)))) (node (node (node (node (lf 9740205143287027277830) (lf 9298140884738121613342) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 135802102669479) (lf 882795697723179044) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523603999) (lf 5503139862) (lf 8523603999) (lf 8523603999)) (lf 3375425)) (node (node (lf 47830836387863) (lf 8855355988668131672116) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325175) (lf 10805411922) (lf 17114325175) (lf 17114325175)) (node (lf 8523751535) (lf 1098969576328445978) (lf 8523751535) (lf 8523751535)) (lf 3309947)) (node (node (lf 125906229502117) (lf 9298140914424935563348) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314800843) (lf 7453250292487068925960) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130805) (lf 1107975676206350372) (lf 16712130805) (lf 16712130805)) (lf 9372026932528314974224)) (node (node (lf 792728653582860428) (lf 1125988426924900364) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 134155184308437) (lf 747675606019424270) (lf 134155184308437) (lf 134155184308437)) (node (lf 3260675) (lf 1098986069003452484) (lf 3260675) (lf 3260675)) (lf 9371765730346996776988))) (node (node (node (lf 1207006484530069517) (lf 9371765739143089799212) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416622761) (lf 882796797234806822) (lf 12416622761) (lf 12416622761)) (node (lf 2105567) (lf 765703198936973334) (lf 2105567) (lf 2105567)) (lf 3293515)) (node (node (lf 118759605141657) (lf 9372026953419035902006) (lf 118759605141657) (lf 118759605141657)) (node (lf 2105533) (lf 134151224066158) (lf 2105533) (lf 2105533)) (node (lf 16577896691) (lf 111057922768922) (lf 16577896691) (lf 16577896691)) (lf 8043465042451602014224)) (node (node (lf 12215238823) (lf 9298276037806919712880) (lf 12215238823) (lf 12215238823)) (node (lf 114912724082829) (lf 74774173548552) (lf 114912724082829) (lf 114912724082829)) (node (lf 140204578791611) (lf 9076680881059448520742) (lf 140204578791611) (lf 140204578791611)) (lf 7527091320773662916632)) (node (node (lf 105015105904783) (lf 1125988427059118094) (lf 105015105904783) (lf 105015105904783)) (node (lf 5973286937) (lf 9002749776382260445198) (lf 5973286937) (lf 5973286937)) (node (lf 3326221) (lf 1107996566927294538) (lf 3326221) (lf 3326221)) (lf 8855419025868775440412))) (node (node (node (lf 9961593097067841052678) (lf 9298140892434703007788) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1126004373065261226) (lf 1157536166317735978) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 2007269) (lf 1098986069003108374) (lf 2007269) (lf 2007269)) (lf 3440993)) (node (node (lf 121508719730829) (lf 9371927876426256826426) (lf 121508719730829) (lf 121508719730829)) (node (lf 125908377247941) (lf 639585919380340744) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104933028021) (lf 6272640672762163413028) (lf 139104933028021) (lf 139104933028021)) (lf 6862900443329807499280)) (node (node (lf 11342749833) (lf 882794046778015752) (lf 11342749833) (lf 11342749833)) (node (lf 999913480378728590) (lf 1098955282677186572) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139105067049149) (lf 9224471006431507546150) (lf 139105067049149) (lf 139105067049149)) (lf 9372080980121890029592)) (node (node (lf 11879702673) (lf 17247862806) (lf 11879702673) (lf 11879702673)) (node (lf 67626072694859) (lf 9002776797980024717326) (lf 67626072694859) (lf 67626072694859)) (lf 3473689) (lf 8855220868584682405918))) (node (node (node (lf 82209907429036952849055752) (lf 8043735274921919152174) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091053) (lf 107762944950340) (lf 16980091053) (lf 16980091053)) (node (lf 136355549839528) (lf 134148204118038) (lf 136355549839528) (lf 136355549839528)) (lf 3506545)) (node (node (lf 270367) (lf 9298140910026889052236) (lf 270367) (lf 270367)) (node (lf 1712329) (lf 909801896485797896) (lf 1712329) (lf 1712329)) (node (lf 69826975031351) (lf 882795694166409252) (lf 69826975031351) (lf 69826975031351)) (lf 9371765723749927010320)) (node (node (lf 1417261) (lf 141296639623180) (lf 1417261) (lf 1417261)) (node (lf 1522266157846528083) (lf 909804097925365772) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153061709118423230) (lf 1125993373518938154) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 9371657643955939688476)) (node (node (lf 1482805) (lf 141300800765978) (lf 1482805) (lf 1482805)) (node (lf 8389369933) (lf 78072708218894) (lf 8389369933) (lf 8389369933)) (lf 3309861) (lf 9150422816960100646942))))) (node (node (node (node (node (lf 2617319431) (lf 8043699237328807100446) (lf 2617319431) (lf 2617319431)) (node (lf 12685058213) (lf 10805428250) (lf 12685058213) (lf 12685058213)) (node (lf 14832853149) (lf 1107963581578444814) (lf 14832853149) (lf 14832853149)) (lf 3162411)) (node (node (lf 7674638256168252833928) (lf 9150666020136072118318) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341883) (lf 1157562556342026308) (lf 8523341883) (lf 8523341883)) (node (lf 16846250155) (lf 909817289648668698) (lf 16846250155) (lf 16846250155)) (lf 3342709)) (node (node (lf 1319069) (lf 9298276018015710412876) (lf 1319069) (lf 1319069)) (node (lf 14564270277) (lf 7231862342004387381256) (lf 14564270277) (lf 14564270277)) (node (lf 140204310421719) (lf 909817290185850916) (lf 140204310421719) (lf 140204310421719)) (lf 9371783738148436525072)) (node (node (lf 59926403915789) (lf 765700456734605324) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973385299) (lf 1125976880844750860) (lf 5973385299) (lf 5973385299)) (node (lf 1056889) (lf 909834884250943556) (lf 1056889) (lf 1056889)) (lf 8043555121041219354652))) (node (node (node (lf 92369178460297) (lf 9372080983420424912926) (lf 92369178460297) (lf 92369178460297)) (node (lf 1107989974287311014) (lf 141298250694692) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 17114587351) (lf 137447140966422) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 47832447049751) (lf 8043744285419708792884) (lf 47832447049751) (lf 47832447049751)) (node (lf 499769) (lf 8657944658) (lf 499769) (lf 499769)) (node (lf 8523735119) (lf 93463991631898) (lf 8523735119) (lf 8523735119)) (lf 3506557)) (node (node (lf 30239724216359) (lf 9298276022413756923988) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 882780301137838088) (lf 1679437) (lf 1679437)) (node (lf 69827377979483) (lf 9224471005331995918372) (lf 69827377979483) (lf 69827377979483)) (lf 6862891440528599253016)) (node (node (lf 61026184060967) (lf 738678859104550926) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106587159) (lf 78072707760142) (lf 48934106587159) (lf 48934106587159)) (node (lf 3416479) (lf 9224480030123436720196) (lf 3416479) (lf 3416479)) (lf 8043618171436002656284))) (node (node (node (lf 112160656195725) (lf 9150503889449974857772) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622809) (lf 141298384912422) (lf 16711622809) (lf 16711622809)) (node (lf 1810593) (lf 1098969576328445974) (lf 1810593) (lf 1810593)) (lf 3162451)) (node (node (lf 50031738724379) (lf 8043699252721969889338) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105521) (lf 1157560360539963508) (lf 2105521) (lf 2105521)) (node (lf 2056435) (lf 7382646810) (lf 2056435) (lf 2056435)) (lf 6715317483540607893520)) (node (node (lf 97318121824421) (lf 141303753916449) (lf 97318121824421) (lf 97318121824421)) (node (lf 8117504253868195217548) (lf 6124958620587021942796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9372081034554964132026) (lf 9002920926362240368678) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 8043699234030272217112)) (node (node (lf 855780697969049742) (lf 91270269943830) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14564384921) (lf 7453232281387094294542) (lf 14564384921) (lf 14564384921)) (node (lf 3457297) (lf 135247849947218) (lf 3457297) (lf 3457297)) (lf 9372080982320913285148))) (node (node (node (lf 113811198828687) (lf 8043591159733843034158) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074909) (lf 93469293789226) (lf 4094074909) (lf 4094074909)) (node (lf 15369543845) (lf 111058056986646) (lf 15369543845) (lf 15369543845)) (lf 3178861)) (node (node (lf 34636696870935) (lf 9372026963314640552008) (lf 34636696870935) (lf 34636696870935)) (node (lf 125358554316997) (lf 738665108095549448) (lf 125358554316997) (lf 125358554316997)) (node (lf 9298276040563618513108) (lf 747687705479266340) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 6420241635954756255760)) (node (node (lf 163830319906859) (lf 141296371859464) (lf 163830319906859) (lf 163830319906859)) (node (lf 5436416017) (lf 738667312084975628) (lf 5436416017) (lf 5436416017)) (node (lf 1153060609204125884) (lf 9076680883258471776298) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 6715326497336932417564)) (node (node (lf 11879653521) (lf 135250735710230) (lf 11879653521) (lf 11879653521)) (node (lf 1126021967399051466) (lf 882783599672721422) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3326235) (lf 8043591150937750011934)))) (node (node (node (node (lf 1122313) (lf 8855364983772758523934) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 141303753916442) (lf 1499191) (lf 1499191)) (node (lf 16980353229) (lf 1125977980356378638) (lf 16980353229) (lf 16980353229)) (lf 3326251)) (node (node (lf 5704687645) (lf 9372062977818008420398) (lf 5704687645) (lf 5704687645)) (node (lf 8523341855) (lf 111061479833674) (lf 8523341855) (lf 8523341855)) (node (lf 68727060930605) (lf 1107975676205760538) (lf 68727060930605) (lf 68727060930605)) (lf 3449251)) (node (node (lf 1315079681447624741) (lf 9371927887421373104206) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1486237360290627659) (lf 9076536749378697986056) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1144050661371822262) (lf 9224281854147646013476) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 9371864802941729341456)) (node (node (lf 90673421238059478307602444) (lf 909815644810723340) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973385285) (lf 909805195020648462) (lf 5973385285) (lf 5973385285)) (node (lf 2105593) (lf 107759522168900) (lf 2105593) (lf 2105593)) (lf 7527055294175667142684))) (node (node (node (lf 900812294652559497) (lf 9372026945722454507560) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825541145) (lf 141298250924068) (lf 3825541145) (lf 3825541145)) (node (lf 778329) (lf 909817289648668694) (lf 778329) (lf 778329)) (lf 3260741)) (node (node (lf 10256777044239291965446) (lf 8043618185729653817398) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564857) (lf 137449758998610) (lf 1564857) (lf 1564857)) (node (lf 13503584177088541343790) (lf 107757643005978) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3506559)) (node (node (lf 2751782919) (lf 9150666042126304673878) (lf 2751782919) (lf 2751782919)) (node (lf 59928551710789) (lf 909801897023062024) (lf 59928551710789) (lf 59928551710789)) (node (lf 1702429936701104218) (lf 9002776811174164250662) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 7526983234382605828120)) (node (node (lf 61027123585063) (lf 882794047180668942) (lf 61027123585063) (lf 61027123585063)) (node (lf 16577667287) (lf 6125057700878335901710) (lf 16577667287) (lf 16577667287)) (node (lf 3547567) (lf 1107996566927065162) (lf 3547567) (lf 3547567)) (lf 9371783744745506291740))) (node (node (node (lf 1171471) (lf 9298086849239174463532) (lf 1171471) (lf 1171471)) (node (lf 11585104751533025091610) (lf 141298385141798) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 2105553) (lf 93465736462358) (lf 2105553) (lf 2105553)) (lf 3293523)) (node (node (lf 1270064576834273307) (lf 8043735281518988918842) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 46734412161093) (lf 630578716099051528) (lf 46734412161093) (lf 46734412161093)) (node (lf 1675407239156768852) (lf 134148204101658) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 7822122127965194256400)) (node (node (lf 97318121824393) (lf 1157502079175065608) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028331806795) (lf 639588120148426764) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727732084845) (lf 91266847752230) (lf 68727732084845) (lf 68727732084845)) (lf 9298113859841822457880)) (node (node (lf 3288702993) (lf 107762944606230) (lf 3288702993) (lf 3288702993)) (node (lf 16711885001) (lf 9002758783581515202574) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 137447141654610) (lf 3277077) (lf 3277077)) (lf 7527046288075924013086))) (node (node (node (lf 927837191354318991) (lf 8855355985369596788782) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107381) (lf 1157562554597195818) (lf 12685107381) (lf 12685107381)) (node (lf 16711983305) (lf 134148203888662) (lf 16711983305) (lf 16711983305)) (lf 3342701)) (node (node (lf 52231030431771) (lf 8043735291414593568844) (lf 52231030431771) (lf 52231030431771)) (node (lf 1753294) (lf 909801896485765128) (lf 1753294) (lf 1753294)) (node (lf 9298276040562678857908) (lf 7231889378995314442276) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 8043555114444149587984)) (node (node (lf 129204361732267) (lf 1157560353292206088) (lf 129204361732267) (lf 129204361732267)) (node (lf 16174948559) (lf 747674509460684812) (lf 16174948559) (lf 16174948559)) (node (lf 69827243663423) (lf 909820590599782442) (lf 69827243663423) (lf 69827243663423)) (lf 7600770212876601507868)) (node (node (lf 1532085) (lf 90170758299674) (lf 1532085) (lf 1532085)) (node (lf 137453719216330) (lf 909805195557945358) (lf 137453719216330) (lf 137453719216330)) (lf 3359007) (lf 7379535385880762466334)))) (node (node (node (node (lf 40133852274697) (lf 8043744273325080887326) (lf 40133852274697) (lf 40133852274697)) (node (lf 11437512784544570728470) (lf 1157516374705487908) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 8523604059) (lf 93461307146262) (lf 8523604059) (lf 8523604059)) (lf 3359035)) (node (node (lf 151738242203676) (lf 7822257255745224917044) (lf 151738242203676) (lf 151738242203676)) (node (lf 17114325179) (lf 1126010968322555978) (lf 17114325179) (lf 17114325179)) (node (lf 1639378441600868396) (lf 91264968343578) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3187075)) (node (node (lf 160532187676709) (lf 9372081009808703979598) (lf 160532187676709) (lf 160532187676709)) (node (lf 120410416455883) (lf 747672310437429256) (lf 120410416455883) (lf 120410416455883)) (node (lf 113643749955258445950812216) (lf 1107975676206137380) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9298140877041540218896)) (node (node (lf 103915460010125) (lf 141296640294924) (lf 103915460010125) (lf 103915460010125)) (node (lf 134705007206597) (lf 1098956382188781582) (lf 134705007206597) (lf 134705007206597)) (node (lf 3195139) (lf 107759522381892) (lf 3195139) (lf 3195139)) (lf 9297969746852769595420))) (node (node (node (lf 42334217707533) (lf 9297942734051098345516) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639145) (lf 1157562554194542628) (lf 12416639145) (lf 12416639145)) (node (lf 106390194915959185433296928) (lf 1098968476816801814) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195211)) (node (node (lf 84628054252200188107210760) (lf 9371900852629469298742) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548473) (lf 141303753916524) (lf 1548473) (lf 1548473)) (node (lf 13577380161132323012656) (lf 1107993268392067098) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6862873421732043227152)) (node (node (lf 100067236446375) (lf 9298239996915272777818) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928551661581) (lf 74774173335560) (lf 59928551661581) (lf 59928551661581)) (node (lf 140204713140459) (lf 882796793678037030) (lf 140204713140459) (lf 140204713140459)) (lf 7822230218754297856024)) (node (node (lf 97318524477583) (lf 88520216395790) (lf 97318524477583) (lf 97318524477583)) (node (lf 5973401625) (lf 738668409717555214) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 1107996566927278154) (lf 3178765) (lf 3178765)) (lf 9298077833243826683932))) (node (node (node (lf 43433863553039) (lf 9150539918246993887276) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845889723) (lf 882798996258062378) (lf 16845889723) (lf 16845889723)) (node (lf 1990885) (lf 107757643005974) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 4093878299) (lf 8855419042361449857082) (lf 4093878299) (lf 4093878299)) (node (lf 178126521466949) (lf 6124958618387998687240) (lf 178126521466949) (lf 178126521466949)) (node (lf 139104664576213) (lf 135247849963546) (lf 139104664576213) (lf 139104664576213)) (lf 9297861653864642740240)) (node (node (lf 11342766217) (lf 88519813054472) (lf 11342766217) (lf 11342766217)) (node (lf 14966972619) (lf 747674506507796492) (lf 14966972619) (lf 14966972619)) (node (lf 114852675792889672121417788) (lf 1098969576329019430) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 9150666008041444212760)) (node (node (lf 7583703057) (lf 141300800765974) (lf 7583703057) (lf 7583703057)) (node (lf 67626206978123) (lf 765690007481827342) (lf 67626206978123) (lf 67626206978123)) (node (lf 3277079) (lf 1108019656671527022) (lf 3277079) (lf 3277079)) (lf 6862972508620426952734))) (node (node (node (lf 82208726765350394861289480) (lf 9150512897748741242926) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685058205) (lf 141300398178372) (lf 12685058205) (lf 12685058205)) (node (lf 16174882985) (lf 134148204101654) (lf 16174882985) (lf 16174882985)) (lf 3408241)) (node (node (lf 122058542678175) (lf 9150548943038434689100) (lf 122058542678175) (lf 122058542678175)) (node (lf 14564270277) (lf 738665108095582216) (lf 14564270277) (lf 14564270277)) (node (lf 8121147479) (lf 9076563786369625047076) (lf 8121147479) (lf 8121147479)) (lf 8043564121643404345360)) (node (node (lf 128654538801323) (lf 88520081457164) (lf 128654538801323) (lf 128654538801323)) (node (lf 14027432081) (lf 882782500161093644) (lf 14027432081) (lf 14027432081)) (node (lf 115457138711701987074490430) (lf 93465871007786) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 8855148809891132719132)) (node (node (lf 1990839) (lf 141298653020186) (lf 1990839) (lf 1990839)) (node (lf 8389369947) (lf 9076707889463073259534) (lf 8389369947) (lf 8389369947)) (lf 3195173) (lf 7896044219945569435678)))) (node (node (node (node (lf 9740205152083120300038) (lf 9371927861033094037534) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12819292327) (lf 1157532867380150308) (lf 12819292327) (lf 12819292327)) (node (lf 14967070935) (lf 7247970326) (lf 14967070935) (lf 14967070935)) (lf 3408193)) (node (node (lf 30238247673863) (lf 9371864822732938641460) (lf 30238247673863) (lf 30238247673863)) (node (lf 12819226783) (lf 8657928274) (lf 12819226783) (lf 12819226783)) (node (lf 7584210991) (lf 1107976775717404698) (lf 7584210991) (lf 7584210991)) (lf 3342715)) (node (node (lf 125355869667493) (lf 9371927890719907987540) (lf 125355869667493) (lf 125355869667493)) (node (lf 119860593524939) (lf 765686708946944008) (lf 119860593524939) (lf 119860593524939)) (node (lf 16712130777) (lf 1125990074984267812) (lf 16712130777) (lf 16712130777)) (lf 9298275985030361579536)) (node (node (lf 846773498580123788) (lf 1157562552583929868) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 134154915848388) (lf 882783596853805070) (lf 134154915848388) (lf 134154915848388)) (node (lf 3293443) (lf 1107993268392411204) (lf 3293443) (lf 3293443)) (lf 7379535384781250838556))) (node (node (node (lf 1207006484530167821) (lf 7527109346167288709164) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416622745) (lf 1157532867514368038) (lf 12416622745) (lf 12416622745)) (node (lf 1826977) (lf 882796790993436694) (lf 1826977) (lf 1826977)) (lf 3342667)) (node (node (lf 972878685320454280) (lf 9298276005921082507318) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1515697) (lf 141303619682414) (lf 1515697) (lf 1515697)) (node (lf 16846332147) (lf 111058056986650) (lf 16846332147) (lf 16846332147)) (lf 5829873768000938803216)) (node (node (lf 1384489) (lf 9372063014101892137072) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 1107960283043577864) (lf 112713566560397) (lf 112713566560397)) (node (lf 138004481663163) (lf 9224254833649393369126) (lf 138004481663163) (lf 138004481663163)) (lf 9371765728147973521432)) (node (node (lf 105015105872015) (lf 1157562552718147598) (lf 105015105872015) (lf 105015105872015)) (node (lf 8120901657) (lf 9076536752677232869390) (lf 8120901657) (lf 8120901657)) (node (lf 3211535) (lf 1126010965705211978) (lf 3211535) (lf 3211535)) (lf 9150566931048665137180))) (node (node (node (lf 9961593105863934074886) (lf 9371927868729675431980) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4094124085) (lf 93469293559850) (lf 4094124085) (lf 4094124085)) (node (lf 1876165) (lf 1107993268392067094) (lf 1876165) (lf 1876165)) (lf 3473761)) (node (node (lf 103364831715468) (lf 9298239979323086733370) (lf 103364831715468) (lf 103364831715468)) (node (lf 1026937276964864197) (lf 639585921125171208) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 136905641074869) (lf 7231871364596804927524) (lf 136905641074869) (lf 136905641074869)) (lf 7526983229984559317008)) (node (node (lf 6789194545579406164104) (lf 1157532865501102088) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465169) (lf 1107962482066145292) (lf 5436465169) (lf 5436465169)) (node (lf 1153060609606975708) (lf 7453367404769078444074) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 6198817663272125448220)) (node (node (lf 16174686383) (lf 10805428246) (lf 16174686383) (lf 16174686383)) (node (lf 50033349713947) (lf 9076563774274997141518) (lf 50033349713947) (lf 50033349713947)) (lf 3195163) (lf 9297942726354516951070))) (node (node (node (lf 79724190736521) (lf 8855419035764380090414) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091037) (lf 141300398407748) (lf 16980091037) (lf 16980091037)) (node (lf 131956697792680) (lf 1108019656671526934) (lf 131956697792680) (lf 131956697792680)) (lf 3539313)) (node (node (lf 270365) (lf 9371927886321861476428) (lf 270365) (lf 270365)) (node (lf 1777865) (lf 74772293828616) (lf 1777865) (lf 1777865)) (node (lf 136905775538391) (lf 882795694300626980) (lf 136905775538391) (lf 136905775538391)) (lf 7527109330774125920272)) (node (node (lf 26941055131685) (lf 738678858970333196) (lf 26941055131685) (lf 26941055131685)) (node (lf 185823237144659) (lf 76973062373388) (lf 185823237144659) (lf 185823237144659)) (node (lf 1153061708849987774) (lf 1107978974741250090) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 6862945485923151052828)) (node (node (lf 4094074917) (lf 10805198874) (lf 4094074917) (lf 4094074917)) (node (lf 8389369885) (lf 1098956382189273102) (lf 8389369885) (lf 8389369885)) (lf 3326245) (lf 9297996769550045495326))))))
set_option maxRecDepth 524288 in
private def p23568 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1634461848d07fa163c460858105860af427780310676190432185a70b5619dc35284b9055207440ea8559107a20a426484cd112b225408c820c89df162c34688b509de003c22782c9058e021c73f86fc8fdb112c222839a8d1b16442c7844b088a1a343f682d908fa11741d147ed8b16164445e868d105213bc007858d1186112c16482c30fda123c41e8e750dfa00544b647ed8b1a162c461858f11821cfe45b84cb156a117473e468d8d1a1cfc55a84710fda39f62c7858d1cf3130427347ed8896111416c839a8e7f162c2c788c10b1a230c22584450992132c45b82d907451a36277800f0b16164445e858d1186113c2258445091e39f441e8e750dfa1cfc1a5803100861e741dc88b70fda3a0c34647ed89de003c2c5858f1182112c16482c3077e25b2346c58d0b16230c13683ff0b2222f41b481d70206163c460858105921a321dcc58d0b16230c13683ff0b2222f41b481d70206163c46085810592132c1dc868d8a361a2c34685a70b5217ac2e2865d01b601e421b80ed009e03e43f6473f8b16164445e858d1186123c41e84ef001e112c22282c905860af416c88b701821cfc0458e789cff162c2c888bd0b1a230c2468997006a39a43ce44ef8896111473e84ef1cfe0e6a73ec58b0b1e230422582c9058608cc743896d81821cfa277c58b0b1e230445b83b90b1a230c2658591117a3a2424688b5091e20f42c082c7057a146c34685a90b8a3a0473a896d0dfa11740eb84ef1cfa39ac0d14e818b16163c46088b70772163446184cb0b02146c34685a90b8a164445e8e89091a22d4247883d089e11147408e7d06120d2a73ec03100821bf40818e7c9d130c0c4b34e87846208cc41480250e7d3a1628d8e8389920e8a740c1d503ae20a401186fc9cff162c2c888bd0b1a230c16c88b5091a0c244b34e7d86d201f273dc2690ab139e63ce804301c539de34586a38d461a8273ac44f05920b1c02080869ce7163c2c8847c9ce30b4431985ff022d39be2fe86318cae18c2736c04f038939ae08c847c94cb29944cb8181145539a622282c9057a038a41bc465098220da733c3830c9b000432686710b3916c634b85b09ccb052c09c4e638402045a730c3dd070139260f081191c91397e0f0811902bd03e615a843d01f13976230811e9cab10dc72a865c9cb710dc2b986ab0cb1396613b8e57820e0382210c107080e108272ac5a90d1a1462729c4610241108621084529ca30f241ce4e4f88423944727498d931626341654e518802100c173461f8c3e0aaa727c36d05ee114a726c4c30a19392e2d786648cc316a4346418b8556062c30f86458d4618422d6c5ad0cc210da309c3fd0926063c19d86130cc61912355c6ad0d55177e2ef85d58d321752724c13d02bd391e68c83df1a1d39161c080d10c96178634485e0943f287c50e82ca9c87117c1724e4184ae131c10f81fa92ff26044bf82ca946b28d451b82ca9c7f042405f844b059538f6261845a8173042405c4e3b881e159a51dca3914760b2a71cc31908b5182e2f186710c1538de68684691a1138d619383109bfb0c4431bcdfd02d102fe08480be81eb041414a80f48b7f16fc34c86369c670c4c718c6090c9538be32b869c9c5b121c22d4e2b8912116a714c6890b81389e24483249c4b121c71246178d5a185a712c25b02f515de2c185769c471a8c33b49178c961a6e344869a8ccf064c022464f88ca116a2d0c4c508b516561c0864f09a6168434244958b2a199c24a45d78ce2175a448c5910b1a162c48b84a3122512462c6849110e121ce2c8858d0b162244445848d10e53886222843d07d5387e70083149c3b38540b545998b32000270dc1a902d5385e6ff85e08b4b16943074e158c1a167e00085a10b3d37a618a8ddf9bfa05aa31cc6990b7d182634486388a7f16342c5853f0c1237a42a046098a7e16342c583d31c2e385422b85430492096c2358aa914d229fc5598ddf08ba2afa2cdc6090226166c2fc4ddf87120e04325859b0c1211846ef45ff8b4a17fa70ac53f1c293866263845a9c2f14fc22f8e159bd2116a709c33f05cd38462fa86069c1f18a43234def800237bc08b45cd8d2e1732706c6570c9d382e338864c9bd3130c6f44e0985f211ea703cac707122a0a702c0d5012d17d634b85f48b6f1a5c2db4e038626380600086391bff1a242cc48378b1e163410584e8892316442c68491106d37de6fb82d29bfb18346fdc6570c7937e619783128a7f16342c58445087a1164242853f07d215126fbc6350c531a5c3144df580fe01b2440c2d9068912462c8858d0922124c4444837906e123441a453f890e121422c858f0b1614fc440850f1bd137ce08a8df1800237be2fa86970b2537ae0c3833501aa00fa6efcde302d237760c18a2e9103092422c845503d622042358a089103162c2c7812505860ad4113850d074a163427482c70382377c6ee816b14d6297453083df11013776304859b0c9611ac6ee8deb0705377e6f781ab15222acc2c7858b0a1a0e942c88deb1bbe0e0c325859b08f618e417c8313065e29fa6f7c46b14d137b634486089bd7282454883df155137a6236846b1581379e2488493126d22062c7858d1102220c26688669bcb27840d589cc9bc706ac0b54de1874a0df26efc58f0b16377c111850e9bbf2aa40d58a469bbb2aa4111846b148d) (q (ReplayFast.packedGroup 6 0x219441b81a286cb162c2c88365124a010c3ac8089115a112c22282c3057a0e8c10684670b960ce622280c100ee113c1a4418b818201dc2278445031607461a481d08317162c2c88365124a010c3ac844b088a062c2648089115a0b0c15e820d0746119c19385ca831717ac2d3868b0b16164402187590b1e24fc1df8233031509ae4fe833512f907ae2c8858b089610f416482c3056a03dc41280c3018a238419c89388183003c2c8858d0b1610f416482b501ee20940608939018a010c3ac809b00820224456826b142612140f5854684d716342c58591128214ac0f588e08183162c2c8844b05920b0c135858b0b220ad421e800f059203dc412858d0896111404e809b1266010406083eb07661214284854286730304135c0bd0eb103062c58591056a10f400782c901ee20942c689410b1e24fc2c0844b088a0efc119809d013624cc02083b307d613c429280c1099a07ac45640c184da0ffc2aa8e770a2d003e19c800f0b16164403b82bd058e03040d18865030e2712007c58b0b22030400785a70d4216344a0826d07fe163c49f85810cee156445684c904d5030622584450c8203041cd433980ee25e2060c0c106120ce2320c58b0b220d94492461388ce0b9a1b2c5910b16022c39f436388ce0b9219cc0c102ba0d92060c5910b160d8c49283390b16164416482c3089603043ac8089115a113c1638077010e1c7447383650c260464019886486c716442c5844b05920b0c04583628c27162c2c8844f058e0b2403b80870e3a112c161894f002e0d8e0608758867319e42c58591089e0b1c1648077010e1c7400785a70c8217ac2c6894104da0ffc07f8445087a184c16682d9004a00d41b180db130a0ce429f830b133e0fb434646138896111441b83a2801f16342c58591128209b407f80770b1e24fc2c0844f0896111416482c70bb21a2c3a588ad00861d641df8233016e003c0458087124a1c7400a8017105e239c3ce810d023221940198e85039e0b3416c802506c6184a3cec58105860af410684c90a351d2e2c5859101121cfe02187588317160428d40778b161644021875900ee22b437e818a8cf7163c2c58223067501de03b82c3057a19e410686218b1e16442c684c108ba139c23d82f90fd9181633d86048bb710f416482b501ed038631082aa80ef162c2c880430eb201dc22282c9057a03842c8858b087a0b2415a81ed008203dc04d882484d70b0c15e820c81c322b4070818b81121f1203bc2c7056a01dc0c581c68397117c23d418b8086062c03f81af860600a20c5c5db0e7e064c0c5846108b6069e0f88122831716442c78455091238240e540778bb605844e4858b0b1e164449f80430eb208cc08080310b1a25042c0888b13c206c40d781a7134601dc39f810d03262194135818a8bb727242c8858b0b52379444545a9858e0ad40e041cb93ae2774227844513a60d14197802480ef013c2c5858f0b2224fc021875904660efc0808031001e01fc05b871d0bb6072c2d485c500ed1cfe4aa89c90b22162c16382c302be27140a0882e8e1f176c34785c48d1b0f8c49c46158d5a185233bc4cd1cf5184621b80790b56197a2e3c5ef0cb116ae2d585c68bdf1ab42f7410f821e39bc16a44ef88ca048225cca83065e2a521b2c5910b1e120a012c4b908ba16442c7847d004a162c2c889050b1a242c1b2848f109612e422e82bd058e066c0e8858f089e112c22282c90586130427484e701c207b41cd804705c60c24042815f0376392225cc0250b16112c22282c3057a0834021839d113e1d2c04688f286cb0094515858f0b1a0d942778ab508ba130427484e703fa0e1425c813f0b8629ec2e5c30905c5170e16b8e6f022912e601284ef156a1174739436592ce162c16382c3057a0ad44ee8e3f01661d2a1b0c1bb027107462c58e690f721644482858d12160af416380250346212c247899701aa281208ec5af0b9500960128e5d03a200942c7859102390746729802586c200c4086858b0b1e16344858591120a160401288e506ca063c425811b08f5063e0e8848f04d6063c25c8e230c2100961b08031021a162c2c6890b0b22241433b800f00461c3c08181d706d201f42e185a70c22009444f81191096123c135818e804b162c33b80250d1a1d2a33bc3610b16112c16482c30dfa1ee40258119113e022433b46fd8592111415e80e08d1b162c22282c9057a022407087b886c3162c230858f0b22111416482bd01c61ee41b0847c8cef03043a543618b1619dc44f858d12161644482844f05920b1c08c815d1096021c1b0870e8cf311842c8858f029a11f233bc8370b161634485858f1212133423085910b1e11f40a68a5108d62afa08ec11d08f9190e1698e6f022513be2c7858b1212163448582c3057a1324266820d113d0ff62d586788773232c29588fe86c3034c0be848f006601344cb433b898a143a0eac10d041901060ea8041089611141ce42a982ba047a0eac5910b1e075419d404388960b2416180bc80830754721858d0b16230c2c788c1116e132c2c888bd03aa22cc227844505860af415488b5069600c41b08ab5091e20f402080430dfa1e741dc8231045a225441443618b22163c19dc45d08f50aa624682cf14f507562c5858f1182164445e858d11861a3445a848d0e7e1fb4166858b0b2222f434688b506c2) (ReplayFast.packedGroup 6 0xbc41d588e7185938fe2348681113e0cbc67f489f88d2227a71dc375097523861b784ba91ab0c54460ce310701227e34082f911963232340c46911c2227c340818311aa19c4188834d05d60bc446088bd19652356470889f03060cbc46a8cb29c67000c5c64e2f871a0dfa711c4bf0b5d230e1ef88c2938b38c418a4681938a0e940c1868105dd27161d5832f18b5227e470889f03060be41758681869a1a0244fc8e1138a227a45cc64d06fd227e193845f03060be416f88b9113d238623688e108d2385e69c8de5865e37943564dff8b7a18ca6f2c3a51bbb0bbc176834d05e228ae6fb831091c311b44704a058b4a059a4fec2f505d5151e17c82ea8a8b151c22c854493af050408949d3870a382c1bf48e191c211a467349798622129424c48e1938a060c22f82f905d60d344bc85fd0cda274c24c84b111c211fa4e9c32705c527161d289a28be317c415549a385f20bb24c2c45f1c860b8c1e0840908a525f61e2852292f337ec7068311064e227c16f496d9c22059a4b3c45f08b525563148000929f0f4c189493f8352059a499c20f125b04fc09d492b8006168a494c60d02cd249614c82ca922f02cc00280ad0bae167248ac0030b3d24262d1863f06212416233812291ff0ddc04248f3849205a21a1c34305cd239e19782d291cb0cbc1c582d691c304fc08948d587be22e433888d38c36234618a88cd874a0d3417748cb87be0bac176834d074a230e18a8e310c351a0e341834d05d60bc4460c2d30c5a18cc6f685ff0cd122f61ef8e330c3522e632586471bda17d433448b7800a167a45ace0d0bf922ce09e813b034a04fc2cd48b1834a059a39fc2f1069a0baa2cdc59b02cd1ab61c5864e8d33000c03a85990b7200f234bc59f0d1317f430686688d07060c1978681862219c631a863f0bea1694334c11302ce04fc0d2813886cb12fc1b2466384e2067a32bc38906fd193e1bf8e0f05ad189e25f864e8c370f7c1c140f982c203e20c7c585031d15d62c2873e8a37161c28d45198b0e146206dc0ff01b515ce2c185728a2f160c2ba41038b0e145a03ec10300f901e60818078816f040405b45558b0a15522abc5850aad186631386188be3198c2f845a38c36168a2f3c61b0bcd174e30d85d28b7b186c2de45b58c3616d22f2c6570bc9174632b85d08b77195c2dd46538d5a194a332c6710d05178e33885e28b9f19c42e7465f8d1219a22dcc6890b7116ce34c85b28cbb1a5c34044378cca10da32dc65f086d196632e84368c47196c21b45938cb210da155c623055500062c980008b47168c00045978b2e0002078c0fd01e101ee081807a81e703f407944238b16108a3c5c58d0f151a36084868c8be7040c2f948ad847a397a448c58d1c751bce3e18890810f042c04340838216020a042c10b0109037e08380de81ef041407b44bb8b2212ea05dc109017502f608480bc8acf16342b3457f8b1615fa291c58f0a4515f62c5857c8af7162c2bd45798b1615e22b2c58d0ac9158e2c685628ac316342b0455f8b1a157a347c1090de5101e2038e588c071a3c3014625855610dc7258624913f0e141bf461d8c3a0aaa44ac2ab0c4e18920e4c07f0091070e0e182b10391219609a847c8c7b121c43245338a6638bc31e459d8b3a0002445c1bb027921962c6858b098e219243dcddd14d121de0c9834a90d3153c310486584b6150a3dcc4450f5f10f41f640418f721ebc2c680410f7214a445c483d8b22163400789370a52235a41ac5910b1a003c29389128fdb16342c587ed0f5e235429388d290671234012482f87c60c523f6c58d0b161fb44684829922a21dc2518910902714cc48b83828c1f183c299861b0d3d1fb6495852912591ee62c68041115e149c45847af8a5a14ac31042c98b1a00944648527118d07ae41a84a1106503e6163804f056a07141858445087a0af412e83ed03d603e443488cd035a1ee207cc30b088a10f41f682c9009e03e41a887b90ff2016443541eb8616111421e83ed0592013c07c858d0b161c240d683510f5e21ec43c88750a5207aa3ecc8410a5221723e2c99f066a2aea3e1c4ad094a003a3dcca0907c62b12384ca0904962b1237ac6f50e12016436f46f78f721b8402c86f68f73015402b87da8f5f16442c58813101e128c3ec479d91fa23ec24788428b8303940048061000237fc2e044d789ae138422d4423884615fa3c5c27f0ac91d661b9840308a512de2c484b68e97163412084dd0a451cfe13685568e3b117c2e546f384721a322e3c4370b8e03ca350c0011c2e032a346c3c7017918862c6858b0dfa1f1c0e586210b1a162c2258445074624a404580430eb91a2e0dd817a839716442c782f9039508c611881448cef0cfc0234641898a14322e4c6630b9117ce0eb836900f117ae25e85af88ba116a2d3c1bb00e1156625e845a8a13130422d436588c6116a0c5c18b0f861ebc064877c8317062c40080c511b90ce616c834a83d7032450941d18b5e17ca0c5c0c70186207a071c24b02d101de03b86d900721bca03bc035006e1e2a007c5910b16111416482bd00ee003c07187c481830bec014400f80ee162c2c8844f05920b1c16182bd056a003c06080871c7e1c743ac8339004a00d4059894e8183030403b844f088a07441b280ff0b1a162c2c8894107fe09b40f5818b01b601dc16382bd0072))) (q (ReplayFast.packedGroup 6 0x11ac24f849d094e222449189131c0e14342878a3f14a20ba47344a3f871219ec51f45a98c4216442c68ef110f112662a08a4b093218842a78ed910aa115c2c5858f0b5214341d2845f08ba1ab45404ed988ba2aaa24cc5a90932223a744c45d0a9e2aaa4e4c1a500e1223e2358ef48933223c2c7858b08ae16a428683a514962724744849d0931294622e8a509d133b6433649c98b5219ec2a083e108d627ca447c5410a4a1154222843d064e0fac1914497893a125a42cc49d10c516a62a08a4b0a4a16a442a8ee50ad616442c6844b088a1174563854f08be2a0c1cc8389093a248a42ac00f091a18822d4c469155a16a422e8ac68b53153c24d866d0c62117c541838905ad15062d4888f058e0af44e4845f0336162c2c6845708aa16a42a0888f139228d422e8a87156216442c5844b088a2b241cc838910b2127442a49c98b16163422b84550a8221aa447c4610b52115419183270b16163422b85411562163c16382bd111e14341d289c903460cfc3568a869393162c22b84550b52163c2878e270a1a0ba41ac8591058e0ad40bb8e69038d223e2d484550b16163422b8541111d16a62d483d31496115c22a858d0b16111421e83eb0a8618f4773824908d229b422e8ac708be11845418a330712060c74483808b5316a433d8ee88b53163c2c584570a1e083c28683a507a611542c6843d056a150c29f824901ee18f433d85a913e627242ef89ab06b201c22efc0e5001203442ef80ae94973c7c33d846b14953c8e2b5881291bb19ec78f483d82c2162c222843d057a0ad429283e104960fac12e88dd093a20f2790c5f5022d3c7e2348ab69e3b149c4004f1b88c2066a434ca6f137e21a45354f19867e0c8278bc1cb06893c5624981669e0b131c2c6858b088a10f4782433b8b1e162c19d4f138326047a532c3270b963c3a51ac2c705860af415a8abb146a060c537498989860eca4c0ca651312286c0c289809313060c0c389889e23113c21e81bb06b93c3e54c832f150d07460e884369e1b0e941c14f0b8b1a162c7854ddf9bbe0c42785c5410a860f4c1248de89e13052c08f4f0784020452782c3e90a81281650283109e07112c21e83b29e030af415a825c9dff0c9c51549bf937e29a277ec67903813bee09f8ef982fa044a77bc46b14a1183e307816a9deb19ec5234a559c1a18c41c482d506fb3a9c1be486b88d619e452a48518b1a20f4251885110d53bce35186229dd711ac51d485189463baa414c8510b22163c2c588289de31284444449f8952127c0074e899d12192a777c469158d3bb62358a3e9dd714a44414ee988d62952773c46915593b96556856b156126fe537856b14d9223e2348acc81f329bc07c89be83d716442c581ea910f37b40b548518f8616442c7858b110e128444748398a822b120f5c84d03d620e2426c7c30b22162c42684a310a13b8e165821902aa04ea770c1df09753b7e0e181c503b604ea76ec007001a2bb276dc07100d607760ee80869db338341c14ed7816200b276ac3ab122d3b4e2de863e8d0711a43414ed18aaa1a8c30f4ecf87560dfa766c0051c293b2e70a81689d93053409d45b981aa00fc2dc85989d8b11840ae83031d56047c17581e511c139ce230845a9cbf02140244e49801239d270bc59d0bc603324c2c0f700e11a0e3388e490d06261472f4a0184ea0764165498588c2053470b8aa9154a05844c28a011b1d385e0be811e94030cbc76249859d42053409d829908c2261408f81d90389264e4c989910595249650089ff05951a0e724846d0ce21a0c492814d1c2d249634184611ce6047c090817d02ce183431888e504ea29f469c8ea10276076411a89249d8f38540b34eb18712134a729ceb10c5a1824188834d1ca60bba762ce7d02cd3b0e00086291d250f361e680bc9d83079425d4ebf8cc2146a75ec55307ee189275dc20f03f526162a389a305f20d541ad898486df0dbc17549d3800e168a341c9a30d060be41d2863b13a60d8a75cc60906253ade4aa88e49d470f4c1c04e49834a19c4750846d1a9e3a8c2368e491a720cbc188834d05de3ad61d286ac9d670e4c7494e498c6a18a44728e489d630b4417882ed1ca70e947294eaf830a00f2756c3a506fd3aae230815d060611fa754c37f1d4f0bc4752c3a505d93a8e338846708da072c2a389a30d060be41d284250c760d8c1718e0b070a0f04204836b06fe29142294ea1829a04e274fc36b06b92816502863e8ce311a43384e9d8612390a74dc47f1d33077c4704e978012168a74ac0050b313a4e19782d69ceb166444f86091ce93a460d285c09d1f245c62d4e8d85320712211c5490a860a742114e69826a120a71ac15700591a0613c8566847708ec29146719cd21a043388d128d07117c17c8e3505d519c60c186711b1e0cbc3414671830613c44d182f908be0bac1a684250ce20c4419383b307820b7a745c5f91d1337b40b44e8785f60bb2742c04703b209ec0cd4e8388be0be41714e8192aa0b5a73fce7b0bf939f63068e7b8c6237ec73bc2d31ceb1cfc1884e698d02397e2368d4e9c6b0d3471a82e29c9311b469c4e3f82aa04e2340ce491c7e1ab43404e5d8c520b4a729c37f0c96191c304862906221cfc168489f92aa0b4a340c469113e1a0467f4e4b800a1672724ce3f113e1a041d282ef069a0c4431a862905da) (q (ReplayFast.packedGroup 6 0x23b40e3806705d2013c40588f901fa03c41da81d0859300942c882c7056a23ec16484a3038221b2187c01f089e11140e58345004a15ac187402590aa0092187c679089e11140e583450a4a10f416382bd0f5e0c3c0cd83e7097316442c6862b10862174246885a861f1ebc00f844f088a072c1a28691059219ec25c42c98b22009418782c911f605b4251886c8f5f007c227844503960d142c886370b1a0f7442b80250a4e12744814691888a14943d7462b82fa16442c68de7061d007e227844503960d1408d85910b1e11ec178847d027e149431b843d1566007c315832f145e2aa432183dd02fa0f9c187462b839629fa00fc6370396046c2c8858f08f60c0c23e813f05e2113c2228345156619e441b85910b1e163455f8a7f12d6293c2a7832f000e239c48189070c5616cc010801f08da08cc1df836903ae146425b83fd0d21063e086863715420f742228525087a0f9c0e58a7b089e0d142c8858d0b16112c55a8399071223bc48f891d12360cc419482db0a52063c467885303263c0242bcaa1065e29da423c315069a3c3417748398d3637b40b484930a6120ce125816a8c6f2a4431b84690cf62a52416c58f0b1619023cec5910b1a003c444852710fd18de31b8a428caf236c06187c08c6f11ac54844f987c6092c6f444999e1e2aea24bc48f10750b262c6802511fa14a41644491818a1f3a187c5910b1a1e7216dc2c705860af415a830f066a2634197830e82370b6c238811a861f29ec198899682370b6c09f8499061e2a4424b817d023612445114497892e12641878a9108aa20b424c846b1485125e2308499061e297424c830f151a288c0c18a9105b604fc248c45f08ba29cc54981130bfa383417683a508d22a5432b888e861f0b6c09f8499089e111422f845d08c20d14474830f09220af4163819b0b1e163455f8a2f14fe29a4197818310922274423449188c20c3c474845d05b604fc24b832f05d60d342488a3109f2044c1888dfb0bf912461978461057a0b1c0cd844f0932111422f834510c6113c24c843d06ba111422f8345004a118415e82c70336260441984a3091e12440328048892f118415e82c7061e066c474844f0932111422f834508ba0b0c15a8a1f14b2060c431885505860af416382b5143e060c54085910b1a18dc42c430f91d2117c24c8455089e10f4175835d061e05dc0dd84971dda117477b844f0932111422f8345065e009424e8832892f118416d844f0932111422f834508ba04fc2c6844b157e28bc53f832f1066215c554889d07120e64478430f889e126421e846105b60bac1ae834d11d2117c22e813f08ae11542c6858b058e0b0c0be886f02be125c55f8a2f14fe044c19785fd0bf237ec32f830f09360f4c2a7883890df0af416381a308960b0c03f80bd0051125e2278499088a117c1a2845d027e3c4424b886f1501125e230845f11ea127c16182bd058e0ad450f81130bf2197c2278499088a0d1443984970c6f153c31b8a8691eb113c24c844508be0d14437c32f10dd20ce2278499088a117c1a2846108ba0b0c15e820d106521be0128591093e127443748e994962aca44ec4cd0996170a431c0250b22127442248578b1e1634483848f108d20ce2c8858f0b1a240c48084cd113920b61758f1102ed13e655a818314d50b6e27c882d0c421274416883308ae16442c7858d0b16244c16d8a3f0a190b6e2c68591105a20cc48988570b22163416d890308be16342c78591127a188424c84b9090613d4174893085b71264227844505b520b6419885708c213e424c84570b22163c227844508be0d144cd845d09060c0c528800f121a2444480882d11d20ba447a84f514662b1c4b7854f02822b344318a53124e29b2488c49908d212e2486c5910b1e162c22584450a1a0ba41cc891111d2243419784cb150129462278499088a0d14246849d0049266e42b84990c6e2a642a7845d1525249e788813890c7115422b849f1e1520ce22f844f093211141a2885709f2249c4198862924f129c3104833894220ca431c4a7001d0b762c8858d0c42128443142db868a0b6c16e8e4290af13e478f8499151a115c2c8858f0b1614341d28aa10c6e2aec1ee83830c8e18a422f845d090629ec55a82f107120b5231bc45509323c122a0c637062513e622f8a7f0b22163c24182f109322a44559832f05a618bc705845d157e113c222834508ae13e41d28657155113e6012858f0b16143456084f309f223da24cc4990a82266c5628ab30b1e1634225844510ae2b0422f845d14fe0e6455f83890a9e1884279892690af115422b858b0b1e143442b899b0b22111421e83eb064a28fe174848290af115424c8857023628bc15e82c7034604fc2a0899b158a05f4222843d07d6282419183e1064e0cfc53f81130c8617f41788e0d1d4a0e0a4cdc63d10ae0b1c15e8f1a90af126422f8a7f0dfa266c2a0849908be29fc22b858f0b16215c35683a50a1a13dc560499b95660c9c19b804b13352486193804a90af29fc559858f089611141cd838b10ae16442c7858d124e123c4904923956e060c519454195521266525854109323a242a084990a4a18844478ee48933150424c8a4b08ae163c2c5845f08ba248c247854f0926003c540856b158e3ad42864923888a1174225845f0732150422b85910b1e16342c586210ad6) (ReplayFast.packedGroup 6 0x7ac2a78abf09d220dc0fe8171145e3a2c08b41eb82ca0094031858d1c423c0446d8aa907c228220b2c0250e1229a2087c8b5070101e6735819a804b046c22d806300f205942a78527001e123c00f80250632215414681eb0236163c2c6867b1dde139c274838503fa043a0f5c2c7057a0ad40e081eb033620dc77b428d823616442c7858d14d6139c274847b070a07f417882d914b239c441b8a1a82cb127c031862100f20f4c00f82c7056a05943ce81c506b2129c41a4165893a188203cc01f023616442c682c7056a116c16181650cf6070403c8837051a0b7418e8883094624da16ec6f30b510a36031854f1ded01e616382b502ca19ec0e0811b08b60a3415e819b00f207ac0c1846b142d0596031811b08b60b0c2b5828d0b1e163416382bd061e28cc0cd892300f2213416e854f0a522b1c0b284e90c0e07f479042dd8b1a0b74427430f80c60b0c2b5801f0b22163416382b5106e2b1c2a7830f126e0c743798efd0b510c3e00f858d058e0ad425184a10cf2070443c831d11050b0e00f858b058e0af415a800f0c42009424783190636243c42f87c303363bf4442428d8236007c22d858b058e0af41618869137e20dc0078621004a066c247828c85870b1c16182bd056a19ec775428d8636217a087c11b0b22163c235846914a611f423d81cb0cf204fc1788a831466248c0874171803e122443d4079803e0c6418e84b880c7046c2c8858f08fa046c2c8858f08f60c0c562886b058e0b0c09f815f00c6046c2c8858f0b1a11ec0e5867905e22a1c51b8a35022617f431882d500f20e1473c8ac881f30cfc38e407983960e4c5434063803e1224562811b08b611a42628acc803f01e400f806313d902d60c2816680f3018c31b88e90c7a273427a853f0d0627a2031c58f0b1a02d4031828d00f213d449a4079851a018c4748171016a16442c782c7057a1234249892f10c20cec0cd8eab051a163c05a80630b2205c4474848d125e0cec163811b0c6e0cbc193844b05860ad405f80790166257c4b582e30bb60c3c17488211052026c0e080f911750cae20e828f1cb50a360b880b511d2007c08d844b0586299405f8973016601e62c8858f0b1a1d5c246875a80c705c403183ab0c6e072c42b4063874a007c03183a7156214fc5564063803e0e942f682ef11d205c442a841b0c6e0ccc19a832b016a163c2c68581089e10f42d6865b0d5e16ac2b982a5051e0a341ae804f00f2018c246888d00ca1c7a031c5910b1e2084031871a8bdb252429f89468bbf2aa41d58ac08a7f163c2c58e4c82e3113c2228f1702e113d62c7858d0b16112c222843d09ea0fa41d9854503e6143a27ac44b087a262219dc11b089610f4135430f816a046c227844b087a0b1c15a835d05de20a40e2826b931238b20b8c0b511d216442c78025120209ac47584a10b1e02d422582c3023605c42e580bf0e9202cc4b5426b8b1e02d422582c3023605c42e580bf0e920b8c21e82b505d223dc04e80f71011063e25084a3140905c605a85910b1e2404474802502e2127453f4171816a16442c781710c7a046c23d88e9004a16442c789010b1a241c24782f10c6e16342c58e7d05a618b4304849d06260f4c2a288f314d105c605a88e9003e16442c7844f088a072c1a280251202127456240f9823616442c7886500e102d605a85db0dfa05c4135830f0b1a162c227844b088a10f41f4854503e60cec1d985ed031e0bbc07c813d00ca3c5c023430f803e29bc509801f15621ee42c7858b061e13d41d2864089eb18dc1ef88e9003e046c22782c70706230c45e864b069a0c9c5328ded008e18ac04289c902cd0c3e00f8ab10c6e112c21e83b3159a0bbc27a834d118509ae08d826b061e12662618e2c861f09ac00f8ab1003e18dc50983df061e3c34416430f8c6e007c32586090626072c24c426b816a007c31e830e82e309ac31e8170831f10f422583b305de0d3431b853f13e6291c0c78a5282e309ac37e844f088a0d242ed801f0c6e1f143dc8a1302e2177c1ef8ab08bbf1ed440380c3118d05c600f8a130f7223a431b811b03f22ac422d83df02e212e2135c6fd0bb6177c16382bd033e113c222834911d218dc08d858f0b1a162c225843d07d2151425c824903e607bc263850f02460ecc2f6898105de0f7c1a689f704d637f2348c83f0f06030c3e7449189221e0a2f6c63711d22ab43418a608bbf007c4cf86370f8a111421e83ed1426113c1a488e9058e0af415a819f14de097425c8185092e032441f44978ec21f4406387cc81f303e429f844f087a0d7417783a50c6e163c2c6858b089611141f483b30a8a130c2878249041e19ec4f989ab07be177a07cc44f087a0d7400f80f90c6d0f5e02a805314090ed603f8028861f13cc56642db81121d12164c4971145074606d85f30b5617b20c7c3ab118502d6227844511d23c5c0124067816a189200fc067003e2374033811b0b22163c23d830308fa0b1c161815f106e063a033c01f089e11140e58345023616442c7847b06060b1c161847d0a4a18dc21e82b5004a0c3c0af806705b60f9c42b83dd0972064c0e08f0110a1019e187801f089e11140e583450a4a10f403383e70591019e187801f089e11140e58345004a15bc2b6811b0b22163c23d86370b1a160416382b507ae0f8c2938903120e128c25984a110e2)))) (q (q (ReplayFast.packedGroup 6 0x414021843f05662ae43c0857b031604140838775083a161408586d301f61e6c3de81d706d2225431286950aa2146a3cdc451058a12ea3c0c585020e042c36980fb08a213c428c8695112a18560e781d70f0e3b043de42178a9a15dc10b85450086041c08586d3005225c400b80150f6211e43c04029821604240148479004d00a608581090051085e21f82b30afe09942c28105020e1dd4142810b0da615dc07d8451058a13c4281879b013608a425d87bd03ae187430a8216808710fc15985250afa010a398c10b020a1b740eb87fa8e5b041408387fd018a1eaa0e5c105020e072a393c105020e042439380c50e5919fe06a85f28be3030c1ff881c8aef041408381090e62030c39544f38b0e08cc1df8e548087111c15d85250aca042c082810708a2062c021888d0e0617c427981cf03ae1f6476088d689e7041c3d38447057614942b288db07fe09b408287f9083a0a3c084874302161c0c2c180fb111e225435885770cfe235c27988d908e623141b383bd0c4919fe07d88950cfe042c3878702911f04143fc841d02121d0c08587030b0603ec11782331056236423a88d706d211e425b88c50cfa0ef42d645f1820a041c0c58447057614942b28043111a114416284bb093a235a079c09b045217c40794043820a041c29685290085223608281070a4e072e0e587fe9113042c08382bb058a011c0d1488593f625ec19a8a0282cb0cfc78c832302ca0b8a165c157027600b424082390595220e04782d690ff0f4c192487b85d60bbc17883a50e9121e61c6838b1a010a5621680f7055a0abc14d8295041a07ea439c873000a002456a8871173521ce5c48c1300062b9c438c303119521be128817890db0604089486b885203da434c4890641218e1ca839700c501861a881b100c12186176836d05dd217e708811690bb0c8c1b5832490b7000c1a88e1e90b318bc42bce0b10a513b610584c109d906d60de81b50081215619f831e85ef0bdc172485387160e02428c1811c0a045c427c5cf0bf5086e10d820503f5213617c845f08fd20f62288447068a20d241bc1c100d120d60858107008d20b61d58f229053088c21144ef841613ba284c45d0a1120862a785949017042c082806a9013042c08287ed86b201aa3e8c13f004d1f362a783930402134a3e2ca0d08d2281a3e1ca4108d62a3a3dcc51d09d11ebe13685548f3b117428e84808f2f18a42fa82d5011a04523adc34d00d51d662d98596846b08f411a813a87070f841c144d586060baa0d0c47d08fe0f3c12084d5098a148a0cec19d05720682387c1d706d212da03dc233077e02dc387807a8eaf0ca419686588ea70f841c043c987920f0417641a788ae069a3a4c37f0e8b383c16a473b853a109c285857e8e3f06fc034829b02791c761ac83208e37121471e47098ba618ca0f5c13b053208d40f546fd88ce0482379c239027510162028564857b06e4020426f832605dc0bc82bd04dd19ee1c4844a8cf30f3c1e583628c87122414c829102f519062a2854b097e159a31ec4890642389c31bc2eb05de05c620f817084df064c78985df04de048a315c3dd11a9188677985548bdb06940bb426f84de076c02045df83263c4c11e81228b7f052c2df45db8812018a2dfc11f04ea04822d4c42b0af91646215857e8b1f02cc01044fd89fa1a2a2c6c157027105c61e181708b1738c41c14581891214fe0bd84fd827205dc148823704e113ee1a88061862a16fc03044f5891205e2138c1e104e2010225cc39305a9127e4e1895308a7042c084814b004d113e08581050889112e21e82d6888b06ec034443d9c1e0e0221ac10b020a01a2210c43b08860fa21e8c32f06210e9e10581fa867701fc0e48047066709ec72b43198a0a08ea187c431086610d429482871da1040e11684cd0205091e13e8564817f0f4412380be85bb130410481fa85970f4405e42c788e2116a161ce230acd0af60bb829302f1078e025804703c6021215ac0090c72175403088cd015d07d60aa821d0275003e0078ee283d7003c5004171801e1d620b2c00f1c9d046e007842080c7003c2294041801e0b2a00fc95505a9003e00f800f090a046c70c4025830622ca007c0250982018c0078621008200940b284c51ddd0596031800f0c420104012854f098a3c7a020c1651565003e01284c5001e2b04279800f004a01042608abe808301040078ac11566018c012858f0b1a153c47181f502e10106031800f158214a4279804082e313ec45f40418b1e163478189350bbe2782007c0630ad6003c4df8041107a283a020c171004a13140204171804a018c3108171097a2aac2a78aa082e33b9c55441658a9e2afa007c02508b20b1c15a800f02ca071c0fc817a82cb007c1ac8e211c4d01067728aa8801f19ec781802503f20bb40b2867b0082003a021c65710390106310802500c6163422284c11c42010c0fb81f11ca21fb402084fd141e0f840f541658cf6003c0b8802500c6153c2608e2103f23c0c563816513c90a36452873b01161e5a0f5c91d115602343a9400f82e219ec00741cb818a1eb2007caad1552018c08d85910b1e15ac007862110aa123c23e847b0cf2072c09f82f1144e190c53b41719542009403184c51c4207e455b8f0313ba05961d587ec804b007c08d8e2b11d2018c08d858f0b1a009422d8a6902ca) (q (ReplayFast.packedGroup 6 0x252c0c586950ffd026e0828017020e01e439383bb076e0ef43fa87f70fde08c40c5809b08e61cc408287fb00f6042c36e84790f92005403e85c90cfa12dc25082e90fe5026e082810b0dba041c3b48451088e00c401a83390fe101ee082810b0dba0da41b387fb08e61fba014c079020a041c00b876907f2042c36e872701f616b421b86a7023a00a43fd847508e61f243f781d30c2900a603c8105020e005c3b483f902161b7439380430576111c25881d7005213242b381cb0aea123424787f1092e01ec3fa809b01c302243f1409b820a042c36e82c10576026c018807d002a083408c87c881370aec2288447058a068c1a5846102320b6423f407b820a041c04587688053041408387690576111c3d787ff0ace136c04587f4802f01e439381070576111c06280170ace00a439684db09ba1e8c04687928053041c03c80c50f361064082809b0316160c22382bb002e159c26485650c8212143938233077e115428a810b020e1b243d4836901f61144223847b0a361a4c2d683f507e61e8444087a2802f042c0838079018a1b243cd87a906d2075c082809b0316160c03d84190e4e010c07d81cb0a8a0fdc55c80170e5a08cc1df86250b5a154c349851a802f042c08386c9005225c400b80150f3e11e43bf409b820e01e40628451058a026c25d87a8813701ec03c80c5087e041c159857f0afa13c404d872d01d60fdc3d6853701c103ae03c87270216041c06286c906d2106407d84f2813710fc159857f0216041c06286c906d2075c2c484190e4e03ec15d8447050608c43cc87a5013608a44ed83b70a3a159c4f18ebd0395038608382bb088e0fdc1f987ad0f46135c2b3407b8216041c03c80c50d921c9c08282a5051e03ac073828b0512062c3c687990f360a0c3d4872d06d201ec00a861d0efd01e603c8451058a038425d88d681c3042403c874301c223641df8233028a041c3d3810b0e0604143fc80fb0576111c07786570aca159c0ea80d701d9075608287f9020e0a3c2a8818a81db03b41b481d701b21892076c1d701d903be0eb823304da0754076c0ef01da0aac2e4867e83ab09b41ff836903ae0efc1198625086e03ac08e867e81c3051403c81090e86041c3d3810b0e0604143fc8043089a0b0407d82bb088e099c070822f045208ac41588af113211d414188d703160da420e81d50ace148c23c865709e223141ff83bd065507560848743020e1e9c08287f901f6132426f84dd119e195c1fd83bb0c41051603c81050ff2010c08382bb088e160c2c2894b0316195c29b82c281c301e4151826703aa04243a181070f4e042c38181050ff2010c07d82bb088e0b14155861f01c2172412686a30c062314130882b002a022c46782170ace195c23983ff0aea051446b810d06d2123c03e88410062068a130c0790546099c0ea8260854704143fc8107051e0a240c58283115d099e08380790f4e04143fc82bb088e099c13688990a06195a130c1090e86041c3d3810b0e0603ec155824d08f22312126c5c90c29085e26484db0cae0ffc2aa41d582161c0c0e981d7105611d446b40798086042c08280fb020e15dc03c80c304c61b840ea842f086610c41dd83b7077a0efc40a88171006206c10b823103160934130889503a6075c3e5847710310986082822f08f21f2a126c44d0582041435886a90ae613c429184c909b61332118c43f056614042bf4217820a041c14082870fd60a0c0c541d5820a01e4061810b0dc2098c2bb82c101f6041c15d824d0f9600540e9822f042e062c3cd88190b120da413082810fd60a0c40d80d500fa02242e287e70cc2180c28d823109920752130c22f03a6005415585c90af5085e2bb822f0216041406186e103a6005413180fb08a20b142c18287055603542e4807d06d2085a126c10500f2030c08586e10aee010c07d81070576111c130824d054608a4119822b0fd6206c3f3847510320da4141818b07fa13c42828817083615cc35785ad0be2140e26e856687fb041408380c30506062c08586e106d2098c22680fb0e9608ec2f8881d0a8a132456585550d4a1a9c1fe85ad0ae21c3a141c43f0566140c2bf424d80f2030c0828107049a0a0c14082870fb61fac0c5861d826a1b4c21f82c505661872369c2bb088e159434ac5510acd18762bf857d0382130c30bc4870a91093603c80c3021604143708451058a09340eb8216849b01e406182610216041437082630aee03ec15585c90c2a200c1268479103513362aa881c849b01e40618105099a1f9c2bb810b0dc203ec13082630556172430a880308ee206430e8617112a1aa415d8447049a159c272808b1029133603c80890aed093603c82630186010c082810705760b142f8881d0aea1554266848f0fce125c08c819b02c2093230ac01706ce15ee06a807c84c304142c48587103211d440d42178976206203cc577020e0aec22382170f82159c03c84dd09b61e5404687ba80f3041c10b87c10aee1efc11983bf020e1efc2c38447057615942b384bf099204143ba828502161b4c07d8451058a117428d84bb0d2a1ef40eb889504c2097c3c387950aa2152c24380788aa310fc15985370bd615fa10bc105020e1dd4142810b0da615dc2288265042e1efc11983bf0aa218542a68545077e08cc2c2843f01f60acc44a86950a3213c42bf4551820e) (ReplayFast.packedGroup 6 0x185c508854f093619bc076c5ff1cc503ae2c5831280fb005c04d89fb140e01f45038451058a12ec501843f05820aec22382b3098612f42b28a110afa282c492854f07ba24dc24e893a813700a400b8a030576114422382c50566389c24484f5064605f419384bb140e026c2b38a0b01d603b427884c3142216a42a7849b0cd61994077849d11be14b449b40ef8a9e03ec08381090f8e250449d875d07f212cc20c84f30116133a076c0170f8903ae00b8a030a9228442a7849b0cde17fc22d84611cc627ba04dca07091216bc25e807d88d22832014c447057600a42b3809b0aa201f203cc10b020e0c9c442804d0cce2222014c02901d6098c04d807d00f2041400b8a03087e042c1598a070afe130c2a48485090e27ec4fa80ed01de12340818043934a202c1a680431409040e1a881ad140903be21f810b020a0aec22882c5103a1b8c3e983f9033e00c40e8804f06a20d7440840ed84c6042c08282c50566123c0b18185103a1b8c3ef83f91cda0742075c029020a1fe41fc810b0dba026c03e8079002e280c21f8451088e0acc503857f00f61214243853713f627d43ff826d091a123c3f88dfd06920d4401881d080f7130c15d844700f5026e03e80790052005c08282bb088e19042a28a07090a121c04d8801094603ac3eb409b820a005c03c807d140e0aec2238641090e00a408582c50566098c04d83f901da1b9407781c5009e07440188033033e1f52077c9f5020a0aec16287e10356058c4f887d51d42066a076c49d140d03ae16282b30382281c22382bb0ace116422a84b101d60be4426847b026a13740fd40eb93ea27ec501810b020a114422389f9068a20f419786df12f600cc0c7409b940e041424e881e80fb005c082843f0566284403e857d013614ac294881e81373c743fc407d820a005c50884470576159421f82b3103a1ffc296857d104d01e600b81050576114422382c500f2159450884bb0ff62064295882280f3041400b8a03056601e404d856901d606943cd880f0b22281c03e84c30a9a12bc2a486730cea12142438dfb0b4a27ec4fa8f15062103ae04d8079020a10fc0858451058a0acc25d857f101e130c03e854d0a921214034835c813701e400b82bb088e19042a284850a9a27ec501810b020e026c19380e1808e221204dc311092a18d203cc017020a0aec2288447058a0acc1a6807900fa190425d8a07090e209425687dd1016071203ec451058a12ec08282bb088e1a544114079869a005c21f82b30a9a1514503857f09861524242807d13f500a6082810708a20b1401484bb0eed00a608281070eea1da400b8a03087e0acc50380290ef614ac246848f142215142bf84c30a92121424389fb13ea01e41a6807d86a2202c4d24079887e042c082810708a21dbc502835d008706940344029820a041c00b8a070576111c2b285670aa212743be40178052041c03c80170192042c08280c70d7e1e6c3bb836903ae162408487230086113416082bb08a2111c04d85670ef60fdc132807d031615141438ab915861234250876d0ede03841dd83b7077a0efc3b887730ed61de416c852308de13fc71c834481c3041408481070e46113407d85930c4a1aac11482330ae61d9c3bc84f1047501f60838079002e032408280c701c21d9422382bb0ace1dec13283f70052042c35f879b0eee0da40eb858902121c8c021843f01f6114416282b30afe15f407584c30a92188c32d8485090e1a8c2d58557091a123c3b684970692066c018811900fa00543af40e1802e041403c80c9018e041c22382bb0ace1dec13283f70052042c35f879b0eee0da40eb858902121c8c21f80fb056608ac070857f09e203ac32c86250cc20a04081876705061de2075c107020a042439183b7077e1dcc118877881c301e400b80c9020a041c06384470576159c3cd87770086062c2a2849d1585026e014810700f2005c064810b020a031c35f879b0eee0da40eb858902121c8c02180fb0992026c3bd83f704ca155435385ad07760edc1df87710ee61de426f82310eca062c115830e81371324014810700f2005c064810b020a031c35f879b0eee0da42c481090e4603ec04d84dd09ca1de43b88233077e0fcc75f86588137111c15d85650052041c03c80170192042c08280c70d7e1e6c3bb81d70b120424391804301f6114416282b30eca097c115809b031619041438485090e0aac44a85c90d62145c2518763038a013c2f980310692067c3b68037092d026e0838105088e0aec2b284bf02161afc1b481090e4610fc07d82b30afe14dc278845b09ae13643b8877907e613ca014c079002e03240838105018e0424391843f0576111c1598415082e0f6c1ec8773031615fc2be85071512121422d85490ace13842718771011a1d9200bc10b020a114416280170dba00a41b484bb0ff500a622882c5097601e439380290e5a0efc07d8105020e005c3b483f901d6026c0c584170b5a19f408586dd0ff61274387409b80f21c9c014872d020a041c00b876907f210fc07d82b3013615fc27884f2813701e408280170e4e10541ed83d90fee04140838769087e0aec22382b30afe15f42838a89090a152422d856709c6038203dc5eb0ace1522014c0eb020a005c03c810700f6026c0148415082e1fdc118818a81d7041400b8043020e0aec22385830b0a))) (q (ReplayFast.packedGroup 6 0x1f921cfc3a1176a2edc5c48bb9065e1ab41d283ab073e2efa1d3c2d9060613540ab8353027204ec77081d709050e865db8455177611a45df81f517120e7c1d2868d0d5a22e4193800506422b541748e34873f115c176846f04461442132c26505ad02fe05f839307332f3c2358c0a8673092c6f1411b86722eba05fc0bf02360d9c2358b9508d62fcc0068c03065e0b0c5d3411b817e0e6408d836788d62ff208dc45508da11ac60689b718160d9c191832510ba0d041ab8063075e046a1b3cc0307a60d9c1c04399817e0ce62358bba817f2ebc05f8b8b178e2f2c1978e930c5a18cc3048338817f2f3405f846917a102fe5c58bc9179e0b3422a80bf06d20f241cc43698802102419140bf97960da416c8ad708ae08040598737017e02e411c851082370b6422a887b05da21841ab82ff00c60d04191811b03c50da61d2837f06cf191c1b2c629054a0b5a19cc5a3062200141a684d515ad0cae1ef885286330f7c18a430f97ee30041bf86470c523a4c60342e182fa17b216cc30305d90b0e1ef8e02857b19343a942ab874211041cf42a5840217d432e8e6309263ac2151c25100810a3e5c7832f17250a0e1418bd6851709240d2817a85130d040314287888e0a161f580168507060c5fd428187262ffa136c1830bfa398a133c321064a0c9c1e9844a84cb0f4c12f42638642098631b832484bf0c9c191424f812e398c126c0d302fa012a123c64d070108ee29f813c81e30dac07842338b0204f2118c46509d9086e260821a84570ffc2ba422989120c8a10bc29b10d5075e1e2831883ab103c12341d1891205ea0b7c4130f15047609d813d0292051c15e4103848602f2079c27d08161592078c44308920db417182e108c60e72077c3f108720fba070ce050b9a0002061c0c30f29036e08581070dde00d43c3409b8a6a259a03ec10b020a2034388805310e901ee0048e1e802f041c077810b002e010e0be8044802f03bc00b8029864e20d200bc07d05760b1404d819b0086005c085844700521594508807b03a2036c29585270e0d036e382852d0e4101ee00b8a11088e0aec2b280431406042c38187170a52153c38c8a0b0982119410583a7050613a2014c02901b6038421f82b3090a01ec2bf40e1805201f400b89f513f60c4c31f85a502ce281c0d2810b020a040c03489a481b7010c00b807d13ea042c15d8451088e0b1432087190976281c24280e10e2900a604d807d05760b140cd80430052036a070c18f13f5036e08581070d92042435b844d088e022404586f90e02082c1ce40298052106429280ef0062010c00b810700fa27d40858109050a038435983f904c605bc06d40e180521064292809b01de01f415d82c5033600c40218017088e03c44fd84850c8203841fc826301b60f9432985e881c30a1420c852501e6038408581070576111c1fb86950dad03c603e82bb058a026c0cd8043002e0b04159811d01e603c41ea892481e7042c08382bb088e099412f86d70d8a082c2b340f1823a00a420c8029050a010c00b810700fa27d45018943087e042c07d8451058a0acc07885ef0976281c36a8103031e12cc25a80f30db2164c363857f076e142c36840f1802e01f44fa80f1005104760148285083203bc018801700fa27d41fc826301b617a42f780f1823a03c204dc0ef0062010c00b810700fa27d4014810b009a1ba437786c1064e0a1420c809b07f2098c06d852502df17a42f7865301e20f9408ec103140d03be021801700fa27d4501810b0576114422382c512f6067c0c280ef0692221437540ef820e005c021807d058a0aec0cf8a0313ea25ec0c2810b0dd21bbc04d85250d82098c1fc802908320a1418580e187ca195430c824e8137042c15d84470aca284429586f08087005c03e8043013627ec19382bb088e0acc191831f090a159450885a9106a27d4501810b020e0aec162897b033e00d40c280770f0e149c3c4409b864e042c083830b01c1010e0838017140601f44fa810b008605f40c2804512f5010e00b810500fa27d4014810b013627ec1eb80428137005c03e89f50052042c08287ed134a014c0288ec680fb03bc08e8107002e026c03c810b0576111c0be804d12f605bc01987b50f4201f4292852b0aca1eda0b7c017023a042c04d80790dfe1c2c03e810b0576111c292852b0aca1c3203ec107002e04740858a0302fa01344bd818713de01f415d844702dd03be03e8107002e280c04d89fb00f200a408580ef13de199c4bd81d51422185c2a6849b0cda16ec6fd8311007a0d34085810500aa01ac4d241d5802e047404d8079087e0aec22382b30a4a15940eb857d03aa23f4296890a83af149421f82b3119215f40ea416f9422121c30b86270acd03be03e80171406026c03c82bb088e03bc086811d00fa005c04d807902de185c508888910862124295883e83ab0ee42938529118d074621f82b30af9072e22e851d08f5062e22e851d08f905be08e8107002e280c04d807902160aec22381090a9a159424d866d0cde18c42ff816f13f20b4c089811705e204fc01789570032220c365416f890e0d9208ec447013611441a2811d08c6041c1a4810b008a005c03e845b02de281c234846b141a058e4f88145844604f208ec10708a2111c04d8349021601140be80171406199c4f7807d00f20aec077c5671416) (q (ReplayFast.packedGroup 6 0x3a145c455001203942ce8e810bc60c9c191832107a60d34068828b0b810df61c5857284cb0e2c13286850f990b4619783df01ea18d431d86291c160df416845c588aa09822d7c32f1ca5010e00680e5127e06a402180cc8b5b14b408145ab830616a60048593835a3b1a2c8c1df05b1162e004889e8b13178c0684583834a0ad22c0c2f11cb915fe2358c9c84c32024130457b86b2202431e45778b460a46328863305210afe1c582be8aeb0ebc07645738012124a2b8c469191d09963188e0d04c915265dd8a2d0a9115564438e948aa311742a88c0a8aa7060c2a24551957a15261ac863c8a8b002434b453f874a399a29ac511053b0a742d443af85fe0ebc176436988aa0da41e4839a84c31c741ac82608a5b11042248345067514ae1ef8df88a530e4c66284a10b3a00047408b7f0b9e17d42414527871a0e02292c32f0a370e4c7404517866a37ac76983128a2b305c1ec8c268a0f11746a3450388ba36ea280c327039110c622f843089ff118422e8c3689fb118461744f788ba31da279c45d1b6913c619b840388063812276c45d1b5913966528ba1083a3252247c0e50b3a1a842f18249019a05ec1e9848e89c733cc671841d176d138622e84611a2900fe6ff803e89bf117461144dd88ba35e2258c45d0961136e22e8c6e89b304fc12f442d885a03da266c45d08be364225bc45d199d12d622e8dc48967117466444b197fe354420e8d78895f0cdc0c3803e8947060473144a18402038224dc5cd1c09125e19b8e8084e7061c73140df81be09cc13d8178892b2d8c5a2841d16c1124e22a8e810b460c9c3288ea306450996132885284bf088c09d405b88aa034406583d304be220a021c04300b5123e192848d834a0d342e042e188aa0b84072834d0b3237bc19285e102fa0f4c0bc824901a1010e03980d30085120e193824e88eb3a042ce85fd064e173c12742e188aa37bc17085c088e7060c34444378c1a24fa219c0c7012d10c622e8d98885f088c4968f0688430694419441d889e106e22a81bb09fa222a133c38904cd1066100838d08250fc61ef832f07e2239220bc8b51e0d104e04a884f1e0d040e03f8102882305f41ec424787be091a081c3b5020600aa207c07f1d0a0722203c20107260254201c70905ad0ffe0c183fd84963b2a1fdc22311150fe600681ab1d8d0fd61c6832307a60e0432385cd0bea093e100824e853f0a7c07b426788aa099a1f8ceb90c590eee11188b2873f08045ff433d87820e6a187c455032a21ba053c0450092104472b4081814e0c3c04041df89aa055c09c813b03ae077a187c235041a0c3c16c833c861f08d4106868d067a055c1f942bf8c623834148cea905a90a261ef88c10625020604080a684eb0034700424188da11ac606423f865e39d208bc3250642107c20183ea81db0d5c14440dd808a23fc025408183de020443082d9067a083415782bf010a03b40cd804501ba395a076c455038e05ea040c29103fa0e9408b83f101020adc13b8275067a1a34025839f07e5020616680ed05220e9408b808103da07bc22b8455041a0abc15f823d047e09041f983f50a920c3c21c843b068a0eea1fac6811122110c06e81e2861f0e941fa830f08da0fde2348bcc87eb115c2be850e87e70c0c01643f1976e2ed45dc88731d6d020620f840707d21084201804703c6012c04083ef84ea066a08bc11b022e191c1bf836786ce2f22076c1ef052211540bc817b02fa09d4106823d0482077c17582f105aa21ec3198bff01da2eda1f2c107021601121edc22300490cf613b8275067a0ae413b8275010a01121ecc25b02f10f5e22a81ef046a05e413a820c87ab153c298411783fa11542fa8629022e0b5c0be83270646101c02540a78522029a1e2cecd02d10ef65fd83891809037606e84110777066c72f43a18542143a19ec04b06ee0112144c33d05110cce0ab813a85270ccc024429187160a02064c2910525030e1d080c30eca031c3f340c38192030a1d0c793113203143f14293852604f21cfc327027e170a164c63305a902f611c80bc83bf0ba40ef82e911c2120a152cc0b08d2304209bc20f026d0a0e150857c83bf077c24140bf88aa07440bb8139027a05543218270814f02fc053839f17fe0b341558201054a2fbc1008bfb1d260cbc319862f1136170c2ff8665027e398c269813902fa0a0c16481b31c750a965fe8469180207d41d38b9115ba02e40598736851f0f7c465838105e21d12053c3a1014e2fd46028e930c5e382c42983df1751029e1d0839f059a0aac0538201051e2e4c16b85c306ca18bc09f86470cca04ec1dd84d0814f115c10082a50c6618bc2e98e0b012a0dfc05983a50756029c16c8ae2854b080416b82d505e20bb41d2837f0c8e1734152809502ae3b5a1d0c3a11372302c23483b998220a8e0fa8457044607ec09e813b0526076c1518ede87430e7c1d08201077218cc31785ff1c16199408a84d1027e04ec1ddc223173213dc1bf43b988aa0b5c16a832705e20c8c19083d306a629542fe8685022a134409f851502720ede7708482874311541d086330c5e174c705838106fe0f4c1d28323064a217417682d906820d5c17f806312a202cc10080948743115416b832706460f4c1c083a70c8e0a962e68201012a0a940598ade81eb0f7c18940a7844607ec44980f5014e) (ReplayFast.packedGroup 6 0x138a02dc03f00561382024c393051500ae015800d015e00fc024823f0a5100ae05780490826016c024830d015e00fc0158d2b1a9a02c62b9826c80570124186803f00562dcc016c47516fd00ae016803f009202bc0588475005614a40028b3481630c3401f8d75015e00fc186839304020124197823f080e170c00280b1027e0fcc58f402d882602bc264803f005a0124086839f0502100c1704413861a02bc01f802d00922e8c64b8ca70b92001457f802b16b20cc473f84a2861b02bc01f802d0092043410083930826100c20d841d16de0c341918b1688371324170441393fe2e8c20d8c96815f00fc0248413007e12d401f8049015e15cc2fe860d092a0ee426e44758ae611ca057c049007e00b40578413801a08fc25a40af82c212c202dc2010726100a024c02d007e012402d8393015e003425084130b8a03345bd4413872612845a680cd8b3e11d2057c0af007e00b402d8393040201240668bef1ad635044288b7b00562cbc191c0b30aea392a066c3930402132408685c517ae214417040af807e00b402d83930402012408680af001a12841918bef16f60c340668b2e864713242e282e181022d32057c0af009217145e484b7136613c40078b4c80b700fc016805b09d902be5f78a890836350202dc5c509e501262f48ba2805b00b421b82e10012104c2cc85e11c52167c30680e5007e35d4724833116fe01240be8545127e3532024c327009100b60048413000217342cf85fd1d2e18cc01f805b04020e4c2508f071d020b5404a813f064e0bc405880b3049e00b4568405b85c200242cf860d007e02bc02d8da91ad606a4093c18302cd016e209845500b6139409385c1069a0bac19082f1064e162a057c2e1007e02bc6d48d6b0aa63502057c2e10012104c2cb80e5007e016c09f85071a5635342d58d4e80b7002420985970baa16642f0859f0bfa000474b863301ca115c08a81fd00b609240fd820f015202bc753879685c30024209859f0bfa12cc17083230aa10b862598009082600042e6859f0bfa00fc170839309423a042418b7a896700fc2598437096912ce209803f05c213b2209c009007e1724259433b83fa07ea186c07f061a0c9c19d84410606040a015c02b00fe22cc186817d0a01100e1988402861b0e4c10084070b8602c43e840cd828202cc20940498092012c03980d300ba0c3406645e98b8a32ea2e4c3930402167c0008def1d0217f42e68327012e093c01c8b588b070cc473d43018166025205ec4691b5d00ae03f871f082204d40158027060202f2208c07f082115fe1a6848f835a1702170c00908aa0b84145808f091d15d62e780948ae70cbc73d4551801216742f180e508aa05e40bb8249034a03442e0830d1c91141e09d8139041e160a272c00d007e12d4272823f09d9139601f800d0b8a13cc0728597056a06c4272450387620d6c17744f388ba2ffa1e3c3c70205139622e8dca896f36a42e28bfa892b11746a84437865e3922217c42900d5103e03f840f0e3e1046034842d1be900fe230803e817f0f7c05f43bd87be168c05fc6510c7e234a01fc0bf007e0e2c43d8291069a174c2ff837d1ca60c9c1988c8b16b6093c25b437d87be2714429429587160a4205fc461017e0a5401f838b0522168c00680051a862cc40efc2d908ba077a14ac03f0b8a0a545dc42a388ba0e9a14ac2950b8a00fc14885d3174a117460282011c0a02045a74295807e171422e83bc817f0df400480bf0aed046e1788294817f00fc1c484f2807f118408d832f11ca18b430480f50cbe37b41c580bf007e3b0c0068c810306059c4bc8c9a817f046c19788e50c5a182407a86330bfe37b41c5803f1d860f4400283b9069a135457b403f82360cbc472862d0c1203d431985ff007e02fc1c582a308ba32ac2038f07016202cc09f83f315f10ee60c18668823711841c580bf007e0a442e985ff08ba046c1dc82671a120fd62358ce08773140c2358d46823717fc2e9811b04ce168c00285911611099e1008e631e0e02540c1813f016202cc1f98b1c823735c46858503030611a41dd8dc0807f0e2c2d78461017e099c1dc838b052217fc132800d000a00fc5e3811b162a351423485071a9209cc1d7830302062db201fc41d07ea00fc5da43f5883a2d2c22e808087730584272830f88d632fa01fc187007d0a8e67882d11905046e64082d119c102fe23080bf0716171415184c9052217fc133830f0236168c1d38369800a2b52187c4c91cc609cc0c1808116910a8e05f8267054500fe19b80d5007e0b5a151c5c505460c3c22e8bbc861f060c22e8c0b073211a41dd8c108547171422e8bdc852b0bb41e98de084cf0024132c38b0aed037e2cf8436817f118405f838b052217fc2e9826709921714166836902c2115c22a829504ca0c3c234846b05460ee4018833701aa037c3278771013a024a1dcc4c9010212545a9842f168d0a8e26485c5173626945ce827305450c3e2648bbb04e602045a8426589920e2c14885ff04ce1154004828b092e0994234846b07720a8c6408c9f061e2d5a1dcc9ef12f60f94191c17d1cc50a8e1eb85c5001e0a8c5af4265991a0994731841119b10c3e2ba83f4817f118405f85c507160a2c22e855113720e6423483d7077102fe2e2838b08ba282c5d4800919aa125c5ae857f001f02fc18781b90366))))) (q (q (q (ReplayFast.packedGroup 6 0x13b60fe8df289d7003c170843703b22b72186c30d086e2f22272c46b1aed138e1ac84dd05d60bbc282821703d601c47708864845735045e4822b162d136e1ac82ee89273a5c5e14483801203942c4859c878f116428e8e4d0a6e13a2117c4590342147417485350a19068628e81cb090207a447040bb8342120c1e38493045e33742bd8baf01760a5474b8c28845f02ec1c5822f078e120c0d0849319ce003c2548ced0e36136a254c24b07c212a43a983a50c96191c17688390b01136e2348cea890702ec249800f09b638ac26282950af606842418469177e07642d18003161d13862348bbe89bf131471544dd827a04ec1ac8503037e0bac2be84b289b702ec0d0849309b610841ac8bb1052a3a5c61544db890602ec14a85a5092610841ac822f0342003c13282a309b63a5c00281d915a9136e5c484b11875120e24980bb08420d640d0800f1776099400181d9161908be0d084930176120c14a822f182512de2348cf6896b092c254c3e10706204c3258ded095205aa259c4790a1d068624983c7034202ea258c1ad1065103620681e2850f12c45e640b1854638ac05881f9050d068614a842106b206842598ec51d2e2b5c00285a289673b145c5892b15d112c674b8c4486e70acc16281c483d7110c21d837307d60c7a0d0c00f03d63a840a682b3058a11444048121038a12ec0d08e2a892702ec1e384931bca12cc2588c408297114c0a544b1871616bc25844b3801e0efa258c00f077e0994762811c892702ec1c585af185e02ec1c585af0926321a255c8e507ba2162251c4bd083512564458361044a15f423c850c89270f1c05d838b05a233840078265000a0764584440788d234321e3c0bb080e0f1c2358483091f2e54005826489070d64210c38b10f5106e28e84ea882736041ec8bda880f02ec1e38de508d6319a1f9c2f101bd0f663a98e970ca10f1e05d83a7801a09921cfc1930245045e08b82ee853b121c0bd41f188d634220d3c3e3062502ee0d380bb18d9069e05d800f08d630c41df8c428177003c14e80bb03e202ec14e81a7001e00347628b3701660a8c6638dcf073e35dc125859f000218342d8883302d2386c0d2817d17fa047c1ac813f00da01cc00d439f853a02ec0d3800f1c5613142368dcc834f069c00781f1877e353a0d3c30d1b5502ee14e800f08d60e9c1cf800f05463b140d381f1077e355458b824b016622dc306846902d605a46a981ad095605f41d78bc9024602ec1ac81ef0e810efe0a6813b03da04820f8cd2b14be07aa0d3c00f1c5615ec0f881a7024205f40c9814d16de2c5c5e483370d3102c60588e2a876b147409180f389d603cc27443a793fe07ac64b439f801e11ac1cf823f000a3b144b181eb162d0e7e54481eb1a810a7614e8d12861b003411f429d853a322216ac4691a2d0b2e2358ce2857f06540ba40b785b20c0c05b429d801e11ac67181d91616001414e82a31a3222dc30684691a2e13141118e2b027a108467942a3890a386214ec23f1a0d0a3e2638e2c83b30c0c165414b8b7e39940a58f09027604840ec8299046a0102140c46d193509ce1978e7684df3a5c5ce422f9d2e2e6a115c35909a907ae750814d024207ac08f41cd88d630520c6c46b08d2327a0a1c4691a9104a62438626823b00140068b1482371444286829d05dd037e002858e81af09bc0c983e4816f0f1c1da40b183ee069c0c8811c8093064c2ef812303de081c0da817480870cbc6ee402b86a2123a009cde3001a3852007c02b001e307c015800f183a012422a84df052a0afc2ff86851cc61f340be81830a29003e024802b001e13dc1c9820118d6010c14a82bf0aee174c2ff85a50d0a025c04a8e051cc63ac426880d7045e004c0e683bf016e17642ee86a30c8a1814115818d028604a4419408188d231d2021c0491e0e17fc14a403f98ce11ac620400f81620fc41c580490056037c2e28081001e124c005800300860a542ff85a507720a8c575400f87160124015811b0016000c02182950bfe117401f859104e6254c0078ace80870e2c0218ae906ca0b643238eac8237168c74086510c660c9c16a811b045102061c5810d08ba2e5c10084f101022d0a06fc38b009200ac22e8c6904020d9414a85770c8e174c2ff837f012a3c1c1d2801305b22bba066c00b01bd02c6024802b016217145c884db09920e4c10084f116aa0334005800318860e9c57840cd87260332058c0490056115463185730bfa1a1426d80b11cc61f34626817d07b231ca024c04900560a02024c02b009211846094049805613fc264828f07e213f414a85c508c200ac5c485a30016000c024428f88c230c2145c00315dd0a062308c3284db0e2c14740af874a0e0a024cc290b222b9a021c45d188d00fe2c88af48057010c01f802b08c2012402dc46b1a25010e0218461005600fc688404380b60034230802b007e08fc00685991c5216742f1859f0c1a1154683826d0352322405a85c116ca0d3443f804280b700fc14080af08c200ac01f805b09923444015803f05160b86002823e851716445854281809200ac01f8281005600fc22a8461144a341c64482630afe344a140c46104db341c2e28bb6815f00ac1364049809200ac01f80af08c20024015803f047e3442024c05b08c200ac01f8cf309c6341c0248c8884db118467140af88c2) (q (ReplayFast.packedGroup 6 0x68622e81a083d70db40f5415588ba0552150c45d078d0a760d2829c852b0f4c241429186061202138c3791d8109b61c5837e84cb13540ab813906660d647464101890e040212cc46b167d07666f889d682bb057409041a189aa0c0c0d041bf88d633b20bdc2f10e91055625e87b881af121c06b4101889e06ec345836102ee09640aa827081ff167c239409381fe0404049414b844a06fc09e40b187ba02c208bc481017707a425d40b1887a3a4a040c14b001e07641478081017612247158117098207e41a6817902f605f40d280b1052a17fc2bd82651cc609b42e082a484db31fc2348c7c84cb15ec13285c109c21522132cc3908d230d2058c2950bfe02c4279818c816315c46464081801e052c14781d9007e02ec244857b022e0d5c0588081007e0a841324081810231e205dc14b03b202ec210834d007e09b41b383648177003c14780ba83b3003c0a58499007e131471580bb071607641368db91b661d4c32882910446222c74b8bf083b300fc1368c64817700fc05d8cbc82970a54210814b03b20df401f8e971ada0d645ec41d986fa052c2078265000a00240068421071600fc0078493095207641518359181112a612583e1096a029472241d9807e003c59881d91a85124e01f849306b2300a249c00f166607646a2440f852a3a5c01f8421197a0d645d2414b84da0df41c582951ca63a5c2d1832706620034002803f001e2c045d28c9916b6052c207448f871202da05dc03f0176334a209c4270af10ffe1ef80051d2a168c304865111a50fce2b5860e86fb00fc0078421052a0d342d2837d183e313c63a8c6506b20a8c5c984b118f50df61be8c1e87e300242cf43c588d2370a1ddc46d08d6348a1dcc4bf1c590e9e68e84691a350e6e0d68e1c873333dc2348cf4856b039415a4381800a02cc056436788d236ca1b2ccd106fa36da19dc4bd07350c3602d8ce285c3039406842a1801a00245e5429188d6350a145c3510c550a1e1c4829084df0cc4729426787ba097e2d18e670c7e234211fc46b1b8508ae2d280be83a30f7442d41cd87be352a05dc38b016f10841ee834d11a9010e0d58126807f02dc007803f05460734021830b04be02ec715857b091207e41b38117091a074205dc0bb047e11ac6958d55030616ac12583c5045508fe6a78d7707fe373a05bc2950bfe00fc2108359008602ec00780b71c5613040fc84f502fa398c08983991d2e168c0978c46816f0a542d2803f08420d641c5800f0546010c0e680b708d608fc2498c3c847f02ec0c184a902ce06b45e940b7807e10841ac829500860a1c2d1800d091d010e007803f0546073405d8043016e13cc715857b091217ec26281f70982045c332813d069a09bc0d284691802170463840b78086003c01f82a3017602dc234823f18e235ec23981d9116e2cea11fc10d0446131426e813d1dbe0ab415780c9054207ec287811d8a3a083205bc0430176003c6bb8c6d08e622dc0ec8b368087003c01f82a3039a02ec1c58421052a0d642ff83b909e6010c234833b17be3a5c62940438826314201fc043016e00fc20d8d40807f10841c58043016e073405d800f028600fc147822f047e11ac6dd811d1b7d08fe6a58d47023b0f841008820807f003c02180b7007e0a542ff85d308420e2c05d8267074e050c6a385a303420c0c08e403f808600fc05bc1cd017608fc1f882730b7a37ac12f830d05c2003458b80b716dd097e636846b1885010e12f80bb001e0a3c0218687052a09cc6d58db108d21f346d78dad0446131428e813d0a1e14440dc8283884e15f2021c00f04be073414780bb0bfe0a0c021828b1d2e2fcc5fc8bef08d20f841c5842117ee0e04117864706ca2fd2145c00f171e168c0ec828a808707341f884eb00850a0e4458361037607cc09f8ef902e9010e05d81cd0ae61a141f8804318e631b43e6846918de31c425e851d04460ec428782830279097e05d825f052a09cc6d58d6b08d2060c1dd8dae84bf02ec00785b50ba617fc1dc84ab1ade35ac6258469071610846b9826703b2097c6b88b1d027e0fcc0d044ab839a003c1f88c4d05c2076458f43b98b4a17fc1dc4143828611ac2368dbc8287050c6a24495892a11ac2368d7e892b34b42348d30886f11b42358dcc84e718cc31f8272883711ac6d5428188d635ba0e6c1cd198e12ac0e68cc7086e106a0c6c18d0502335a21bc437001e137c00784370e36073460e80bb194e154c5d1826108b2138a137cdcb0f9a373a0e6c437092a10841ac8295039a13c4235826e839b07346104495886e0a542ff80bb092a13ce0078e2b03ee07e409d8efb09e912562108359052a1254278846909e63a5c5d544f38bfe0d6405d833b898a088c09d813d027e076c0e2811501920cea278ce97174d125605d8421052a17fc0078c21182e11a40c18c251cc61c6c1178c22886f12546638437095711ac64b4437892a32ec27884371746331c05d8475194e222c111841b88d2332a1cdc51d083613a4205839a892b12546f2830f861e325224ac42109e202ec00784f3092a32fc2348cc303b21264117822315fa330409d80b3027e1062117c22f0bd51256007832f086e12ac35683a507560bb41478cdb175a140c262849489e70a542ff80bb1bca32fc2348cc304be04fc0898183194913c660e838b0b5e306a1ffc00d07fd) (ReplayFast.packedGroup 6 0x2752070c01f064e00444f189c113b202044e7846305ce03841c2859d1c161d4c1dc89ea81c3042c08281090a86268422289c7018209aa044c33513b501461f580170452097200fc01f13aa02244ed805112ee12244e5818505760b140cf848513be0acc21f857d08a212ec070831b04ba005a070c845093a212a044c9df01122684028897701c206940d681b11396271c0bb817d0a1a043434c849e831f06040b340e1811226844ed80e100a225dc00889e3089a10fc08581090b3238a408c89cf08c603044a9807500be0d342ac83b305dd046601f89da81c3150c01f89ce8113007c2b34051803e275408581070cee273c014c5771069007e185801f03820f941858451088e0d244ef802900a20c2c00f81c11396022422882c5097621140c785351095022600889e31c460142014c977003e00a2028c30b0a5e007e02883d3003e005c12d89ea80a3014400889e301c20ee404440e1802211744f1408993420c2c00889e3087e11444ef835d011211a44f34089887e111c25e845b07ce005c0b9807c80a300444f1810b020a151403589df08d2279c22e822e803f0f8c4e040118582042c08382bb0992004400f897700a2199c1064051803e25dc085810706e60f9428489ce803f007c4d08809002207f44ea8051139e0e4c20189c080a327544e0805107be2762028c9d51382132416080110576083401881fd08a2111c4ed8349066a184c1898385093618d200fc01103fa007c1c284c9088e11341d1854301c1007e00f80d5138100a64e5818513b5007e00f810b020e1b3c1c689d8803f01d44a984c9089a042c2238109003e03041d1401f80ea254c0858109018201d44a984c90582004415d820d08a614a408389cf0726007c2d1863305ae00d401b8784803f0e4c26482c100220aec10684530a52042c0848119005e0bc400f40118022273c028802912ee0cdc4ed4029805201462bf8011139e1324226844707460b6c16b81af0c6601441f2897680a315fc264844d088e00441d18089051a268408280750b4614a4028850b093d0a362bf8011099211342288447051a00c41d1858105b620241a342db820e042444d82db0f65160600889cf051a0cc42b3457f80220e4c4e7428d8022273c4bb8563138608041464577835e0f922b1c10b020e199c1b9428d8022273c146854506e50a3600884c9089a111c1d18107057604244f58563051a153c4ed456790122752070c0e11381004600889d88a87042c08480030182254a008c4c9089a111c1c6839d0ace02242a1838d0216041c03a89770cee00444e040898216041c08486fb0d9e022435d4567888e1324226839d071a26842b389c112a62024008c43f0216111c08489d507d20f7c123871300221d322b3c447099211341ce8e9c8a873a744a945098cee0702135c007001a254a0e3ce2504b6131c1358545090e0aec22382c70a12159c0e388290275071e16282b3038d09ae13582ec8a1708043f243d793f226bc24189ce84d7121c7118447057609ac22b856708c21514226843f058a0acc12d8e250a860ecc28581c707ae07ea135c44d087e09aa2a2c809087e111c12d85448aeb096c00b431987161d2202bc351063101560858105020e015437a8057106200cc3c7405780a6015c402437386e60f922b9c1c1009915c60a08df28aa70be4721436385f20d8a29dc3310a35016619a890880ab042c082853b00aa154c01c86db00b21b9a2a9c10b020a041c36180590d7d01560828107006e015401a87608a77154c01a853a8aa7042c08386ed00721b322a8c2231d9107060e084fd077f11841df4541864e15022a4c43f088e15161f480168a770414083879100a61dba0e0c10b020a0b141598837038205f453389b7019a2932297c43f0576111c159825d07da005a0e0c52f058a0acc0e0810b020a01a423589a88a5f0b1415981c1087e1144027835d0a7614bc03e453b887e111c1f445358a7a14ec00b452f88d6290452283df13e101f608581050dee01f2283c35114f9066e15d819a835f0c9c2288447059a141c43b817d035e14bc0408963144a29144ec89d7116e17f2297c08102fa042c0828107021211144b18a25136627644ff800501663a5c07286331bde220c39141af821604240d74529801600244e3451581ca035435045139372398c1c98e6f05ad076600381d88a1b0aec16281a2868b114422383448a0f0aec162819f06e70dcc0be8507010229144d980cd14bd141e0858105058a0acc41b44ff948a297c552801313b10dce166883d10120dcc75084fd85760b140cd44f787a6092400b44f59c1a37ec42344f3852e0972278c409073913ae22f848089c710941d944dd8b9a0c0225fc223096b04ec0ed813c8957079c04342a988c20aa2254c19302e90576230815c889f113c249c49307be0f846c544939b2a0f8c6c1444f997232bc1ee8cac887b10f46488c8907ba321a21ece4707c60f8468341cd839a355464b83e31a8107360e683e107ba32520e6c1cd194110b626282230a2510862108d35071a34ea210c39307163542103c3b307860baa0c8c191040e05e422a8122881f01a4216806c880310041e0841f00c50f1e198831286fb0f742974379884a0d721b7c2e505c60f042ed42fd85fa0dbc23d4367867e0b8a1b2cd63036234a2152c3e10905025605985d10129))) (q (ReplayFast.packedGroup 6 0x242cb8639074a0bb41778a0705e20d340d685a9113e00dc02f401f803e00ec16282b3101207144db846b135204f411181608077071c00d40338036007c008803b12f6014c11488690a8a0f4c1a6803312e9014e06d898700220b0415d82c505663a5c328805307a6214c4c94053802e0924106403b8036071c16285630216041c0cd804c8067120c2e082490539007e00d80110216041c00f803312f627ec02681c10a8a269403c8e48806700cc1988337151500ce00f801b0022042c08280330a8a070401480510132168c2cc863f1bda27d44fd8311069a280c01d806e80a301440cc4029820e042401487288067007c4d280330382004400485991bda00042db805514b62a2c0c281671d5e014c0cc40558382004400485a30c7e0164531831106260d341e98055002e06941248e1c80b3004400480590e7e227a01dc185116100ce008801b003e269400485a30c7e15d44a789fa8053042c084873300661ae200fc01b003e00a42cc85e100761514044833100d2019c28d81291371019e1988066811300444d880d500ef039406584f7023101a600085b700ce269c4d88deb1369019e0088105020e039406a876c80a3042c082810700a21db401986de80a3042c0828107007200dc35f403b803e00a40e081070076014454580d5066e06143c140518b4618fc082810706620f1c1ef8491030a2a7201dc1c1002200042db85a30c7e041407d81070212251452d8a630662035424b87830eda00ec394838f07220c440e7818901d2039c1af80668053007c0858107005201440e08265009a263c2cc8ded02d606942d1863f0216041c026810500d225d4037834d07a22652034c01100562662028c0290022006c08581070a8a0144333898f12ea120c1ef899080a3006c2a28029002201a4028897480d3006c2a284870052042c083804d02fa01a44d889a7136a0cbc711851280d3004400d805189060f4c2ba40298492152200fc01b0022042c083800d000a007c2a281c1009a01a4028807713062534229802880ef09242a28011000a00341608105020e0aec16282b306621a4403b8a3b12b6114c50c818714c501de1248105020e0cc43488011000a06040c2808900ee2592044c011001a292203bc453145101a60858107038201340088005001a042452d898f12c229042298a210302066404c807680a3042c083801b003e15140e0804d002200140068051130628e44ac8331011206041548a1480a3042c083801b003e15140e0804d020a01a4035834d00a20cc4197899480a30694008800502160414084809f1bbe256c18886350c520b4c178802f026a1fa404c873c8053042c08381c1009a0b0415d82c5056609944ca847512fd007e008800913620044004800d135200144a88453134e0aec1628109106a25d419881a3136a061c39980990331006e0bb801b003e00a40288265106a0a1214ac00500122542142c011021604144ce898f07c6120c4ba8445130600342d1863f0eb620ba06dc80912e900a600f80db005225ea132c10b020e15cc4c3401f84ca14bc06d81770022042c082801f088a0a144fd8a1113e20cc40068e0307ba27fa142c2650a5e05dc06d801f02160414222843f088e0fb40088109050a0b5c16d831b155e0f7c14a431b87c6380a16dc43f088e0fb40088109001a29140e688bd01421d1a16bc17701b60994297801f0216041422287c2852b399c403809d0e8d0a1619887c2803f004400f833113f626c40048514803f10fc22383ed00220b0415d82c505660a144fd8a11134a24941ee801e850b042414689b1137a0a141f18746851b00441468a8904d62aba146c01109060a941ef8a96850b00444d889b3117a0284161426b87c6120a132c80904c9014621f82bb088e0acc0284265803610fc223826b04ca27d2135c01b02ee004415d82b304d609744d68295002d09ae21f844704cb0fac114416188d226ea06dc01b02ee295c132898b02c227e40088a85087e042c082844714e20fb41f1801707ae111451e800d0b46166431f85e1062a0c4c067834d007201bc0b680da84cb006c52b89f9150a05dc21f810b020a041c223804d02c229c41f683e3002e0f5c0b6806882c308a41e9880907ad006e0b0801b0a5d01de03b86b4845f042c08285a31c3a18fc0d28315069a01ba0ccc10b020a041c3e78761006a1b6a00dc011003605dc40489af001238740d68a7c8037058400d852e81130044082810902d21ccc3e780890c1901de08381090e4a00d4399401b82ee004400d8077045e202400d8161058a0acc0e2803102c20aec162819f136a061419b883080ef002470e401b834a2024117843f056615f400d81ad035626f44d4813d044626ec2b58ea100620584085810705760b140cc89a700ee0604425401b834a058416289b70352293409c813f003609944b4401b8022002403a826b0166006a135c01100121d62117c22f005225d40b088090a5d08be008800902ee042c083820d009a05f4765420d802200242cf860d02d606b44cc41778492028a08cc00901ca385a070c9f50356281a051c017087e111c1f5409f80220414084809f01461cba044c0990b3d01f621f844707ba0f9c03e401f8012380a008c0110232273a008c0e1087e0aec22382b30022097414240118022278c23182a3003e0c9c41a89770112) (q (ReplayFast.packedGroup 6 0x30c050822316523b546d140c3811a069409c813f001e11746c88f070bee175422b8455058e04f4107858d05da0e941c08b22811b11740078165011a04ec199813f018610740b080a10269058621880251ac9028678385fd1c1a0e3420c837f0142167a09acd61004a3632061cad917d202cc20c8be2811b059400780c3011a088c04ec46917d5023622e835b06aa023401882ff05da075c09a408d88ba16442e282190172087c111816103da110407383b308e204e40db808d08ba003c11181f30432007c0bb844f01de06241008739013a1f9a0c4c4cd0756368a0bbc45708aa05da046c00f08ae115411181f304320aac00f808d02ef1574211408d889e03bc3a888a7011a246209ac35506b6171422e81ed001e115c22a82e90d1e1cec11181f305560ecc22083e90a96113c09a887d0e6a02344334135826a0eda061c45d0b22083c00782eb05de00e423783a5042e05dc061807082ef245c56c40c385321cec22e81ed001e06dc11180c302e311a46d140c38402085c007845708aa088c0f982190556081c00f841f0186152c13f844f02e222aa0b2c0090b820d340bb813b041e05920bbc45708aa0b1c17541719152132c450416788d6358a0b2c2b50b2d00e6175845505de0c9401c832082c70bbc217806c829f058c0a78bc482c70d940d481ad1a71058614d80f681b706dc09480da81e303c44fe415f88ba0cea00ec0050039042e1c6810a80c3002c03040c188ba03020a9c251032104de22e84a281db147425e845d09ce09e425140eb8a22109c287401d8166007205dc2e301d6072c28e843b017613aa035c07100d603b409b81dc81db03b476d40df9a660efc67c40ad816616cc2ea80df126602b208bc11708f5053e5f381ab17a9051615c8e56826f0ddc1714129844a087400f410f840a082400f409b8a6e026a03bc0e3049601da085c10f1cc5004617c801080db01ac14f806c8213042462e838b18dd04261c6839318ad041e28e8455039612040f4815e820b0d4c4fe40fb85ea00c2076c36d06f601aa075c2e503960dd4028401188be0bb400882ea81cf0bb427182ea803b1d6400e40e18b460a1a06dc14b096a007a02cc2ef13fa0162065c3cf0a45031622f805f85b23a742e584d507821024212805f0061030628e84bd0946102c27440178612005c74e40a3855a0ae40e2407b86a201ea04fc45f1c122134122897d1345026622f82de8123072413d804680b3384c02c885481130dc4255407d83023b1a03cc87919f60e4c68a40778c1a1794067406f88d62dda034c4870af9019e125860e80c7053c0a9801e80bf0dac18282e280231094171836b002101762428260802300441b7405980221002024c01100910156008826280a7004407640518022218a020c01102c900ee00881b4807300440b84037802218f201ac011046500ce008823a80630044031401f8022010200dc3dd01d5005e1998e3504720f32008c43f089a00441d9801a802b13144b34011803e131400a80350062007c21f844707d2005c12d89f50492004400a810b021203044ab80051c3a069407081628063004400f8015087e042c2238109006200dc1f480170492096c52f84ff0446030409e803312c500de00f8015098a00d2018c015098a007c0188035890a259a018c01f087e111c1f4801704b6092400a8011021604240188a5b151e004c5208223018204f44b08033834a1552018c01704b6092400a8011087e042c228810907be00c41a6835d018200cc6f4822f034a0034002814512b100ce008895b000a387a018c5470029007e2628015087e042c15d84510566042401880a3049209742d08e2b02e610d41ae8033051a26cc4d880c1003e0ef2019ca1113fe27ec03e89a48063117c00a401b9346005600d8015035e114422383e5069500a60598e4b0b9e024200fc011021604140068005003e11144ac401f852a004200ac01500360044085810508a2111c0068005001228f44ae89af08a6202422284fd07ca0d1a00ac015069a007c538880b0a0e26ba00fc015069a007c1e9801705760acc713825d090a0c9200ac44708a2006c00a8347101226bc00a8029131500560188a71101227e42cb85d50b3237b471480010bea007c1e98017049200440858107021226bc2e080e5034a01741f2817d02d2295c3338a1d022604fc00a802712b9005609f801113ae005451e8137015100c600d83271211007e53a801b068a202400f801704920f5a00fc01b062e007c40589ae803f006c18b80110012399c1d282ee8037007c00d88351315006e00f801b135e00a601889f88037202400f801b0022042c0838109007626bc2a281c1009a00cc4c58051013200a401b803500721ad2028c05107a6007c0858107003600ec4d78545038201344c58a710b4618fc189833514f1014600f810b020e006c01d89af0a8a0704026898b006629c452b89f90022005c1248051018a00dc04c859f0c1a05a40c28a78806f042c083810900521c9401b86b280a3005c12480110216041c084822f013200a439580350d7900c606a80308077004400f89f901ca00cc01d81c08067007c0858107009a01444c54031802200242ce85e300ed007e01d801f058a0aec01980310022014c072819f00a1014e01d89f50022007c004803305820aec16282b3124a168c328826d0022) (ReplayFast.packedGroup 6 0x10a056c005015903f607e85c684c711841da40bb88ba02ea04ec09d17cd097662d846918bd037e06f8d6284b711a469c424f9d1e2c9a121c00906d108fe2348c38847338cc5764233849609aa116c35513f9010e007828f002208e411f800d045a168c2cc8ded0466363c6b080431b1908fe11e801118ad08f601f8c6a847308e411681e900f608ee00683bc847300440408188845b00440f48239045a360a11cc1e9010208920c5c79d04e2062a11bc00d15e501f62cf85fd00f908ce139823e825731643418c5e80fb01f4095886c80e70cb40394127824e060c42f422f807e2fea116c081045700fc6d4422982823c1a112c46b1b0d08766cb80c51679085e123838505ce0c9c161420d85f2232a0a2c1e3028a02120fcc46b08da367a0f4c00f054507760628d8e83b32ff40668dc283af0bac073842508920d720e0c3dd0a4d0546100832280f700440a8801703ae07040ec81dd089e30641fd8cb300f62e7a0eec1d903ae121c261800f08b507660e08ca303ae054411181c1190a009465841d7838206ca0e7c00304bd06ce0d98cb68397055c2c685910606135422e8e9a8393001412f41c78756001473341c1810232bc01f8cc4836b055c14841b388d232ca0b6c533062905460a8816d0022324a0b6c08102a2325a0b5c0070ae10546235815102d6063400b81b3191a3364062809b07ba2c0c66a814102d906ce235845f093232346548ccd018a060c0ec8b028137031417c809a82f31934730416b82f202040a8c46b198d0446007828e81d707f4088401782d6005c2a8830e802f321c075815119820c3c00b8afd1976268c1d28c1b040238bc1c684dd0c8d0546075830f02d603b628e84bd08be268c0d982fd03ea0ec40a8810700a203b20d9c54702723a6442640eb81d632b2094c00f0b41041e094801f074204f2075c0811975026e25e851d0bd6041c27582af046e08f4075850f02aa026c2be40cd83060332034c0eb00d105ce1d7815e80d3143c14b853d00d213ca0b5ccc308d232fa0a6c42b0af102be42b859c8123088c262813d0276003c0d2813f164602440fd81fd09322c9458d8111029a2c1a048c08115f62bb40f981f90492003c0488b2d027a116c0b98b1b015e2c9a048c08115da07cc0f781f91c82094c040800f027612d422d813f0122007c29c8b07048a02842748b28815f0f844168b2b027a06940b5860f0c1a15a470680af085906c62a98327070a0c4c7188e60835f09f40cf84050451068e06a8076831f07843314177888611241ce82f505be0dac4fe408785f2117c08b406d80da021c0ee82b11309052612588330c160b820a3c24b07c2204a089c00300f904460c1896d022102460a38149003d00f603f80908033183430385bb0c6217d401e82d30032044a0b0c2e509e20b8a088c183022102360d98251003d01ce03983290eae188c33086a3011a1464153822d0aae134a046c4d1099e09a42ab40738b0a161c267404d800a0c9c6f78323005205f416780d3003a01cc02640598662016473d813f0c1a04e40d2818e80b30cc473f886c808f0ac40464045808a011c0be854080830d440d68de88063003c19f8e1306ce010418f85cb07920bd41ac8357081a00c2020c00f00820c7402c400f88be003a085c053017102360f3840e80a7090c379403385d61094078835c801f00cc0078d8f02160584046800900a63a5c2ce86510b9e1174019800f1b3a0e341008e2f06020e9416c8b2680a71184029408d8066023209ac3a51c5d014e019800f19fd00e61158832806700e40858161001e014c0198caf1a6a06c409a4053801e00cc2358c3e807300cc007817708d60e340858161001e30fc649800900722dac25081a28073003c0d1800f187e0e342348d3d0216058464980090b3e167412383af0bfa173c699803900a6093a0bbc46b08ba34ea085c03302ee003c08581a388c2337a085c10b02ee003c0198c93187e34d422e8d3b0842080419188cb06062c4a0cdcda108d2369a0cccd9708d2366a0bbc177001e06462358d8e831311ac62d4177801e05dc0bcc46b196505de085800f08d6232c05f830302e3274c593416d882e149a085c00f0b8a361c019810a82cb00945ea4161801e2f8c5cf8b8d006611745e28be9001a05841c6824717c10586019800f0b8a2f9c2358bc4826b17041a683510073003c01c810b88d634ca063c9c50a4d01e66c984691b1d00ce0078461006633fc01980790119030e1ef8526811b003c62d40798066003c6c7803308ba003c03c82011b3901e6019845d001e367422e82ab0066003c050838d027e04ec0f682190b2202e439b80b3164d00ce0078033183200cc03c845d001e32bc65a859115f611a40598cb709b2106203cc461001e3212019c461001e01e4616808d00f2117400780c3044605c422e82ab03da003c62c80971892115401980c702fa07cc0bc40c7871a0804731810b107617f40b685d10866225a04bc38d0402060c731810b0bfa17e42e88ded012e031c0b440df88d2359a061c00f18ad023603c800f18ae01e422b845502760b1c046813f08ba003c62e8f07071a17f47068ea506fd0236230800f185901e622e8461024a003c0468591160e33ec03c800508d2091c68180df044600e42e2813d069a3a445d9408d88ba003c04681a5027a04e42c6820f027e)))) (q (q (ReplayFast.packedGroup 6 0x14a017cdab1b1e077c6e14023804600440178d61009b00fc6ba402f8022008c033807100f6018c026804f00ca140c0a58223098a15f409e813b0a1e0694134883308f20014306802f05d637ec0d78b2e80cb03bc0a680bd07c6016403680650216022408b8dcc811311a45538aa3003a2cda027c0230022019c038807b047a018a026c0230022019c038807b00c6008601f8dc8803b013c00280b31c96007401085971cea175c055820f0422084c056832d0652013407488b305e607fc0bf862480c703bc6ca8d8318ae113c12580cb16ea0194085806316460694059813d03e61d0a038c01100460d6426d82eb02c607ac06c82070872107c214831f00e20d2c0d2807f00c600fc6e48c6b198a03dc59a40639b2a315c59180f7195d008e040801100c615ec1fd807b0046098a031c14900c6122c09440638102004406f80810022052403d844f033605a404480a5017e01942d28062814b02046c38d8901fa3152044c24b010205a4007816d119602fc27a825f0bce169434e80d100c620cc0448531034a0c9c2a68139027a22f4144847903ee07b405284e9021105b60408b211b12071c62a4169806633fa0a4c01101020d6426d82eb074a0f0c17881eb02c603641d98439083e10a418f80710696069403f819b03660e0c32486510b4a20cc62480ad163502c628083128113092c071824d019d01b65c0806d1705014e0dd840f011212ac02985a680c7092c058827902d22dda013c063004d045e59d8005016609a470f84ad0ea901b61f1824b0ad605b41f9834d094a0694175806d127102f605e8daa819706040d140b196f2369c0c080e2812303541f0807680db11dc09c406b819611fa02ac463072a0b7a01cc4490a3e0c1c08b403380660b2c01c8111006600e402a8bb71a3201ac6838351191220bc31f8e97186101ae0198039091204a416a405587f60b52019c033022200e2019c46b01620154019806b01020c2c03d8bb306a2230c1d282ef10c20d742158c2d085a0eac681403380aa0c2c058803300aa0c2c03d80b1001e085c1218ae700062e2201cc03900cd008648b801d800a00042d88e950c1202cc1d283ad07520bbc176834d05e20c4400e8021065a0cc419481d2807311ac0088039039601b201cc46b037e00440d580390292024466f8297160a0a447618ce48123020403d809107fe30b20dfc1bf096d0856015807a837f06ac008814900220204681867119f900ce17d80331d0d06ae0f4803880ab02c401c801100aa05260408cf880ab05240d58055175e30a414b83d880ab122401a8055034a0d34094823f0b8213820d5c081190905266488bc119da099461d40b188d600e42bd807b002205240d580b1004706ec0db83611116232c71f821f003e103c128837b00460afc25541ab9a0a0e2c1688d1e829333841fd8406828f085476a40398072019e008806719f503de002826880cf00fc688403980720a3401c8067037e11ac6408baf04960a94614406b99da0a5c1458bae80cf00e4033828d061601ec03581bf017e169419c806d8102337a035c30b00f606fc46580bf05f6169419c8b050522168a033c039051a019c03581bf08d60a5c66f8c810ea60f84125844b19ca20e4325406b80d603dc281822d00da0fd207bc0f7035611b4006827c81ef33ac64083e101f9019e07b8067185d03de14c8503045a30bc036c359018a00c4036406b9a1e33b4062803103562c445b48d1f000e02d2033c35909b60bac1d282f1052900e603380f7061610f403d806b0102051c0a480110446341409e81a50071052604080111a05051e04083ab01fa232c30d8d0505e2192406280ad162103f6125882c80d702040088c2c80cf019c03580f780220a12035c081002230b45d98d05190a06b41f0814880cf0204033801119f1019e26d835901b2081c035842900ce0a1206cc35905d6098422c84db0446052c09d8283096501ae26d83a506b20204103842900ce051c682406786b20314018806a80830f740d5824b0672019c27c80410c1a15bc2b6834f0bca383406780d10ea603641c3801301f9014e21d80f6804f009c029801e8163337c14b80b119c907261ee81c8853311a41dd8cea81f7003c17282f70686140c07d42978716337a14acc2d063230c2148c007000a30a2146c46b19b9074e0e98610850b33bc0408cf2828f340c0a38c8482db15ac1f1824b02d909fe193803c84fb09a4647427b8b3e061430680e2828f15ac0a340b58b3e183405a4239801208e204cc5a30ca218fc17c89a30a8e0e941a6837f06220e141938098822706b4089427987ba15ac79188cd02d909b62358dca805b00b45ba4169830205a200dc3dd066209b4753801a836b0b641998505036900be16c830309aa00bc19942738b062dfa138c007168100a606a8028836f06dc0238138805f055c2c6868f005d0536209814d05dd077e19781a6836b077c0da415187260542032c07f02c61c7c1a68411034a13e2017c065005d09b61e383311bed09ae2348d8684cb099401b40138496004a065c0cb08f909a61258e1c84cb123401a42639b0e11a46c4406181ca0f8c03041db88d62bca0eac46b1a4906e62348da0835f0d34417406988b201a2086c4bd04c503b60ea81ae808f076c023406b801e01aa04dc0ed013502360dc808c8093003c0244043821a) (q (ReplayFast.packedGroup 6 0x20476e846b1b4236746598d970b46092c1f0869f07a90156038809b00e601541058465024602040be808c80ab01cc038809b04161194091808100de05f402a800d01223062038c09b0416010409289050dfa07840cf80ed00e20ab415b82dd02aa089a04dcec5013500d60038034813701cc02080110136001c00681da813711ac04d8d9d170a0e2c24b8dd2813711ac2d18651024a38bc1d284db01c22ddc6cb814f0169024e086847901cd021e22083cb0aca08c2039c0730416004403ac46d08d605cc6e6407380e611ac01f8dc280e701040c8810506c63a0c043867909e1002e00582bc808301041408073010201cc0208d7d1aea329c626832f04ea069a039c0410022357c6b08c490476328a020c01100820894040841a80830104040804100e6082c232812302fa00fc6358cc500ea3722020c07304160044041844f008211b40868da68083097c0068c1913a2010462d408d98c20fe46d04073811a020404d808d013a0e2c039846b016e3762039c38b08da11ac2478ec51682001c4e98eb70a36167432886330d0e173c71784b901260bcc0398415005502760468011013a36941ee825f001a317204ec09d1d8a2cb4227802a813b0e340e081790c9600340988ded1066306204dc011044902661c5846b091e09bc5c3409588d63672046c01108360644155826d00f23b141c980ef08d600fc59b8cc51b920f8c05c8c6b01661d32044cb37000e14ec5c040838022064203cc4610406056c0904075801a0ff2038c905031e1bf2036c0950d0900ce0198c4880d30be405d40659b42099c6c34063915a062a02cc3dd1bb1006e00d83dd04be123c0038ad280af0494086849480ab11ac029c3fd196501364e98286807b1214739403588da0962019c081189900b6005800715c500960d284a88047338c00ec01d00450056016801500460c3200ac023002a00cc6734015802a009404d83ba802b00540f481f1006a002c0198169006f3adc68d4035806a00540f481f0806b002c04c402b93a600f200ac01508d600ac0ea8cff091e3482015c0150016099c2d189a31a4e194409a402787ba06c47414015802a11ac0408cfe802b00542358d0908d6008c0828cf50386346c0d482f9018a117c586836716ce0674041818500ea1b9a00ac01508d6002c6928d2119fe0e2415e8c8c802b11ac6848489002a0eea011c011004e008c03340278046009604081688047015401a8023047a013402c8035006e008c00480270056131411184bf027a04ec0e2813f01920092015c22b1af600ac03d4027804600dc01a8059001208ac02984c5044604f409d81f5027e009a029cdcd06a2371c1978a2b05e2075c176404d806a00dc0118057004600d4026803700a601ea026c111009901660118035007e0f12015c2330056373a02bcc630222313423a8c6a806f00dc02ac035045e008a01bc037006a08f40114037806a008c0f4803700aa002401f8dc30b3e18341cd824900ae1314111813b03f604fc27640579ba212c46654055801e00fc6e384c51c5635d201bc03708d235dc1328cc6806f11a400480ff1b8500d60408023804600d40088bed17c6027401b81b5171a2f840e48ad8806b004404e81290446121c0b28be48047072c01184c5044607d425f8011027a04ec09f8239006a009e046802589da07ea011c025004601e401380250396008c02a826b03720f7423481cf164d01566cf8d891b4e074459540238a8e0be44d18023084a3a7c02a83b2804b004401b802500f100de2628129044607d425f8489027a00d676f80a30192041c08e81fa804b00440e5803501be097401280631b3d00961d5846903320094107824e806b00d401b81a5069a06cc2e0825c804f07a400881cb00ae009c62a8c5907b604aa013c02707e211cc10a8d9680af04446b08c49001201642d1863f00ca04a4243807b00ae358a032c11101bd018e2d58d9a80b304446af40538012167c02984731b85014e2d5802b1b51006619b8018809f051414981e2808f003c715403d8ca2149a016c0331775009e5908d871b0a24540d681831251008e22f89a30a8e05dc1bc401d8046040402e8011003a130c0a5802700ce04a425f8223009e04f409d81fb034a04fc0fe823507de045400f85fd04ee00b46d48d8d04e6248473d402d807e049c6b04027803a052c01184c30022009c016800f010238f462c84bf0446013c09d81fb027e043c0508d98805b009c00e814b0046130c0088101001e020471e802d189212fc111804f027607ec09f810f01423592016c023003a009c0078e3d0986088c027813d027607ec0d2813f01d5009e01380331a35009e0138de5002205a2013c02300ba014a00ec01100460174080804700c601946ba8a9f1536371c6d48d8d00b200b4635807b036e007459a807f0a5a1c7c0138163020600f41a682f11dfd0196023801100460174080803f1ac2364c3418d82808f004402380810331011e00880230202020406f808100c60044032802300ba19c40c18c5f00f606dc23988b3008e0f7c6fd88b7043e08645bc8313165609fc00f406580460174008808104c5018e1d3802302020e64011805d1c6e19c40198d2280a700cc684404f844604f409d825300d2091406d4047866a11cc6fd80f48047008c0dd888b06c238fc0f9821f008e05d400f819502ae) (ReplayFast.packedGroup 6 0xe40e6807b041a007c001800b010200ac2348d3d04be00140d08b12804f000c2608007001e054c10584ef0246009c07980870125009e0888006803f004400f4023800613040238006803f02040fc80030a3a005c00f8007091201ec04081690086124c00684c10a7e046a00fc5eb000700440408003012a02040088003002e0034003800f071a07e426f816900f60a3c1008493048e16546c2854f1b15000e00880810016001c01384211926007c69e8ecf1c16000c01c88711c962c4a00fc0810016324c003800f09be00ac01c828f07be031c0618d3f1a6e192c2a784a70d360df2003c00b000d00760088c3e800f007404080070022007c649401b801e0b9c07883970036013a00ec0070027002c0088d4d007e34d2005c3bf0039001e0088007002e0a140218007006600340118d691946358400983e117aa039408c859f0016165c045808f0bfa1754054812d0229008e003808109c9007e00f8b13000621c401c401f9926000c01c8c3f07fe34d2001c0031626008c0f48d3e8007096c69e8d37003e337c69a800f0342137c0018c93012e34a2011c01f04b634f461f8d3719be0014011845d09be34a40c183fd1925008e00184210a9e080403684d2803f096c69e84611d8a1c6c5898d3f1a6e30fc059802316d601e400f80b900061084155854f0e9e15840b7855f032e0d0402540239d8a2c4c12d8d3d08c230fc00284df1a5234dc38d8d3f04f6324a00ccc4300622c5c00280290b7207f40be801900461184091403181aa3b1401180c509aa34d41a6803100120d6401c83110c6a16dc2578d4c806316e400cc1871a99004e00981668007356401b8ce9007a2c640138d2f003200d400185930306355a00ccd51008200e400c8b71006234ec1ac84db05d60e94210817a8033010401c803d163232740138d2f006e33a40c08113006a0d6402e85471aba355c69d801901c5010664e8d51002234ec21082d11aad00f601e80c51a7500de020846708d200dc6ad4027993a009c020cd3b007b02046a84027804e00e41068d50804f35640138489025100e66a08081002234ca01bc06900710026004800d006b00dc01a8bc4806f117c01b83f700722f4201bc3f700d22f4200fc01f0416043201ac081179100ae6a780811a71009e2348d5a802b2dd46f58d8c800f004c00a8027005609040d4846d08d6010c6ed80071c3a092c66b402b898a0504003803503522454015816a806b11ac0038043181e300c0c183fd174d009e01b8081002a004c01b846b008600d401e8027019a0872013c02715c203e45f34037802611ac0ec8014805738740fe860104923aec0994027804e03141818be111962e7a013cad915ca009c56d4013802a00ac003803706b2136c17583a505e201040228319002a00ac003803706b2136c1d28041008a010c0094045806211ac0218da11b2e060c029404185d60bc4020846b006a0c645c0404188d600d42a38b76806f00ac00a80370082001c235846d008601146de82671bb501161d782cd000e010c0b585a303fa0a1c0af80af00b236ea020c2cd08d631b40b5815103fa01d46e54037802a00ac003846b00ae004401b402b88d600ac1ac84db05d60e94178804106320d6426a8547164d010623584d5166d00ae015808108d601040628d8710e232ca020c46b00222c9a01ec01116ed00ae2358015007a01040158b368083077459b403d88d600d45c04013807e31ac6e18cc500263722016cdcb04522cda015c043002e01ec01f802d1b9201fc1f1824b005500de021846b00c9005600b801508d600dc1ac803d05d6135417c82f1161a011467f403788d6005c0208d131a1230d40068036808b0e2c4e982c88083005c235801119fd00f600b805a806b01f409781310302166a016c0431b56318c0098db08057011406980cf00ee178c0be863b0161006e281805101f5005e00d8017098e00f200dc017003600ac105801f02ba004401a81250b321824236846b028606340fc852b1ba900ae762802b024a050c015801b005a00d42ce8e0b08d6010419581f8805b00ac03c8e83013e00b471d404198422c0c0a38cd6805700ac00d804108d62ccc6dd804d1b0d010623080388057006c235802b08c2010401cc03905f20582020c0810b3a382c2358cb301863672015c007046d006e00b801b086e007e1058155026e0304015855b09ae14e4150821b067a007c0ac86fc805b11840ac811f03ca01aa00dcec50836006c2358dc31b96274c3198eb300ad006e0088af11646003400d402b898e095c11081fa80372ce459a8525165d005e00b820b08ca1304277812301e614840494017802e3b14020846109be11ac23681250af600b40c68dd71bb637341c682bc802f3b140208055005611ac037801b002e36cc6df8dbb16fa0cdc1f0867a8037010402a846b00e202fc2d1801b04e101c6235809919a901be6d580891b9500ae041846b005601bc0088d8680df11ac0088171017d00ae008802a80af00446c7402b889e2bec0158cb480ab003c0a98193073e177c78980a703ce007c12a84a9037a037404284431cb1010602080550416015a02ac04100aa01cc23580811ac501560208467024a12541b18e83007213c2020c04100de1304232820b00aa048c07984ef00e61194040810d08f20d9c0fc406f808201cc02a80311d8a))) (q (ReplayFast.packedGroup 3 0x353c0038d4d0072007c00780350012039400a8b6f01ae0e7c0e681ef004a13ea00ac01700270cd400c40018002003600180128003000c21b800300ce006c021800d003e008c2d180010c7e16dc0088027060613542d6834d002a20bc0104027800600342cf85fd004e11ac0164027800e002c0b98205041207bc01d806302e9008e0018da9007e00446c1401b88d6003c001801f004600342cc86090b3e17f40218dab1b9e370c017831b07c6145c02f83271702006c0164023808611b46e88dcd1b5e0184600401f8006002c64b801700f6000c00384890016325c002c00f0b4210da001c0070222007c00580270046) (q (ReplayFast.packedGroup 1 0x31b2001c0010016310c040801c8003003400380010912000c0024001803e000c00580070002005c01c8d4d001201240098b6e8013002c0018001002e) (ReplayFast.packedGroup 0 0x50102000c000801103110016001800108d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23568 : (runProg 6 (evenMask 217) (s23568,get4 s23568 0) p23568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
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
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h50 h51 h57 h67 h73 h74 h89 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s23568 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z5267,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u10 Z1327 10),(R (R Z6324 u77 77) u105 105),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2375 112),(R Z7156 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3505⟩,⟨⟨Z391,Z5578,Z391,Z391⟩,⟨(R u32 Z1573 32),Z6560,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7398 u77 77),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3842⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5811,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u99 Z1853 99),(R (R Z6788 u77 77) u118 118),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z3031,Z7528,Z3031,Z3031⟩,Z4852⟩,⟨⟨Z1101,Z6048,Z1101,Z1101⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7018 u105 105) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3264,(R Z7684 u119 119),Z3264,Z3264⟩,Z5083⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5307,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u89 Z1399 89),Z6370,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2429 112),(R (R (R Z7303 u75 75) u77 77) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3616⟩,⟨⟨Z521,Z5633,Z521,Z521⟩,⟨(R u96 Z1607 96),(R (R Z6636 u105 105) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2795,(R Z7422 u77 77),Z2795,Z2795⟩,Z3874⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5847,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6840,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 Z3092 116),(R Z7561 u119 119),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4903⟩,⟨⟨(R Z1146 u118 118),(R Z6106 u75 75),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z7074 u77 77),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3326,(R Z7765 u119 119),Z3326,Z3326⟩,Z5139⟩⟩,⟨⟨⟨Z289,Z5459,Z289,Z289⟩,⟨(R u96 Z1452 96),Z6418,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2477 112),(R Z7324 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3672⟩,⟨⟨(R Z617 u74 74),Z5706,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1653 96),(R Z6696 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7465 u77 77),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z4753⟩,⟨⟨Z992,Z5871,Z992,Z992⟩,⟨Z1959,(R Z6880 u119 119),Z1959,Z1959⟩,⟨Z3152,(R Z7605 u105 105),Z3152,Z3152⟩,Z5004⟩,⟨⟨(R Z1196 u119 119),(R (R Z6234 u75 75) u77 77),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u112 Z2269 112),Z7094,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3385,Z7815,Z3385,Z3385⟩,Z5185⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5503,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1521 32),(R Z6468 u105 105),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7361 u75 75),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3762⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5749,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6744 u119 119),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2989,Z7493,Z2989,Z2989⟩,Z4779⟩,⟨⟨Z1042,Z5998,Z1042,Z1042⟩,⟨(R u48 Z2044 48),Z6946,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3206 u118 118),(R Z7645 u105 105),(R Z3206 u118 118),(R Z3206 u118 118)⟩,Z5058⟩,⟨⟨(R u96 Z1238 96),(R (R Z6280 u75 75) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2314,Z7129,Z2314,Z2314⟩,Z3445,Z5234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5282,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u89 Z1340 89),(R (R Z6336 u77 77) u119 119),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2385 112),(R Z7166 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3521⟩,⟨⟨(R u10 Z471 10),Z5582,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1578 32),(R Z6602 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2726 113),(R (R Z7404 u77 77) u105 105),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3854⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5815,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1860 116),Z6798,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3041,(R Z7542 u119 119),Z3041,Z3041⟩,Z4868⟩,⟨⟨Z1115,Z6056,Z1115,Z1115⟩,⟨Z2144,(R Z7054 u75 75),Z2144,Z2144⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7746,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5100⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5362,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),(R Z6382 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2434 112),(R Z7307 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3632⟩,⟨⟨(R Z533 u9 9),Z5644,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1633 32),(R (R Z6640 u105 105) u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u51 Z2805 51),(R (R Z7430 u77 77) u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3879⟩,⟨⟨Z942,Z5852,Z942,Z942⟩,⟨Z1925,Z6845,Z1925,Z1925⟩,⟨Z3109,Z7568,Z3109,Z3109⟩,Z4912⟩,⟨⟨Z1160,Z6118,Z1160,Z1160⟩,⟨Z2199,(R Z7079 u77 77),Z2199,Z2199⟩,⟨Z3333,(R (R Z7798 u105 105) u118 118),Z3333,Z3333⟩,Z5144⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5479,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1466,(R Z6430 u118 118),Z1466,Z1466⟩,⟨(R u112 Z2481 112),(R Z7333 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3699⟩,⟨⟨Z634,Z5723,Z634,Z634⟩,⟨(R u96 Z1657 96),Z6708,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2946,(R (R Z7471 u77 77) u105 105),Z2946,Z2946⟩,Z4757⟩,⟨⟨Z1017,Z5950,Z1017,Z1017⟩,⟨(R Z1974 u118 118),Z6889,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3156,Z7610,Z3156,Z3156⟩,Z5026⟩,⟨⟨(R Z1200 u119 119),(R Z6244 u75 75),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u112 Z2279 112),(R Z7100 u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3397,(R (R Z7826 u105 105) u118 118),Z3397,Z3397⟩,Z5197⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5534,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),(R Z6480 u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7374 u75 75),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3813⟩,⟨⟨Z737,Z5792,Z737,Z737⟩,⟨(R u99 Z1796 99),(R Z6766 u75 75),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2994,Z7498,Z2994,Z2994⟩,Z4802⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6014 u119 119),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2050 48),Z6958,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3211,Z7651,Z3211,Z3211⟩,Z5062⟩,⟨⟨(R u96 Z1245 96),(R Z6288 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2343 u77 77) u105 105),Z7134,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3451,Z5249⟩⟩⟩,⟨⟨⟨⟨Z146,Z5290,Z146,Z146⟩,⟨Z1370,(R Z6346 u77 77),Z1370,Z1370⟩,⟨(R u112 Z2389 112),Z7170,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3528⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5586,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1599 96),(R Z6616 u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2750,(R Z7410 u77 77),Z2750,Z2750⟩,Z3862⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5832,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6805,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z3049 u115 115),(R (R Z7547 u105 105) u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4878⟩,⟨⟨Z1126,(R Z6074 u105 105),Z1126,Z1126⟩,⟨(R u10 Z2154 10),(R (R Z7061 u75 75) u105 105),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7751 u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5107⟩⟩,⟨⟨⟨Z247,Z5422,Z247,Z247⟩,⟨(R u32 Z1431 32),Z6392,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2461 48),(R (R Z7313 u75 75) u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3639⟩,⟨⟨Z565,Z5661,Z565,Z565⟩,⟨(R u96 Z1645 96),(R Z6652 u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2840,(R (R Z7448 u77 77) u118 118),Z2840,Z2840⟩,Z3886⟩,⟨⟨(R u51 Z955 51),Z5858,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1931,(R Z6858 u118 118),Z1931,Z1931⟩,⟨(R (R Z3130 u53 53) u57 57),Z7576,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4932⟩,⟨⟨Z1167,Z6138,Z1167,Z1167⟩,⟨(R u99 Z2232 99),Z7083,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3351,(R Z7802 u105 105),Z3351,Z3351⟩,Z5152⟩⟩,⟨⟨⟨Z305,Z5487,Z305,Z305⟩,⟨(R u89 Z1497 89),Z6440,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2485 112),(R (R Z7339 u75 75) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3706⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5738,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6724 u105 105),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7481 u77 77) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4762⟩,⟨⟨(R u116 Z1022 116),Z5958,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1993,(R Z6897 u119 119),Z1993,Z1993⟩,⟨Z3175,(R Z7615 u105 105),Z3175,Z3175⟩,Z5042⟩,⟨⟨(R u32 Z1216 32),(R Z6255 u75 75),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2287 112),Z7105,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3418,(R Z7832 u105 105),Z3418,Z3418⟩,Z5217⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5557,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1547 96),Z6538,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u116 Z2670 116),(R (R Z7381 u75 75) u105 105),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3823⟩,⟨⟨Z748,Z5800,Z748,Z748⟩,⟨Z1818,(R (R Z6772 u75 75) u105 105),Z1818,Z1818⟩,⟨Z2999,Z7504,Z2999,Z2999⟩,Z4811⟩,⟨⟨Z1077,Z6026,Z1077,Z1077⟩,⟨(R u112 Z2065 112),Z6968,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3228,Z7664,Z3228,Z3228⟩,Z5066⟩,⟨⟨(R u89 (R u73 Z1290 73) 89),(R Z6298 u77 77),(R u89 (R u73 Z1290 73) 89),(R u89 (R u73 Z1290 73) 89)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7147 u118 118),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3465,Z5259⟩⟩⟩,⟨⟨⟨⟨Z160,Z5303,Z160,Z160⟩,⟨(R u89 Z1388 89),Z6354,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2405 48),(R (R Z7297 u75 75) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3596⟩,⟨⟨Z517,Z5603,Z517,Z517⟩,⟨(R u96 Z1603 96),Z6628,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7418 u77 77) u118 118),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3868⟩,⟨⟨Z920,Z5838,Z920,Z920⟩,⟨Z1900,Z6815,Z1900,Z1900⟩,⟨(R Z3077 u52 52),(R Z7551 u105 105),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4897⟩,⟨⟨Z1142,(R Z6086 u119 119),Z1142,Z1142⟩,⟨(R Z2183 u105 105),(R Z7066 u75 75),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3321,(R Z7760 u118 118),Z3321,Z3321⟩,Z5127⟩⟩,⟨⟨⟨Z267,Z5430,Z267,Z267⟩,⟨(R u96 Z1445 96),Z6402,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2472 112),(R Z7318 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3665⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5700,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1649 96),(R Z6686 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2866 u52 52),(R Z7452 u77 77),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4742⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5865,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1946,(R Z6866 u105 105),Z1946,Z1946⟩,⟨Z3140,(R Z7593 u119 119),Z3140,Z3140⟩,Z4986⟩,⟨⟨Z1185,Z6158,Z1185,Z1185⟩,⟨(R u48 Z2254 48),(R Z7090 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,(R Z7811 u118 118),Z3375,Z3375⟩,Z5164⟩⟩,⟨⟨⟨Z320,Z5493,Z320,Z320⟩,⟨Z1507,Z6456,Z1507,Z1507⟩,⟨(R u113 Z2515 113),(R (R Z7357 u75 75) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨(R u10 Z678 10),Z5744,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1749,Z6738,Z1749,Z1749⟩,⟨Z2983,(R (R Z7485 u77 77) u119 119),Z2983,Z2983⟩,Z4767⟩,⟨⟨(R u116 Z1028 116),Z5978,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u99 Z2016 99),(R (R Z6939 u77 77) u105 105),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z3184,(R Z7627 u119 119),Z3184,Z3184⟩,Z5053⟩,⟨⟨(R u96 Z1229 96),(R (R Z6266 u75 75) u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2308,(R Z7113 u118 118),Z2308,Z2308⟩,⟨Z3433,(R Z7850 u119 119),Z3433,Z3433⟩,Z5227⟩⟩,⟨⟨⟨Z377,Z5564,Z377,Z377⟩,⟨(R u96 Z1558 96),(R Z6550 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u116 Z2674 116),(R (R Z7390 u75 75) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3829⟩,⟨⟨(R Z774 u77 77),Z5805,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z6781 u77 77),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u51 Z3016 51),Z7523,(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4827⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6040 u75 75),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u112 Z2073 112),Z6999,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3258 u119 119),(R Z7670 u105 105),(R Z3258 u119 119),(R Z3258 u119 119)⟩,Z5070⟩,⟨⟨(R u89 (R u73 Z1299 73) 89),(R Z6310 u77 77),(R u89 (R u73 Z1299 73) 89),(R u89 (R u73 Z1299 73) 89)⟩,⟨(R u48 Z2352 48),Z7151,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3491,Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z5272,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u89 Z1335 89),(R (R Z6330 u77 77) u118 118),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2376 112),(R (R Z7163 u118 118) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3510⟩,⟨⟨Z401,Z5579,Z401,Z401⟩,⟨(R u32 Z1574 32),Z6564,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7399 u77 77),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3847⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5812,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 (R u99 Z1854 99) 116),(R (R Z6789 u77 77) u119 119),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z3032,Z7529,Z3032,Z3032⟩,Z4854⟩,⟨⟨Z1102,Z6050,Z1102,Z1102⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7020 u105 105),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7741 u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5093⟩⟩,⟨⟨⟨Z186,Z5308,Z186,Z186⟩,⟨(R u89 Z1401 89),Z6372,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2430 112),(R (R Z7304 u75 75) u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3618⟩,⟨⟨Z529,Z5634,Z529,Z529⟩,⟨(R u32 Z1628 32),(R (R Z6637 u105 105) u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2796,(R Z7424 u77 77),Z2796,Z2796⟩,Z3875⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5848,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6841 u105 105),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z3101,(R Z7562 u119 119),Z3101,Z3101⟩,Z4904⟩,⟨⟨(R Z1147 u118 118),(R Z6108 u75 75),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2188 u74 74),(R (R Z7075 u77 77) u105 105),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3327,Z7766,Z3327,Z3327⟩,Z5141⟩⟩,⟨⟨⟨Z293,Z5476,Z293,Z293⟩,⟨(R u96 Z1456 96),Z6420,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2478 112),(R (R Z7325 u75 75) u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3675⟩,⟨⟨Z621,Z5707,Z621,Z621⟩,⟨(R u96 Z1654 96),(R Z6698 u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2930 113),(R Z7466 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4754⟩,⟨⟨(R Z1014 u52 52),(R Z5895 u77 77),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1968,(R Z6885 u75 75),Z1968,Z1968⟩,⟨Z3153,(R Z7607 u118 118),Z3153,Z3153⟩,Z5007⟩,⟨⟨(R Z1197 u119 119),(R Z6238 u75 75),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u112 Z2273 112),Z7095,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3393,(R (R (R Z7823 u105 105) u118 118) u119 119),Z3393,Z3393⟩,Z5186⟩⟩,⟨⟨⟨Z335,Z5504,Z335,Z335⟩,⟨(R u32 Z1522 32),(R Z6474 u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2556 113),(R (R Z7370 u75 75) u105 105),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩,⟨⟨(R Z723 u74 74),Z5750,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6746,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2990,(R Z7494 u105 105),Z2990,Z2990⟩,Z4782⟩,⟨⟨Z1044,(R Z6002 u105 105),Z1044,Z1044⟩,⟨(R u48 Z2045 48),Z6947,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3207,(R Z7648 u119 119),Z3207,Z3207⟩,Z5059⟩,⟨⟨(R u96 Z1241 96),(R Z6282 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2315,(R Z7130 u105 105),Z2315,Z2315⟩,Z3446,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5283,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u89 Z1342 89),(R Z6338 u77 77),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2386 112),(R Z7167 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3522⟩,⟨⟨(R u10 Z472 10),Z5583,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u32 Z1580 32),(R Z6610 u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2731 u118 118) u119 119),(R (R Z7406 u77 77) u118 118),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩,Z3859⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5816,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1871,(R Z6799 u105 105),Z1871,Z1871⟩,⟨Z3044,Z7543,Z3044,Z3044⟩,Z4871⟩,⟨⟨Z1116,Z6062,Z1116,Z1116⟩,⟨(R u10 Z2145 10),(R Z7055 u75 75),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7747,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5101⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5368,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1425 32),(R Z6384 u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2435 112),(R Z7308 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3633⟩,⟨⟨(R Z534 u9 9),Z5645,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1642 32),(R Z6644 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u51 Z2806 51),(R Z7431 u77 77),(R u51 Z2806 51),(R u51 Z2806 51)⟩,Z3880⟩,⟨⟨(R u51 Z943 51),Z5855,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1927,Z6846,Z1927,Z1927⟩,⟨Z3115,(R Z7571 u105 105),Z3115,Z3115⟩,Z4916⟩,⟨⟨Z1161,Z6120,Z1161,Z1161⟩,⟨Z2205,(R Z7080 u77 77),Z2205,Z2205⟩,⟨Z3335,(R (R Z7799 u105 105) u119 119),Z3335,Z3335⟩,Z5145⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5480,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1486,(R Z6432 u118 118),Z1486,Z1486⟩,⟨(R u112 Z2482 112),(R Z7335 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3701⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5724,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1658 96),Z6710,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2958,(R (R Z7472 u77 77) u105 105),Z2958,Z2958⟩,Z4759⟩,⟨⟨Z1018,Z5951,Z1018,Z1018⟩,⟨(R Z1976 u118 118),Z6893,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3157,Z7611,Z3157,Z3157⟩,Z5028⟩,⟨⟨(R u32 Z1209 32),(R Z6246 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2280 112),(R Z7102 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3399,(R (R Z7827 u105 105) u119 119),Z3399,Z3399⟩,Z5203⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5537,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),Z6484,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R (R Z7378 u75 75) u105 105) u118 118),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3814⟩,⟨⟨Z738,Z5793,Z738,Z738⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R Z6767 u75 75),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨Z2996,Z7499,Z2996,Z2996⟩,Z4804⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6016 u119 119),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u112 Z2058 112),Z6961,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3222,(R Z7660 u105 105),Z3222,Z3222⟩,Z5063⟩,⟨⟨(R u89 Z1281 89),(R Z6290 u75 75),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2344 u77 77) u105 105),Z7135,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3452,Z5253⟩⟩⟩,⟨⟨⟨⟨Z149,Z5291,Z149,Z149⟩,⟨Z1379,(R Z6348 u77 77),Z1379,Z1379⟩,⟨(R u112 Z2390 112),(R (R Z7293 u75 75) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3533⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z5591,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1600 96),Z6620,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2754,(R Z7413 u77 77),Z2754,Z2754⟩,Z3863⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5833,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6808,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z3051 u115 115),(R (R Z7548 u105 105) u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4884⟩,⟨⟨Z1127,(R Z6076 u105 105),Z1127,Z1127⟩,⟨(R u10 Z2156 10),(R (R Z7063 u75 75) u118 118),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3317,(R Z7752 u105 105),Z3317,Z3317⟩,Z5116⟩⟩,⟨⟨⟨Z261,Z5423,Z261,Z261⟩,⟨(R u32 Z1432 32),Z6396,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2466 48),(R (R Z7315 u75 75) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3641⟩,⟨⟨(R u10 Z567 10),Z5671,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1646 96),(R (R Z6676 u118 118) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2843,(R (R Z7449 u77 77) u119 119),Z2843,Z2843⟩,Z4733⟩,⟨⟨(R Z957 u17 17),Z5859,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1932,(R Z6859 u119 119),Z1932,Z1932⟩,⟨(R (R Z3131 u53 53) u57 57),Z7589,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4957⟩,⟨⟨Z1175,(R Z6142 u105 105),Z1175,Z1175⟩,⟨(R (R Z2238 u75 75) u105 105),Z7085,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3352,(R (R Z7808 u118 118) u119 119),Z3352,Z3352⟩,Z5158⟩⟩,⟨⟨⟨Z308,Z5489,Z308,Z308⟩,⟨(R u89 Z1499 89),Z6444,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2487 112),(R Z7341 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3733⟩,⟨⟨Z671,Z5741,Z671,Z671⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6728,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7482 u77 77) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4763⟩,⟨⟨Z1023,(R Z5966 u75 75),Z1023,Z1023⟩,⟨(R u99 Z2004 99),Z6899,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z3176,(R Z7616 u105 105),Z3176,Z3176⟩,Z5049⟩,⟨⟨(R u32 Z1218 32),(R Z6256 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2295,Z7106,Z2295,Z2295⟩,⟨Z3420,(R (R Z7843 u118 118) u119 119),Z3420,Z3420⟩,Z5220⟩⟩,⟨⟨⟨Z353,Z5558,Z353,Z353⟩,⟨(R u96 Z1548 96),Z6540,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u116 Z2671 116),(R (R Z7382 u75 75) u105 105),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3824⟩,⟨⟨Z749,Z5801,Z749,Z749⟩,⟨Z1833,(R (R Z6775 u75 75) u119 119),Z1833,Z1833⟩,⟨(R u51 Z3004 51),(R Z7505 u105 105),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4812⟩,⟨⟨Z1083,Z6028,Z1083,Z1083⟩,⟨(R u112 Z2067 112),(R Z6975 u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3234,Z7665,Z3234,Z3234⟩,Z5067⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R Z6300 u77 77),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R u48 Z2349 48),(R Z7148 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3467,Z5260⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),Z5304,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u89 Z1390 89),Z6356,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2407 48),(R (R Z7299 u75 75) u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3613⟩,⟨⟨Z518,Z5618,Z518,Z518⟩,⟨(R u96 Z1604 96),(R (R Z6633 u105 105) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7419 u77 77) u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3869⟩,⟨⟨Z922,Z5843,Z922,Z922⟩,⟨Z1905,Z6819,Z1905,Z1905⟩,⟨(R Z3078 u52 52),(R (R Z7557 u118 118) u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4898⟩,⟨⟨(R Z1143 u118 118),(R Z6088 u119 119),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7068 u77 77),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3322,(R Z7761 u118 118),Z3322,Z3322⟩,Z5133⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5436,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1446 96),Z6404,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2474 112),(R Z7319 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3666⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5702,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1650 96),(R Z6688 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7461 u77 77) u105 105),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z4744⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5868,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1950,(R Z6867 u105 105),Z1950,Z1950⟩,⟨Z3145,Z7594,Z3145,Z3145⟩,Z4989⟩,⟨⟨Z1186,Z6162,Z1186,Z1186⟩,⟨(R u48 Z2255 48),(R Z7091 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3378,(R Z7812 u119 119),Z3378,Z3378⟩,Z5173⟩⟩,⟨⟨⟨(R Z321 u5 5),Z5499,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u89 Z1510 89),Z6462,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7358 u75 75) u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3759⟩,⟨⟨Z695,Z5745,Z695,Z695⟩,⟨Z1750,Z6740,Z1750,Z1750⟩,⟨Z2984,(R Z7488 u77 77),Z2984,Z2984⟩,Z4769⟩,⟨⟨(R u116 Z1030 116),Z5982,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u99 Z2021 99),(R (R Z6941 u77 77) u118 118),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z3191,Z7630,Z3191,Z3191⟩,Z5054⟩,⟨⟨(R u96 Z1232 96),(R (R Z6274 u75 75) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2310,(R Z7114 u119 119),Z2310,Z2310⟩,⟨Z3434,(R Z7851 u119 119),Z3434,Z3434⟩,Z5230⟩⟩,⟨⟨⟨Z378,Z5565,Z378,Z378⟩,⟨(R u96 Z1559 96),(R Z6552 u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z7391 u75 75) u118 118),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3830⟩,⟨⟨Z777,Z5807,Z777,Z777⟩,⟨(R u99 Z1848 99),(R Z6783 u77 77),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u51 Z3017 51),(R Z7524 u105 105),(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4831⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6042 u77 77),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u112 Z2074 112),(R Z7009 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3260,(R Z7671 u105 105),Z3260,Z3260⟩,Z5071⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),(R Z6318 u77 77),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2361 48),(R (R Z7153 u105 105) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3493,Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z5277,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u89 Z1337 89),(R (R Z6332 u77 77) u118 118),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2377 112),(R Z7164 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3512⟩,⟨⟨Z404,Z5580,Z404,Z404⟩,⟨(R u32 Z1575 32),Z6566,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2724 113),(R Z7401 u77 77),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3848⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5813,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1856 116),Z6793,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z3035,Z7530,Z3035,Z3035⟩,Z4857⟩,⟨⟨Z1105,Z6052,Z1105,Z1105⟩,⟨Z2136,(R Z7031 u119 119),Z2136,Z2136⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7743 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5095⟩⟩,⟨⟨⟨Z187,Z5309,Z187,Z187⟩,⟨Z1404,(R Z6374 u105 105),Z1404,Z1404⟩,⟨(R u112 Z2432 112),(R (R Z7305 u75 75) u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3619⟩,⟨⟨Z530,Z5636,Z530,Z530⟩,⟨(R u32 Z1629 32),(R (R Z6638 u105 105) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2797,(R Z7426 u77 77),Z2797,Z2797⟩,Z3877⟩,⟨⟨Z936,Z5849,Z936,Z936⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6843 u118 118),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z3105,(R Z7563 u119 119),Z3105,Z3105⟩,Z4906⟩,⟨⟨Z1148,(R Z6110 u77 77),Z1148,Z1148⟩,⟨Z2189,(R (R Z7077 u77 77) u118 118),Z2189,Z2189⟩,⟨Z3328,Z7767,Z3328,Z3328⟩,Z5142⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5477,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1457 96),(R Z6422 u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2479 112),(R (R Z7328 u75 75) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3677⟩,⟨⟨Z622,Z5712,Z622,Z622⟩,⟨(R u96 Z1655 96),(R Z6700 u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R (R Z7469 u77 77) u105 105) u118 118),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z4755⟩,⟨⟨(R Z1015 u52 52),Z5907,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1971 u118 118),Z6887,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3154,(R Z7608 u119 119),Z3154,Z3154⟩,Z5022⟩,⟨⟨(R Z1198 u119 119),(R Z6240 u75 75),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u112 Z2274 112),Z7097,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3394,(R (R Z7824 u105 105) u118 118),Z3394,Z3394⟩,Z5189⟩⟩,⟨⟨⟨Z336,Z5505,Z336,Z336⟩,⟨(R u32 Z1523 32),(R Z6476 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2557 113),(R (R Z7372 u75 75) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3764⟩,⟨⟨Z735,Z5760,Z735,Z735⟩,⟨(R (R Z1762 u66 66) u97 97),Z6747,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2991,(R Z7496 u118 118),Z2991,Z2991⟩,Z4783⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6010 u118 118),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u48 Z2047 48),(R Z6952 u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3208 u118 118),Z7649,(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z5060⟩,⟨⟨(R u96 Z1242 96),(R Z6284 u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2319,(R Z7132 u118 118),Z2319,Z2319⟩,Z3447,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5287,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1359 u74 74),(R Z6342 u77 77),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2387 112),(R Z7168 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3524⟩,⟨⟨(R u10 Z475 10),Z5584,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u32 Z1581 32),(R Z6612 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2748,(R (R Z7407 u77 77) u119 119),Z2748,Z2748⟩,Z3860⟩,⟨⟨Z883,Z5819,Z883,Z883⟩,⟨Z1873,(R Z6802 u119 119),Z1873,Z1873⟩,⟨(R Z3046 u115 115),Z7544,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4874⟩,⟨⟨Z1119,Z6064,Z1119,Z1119⟩,⟨(R u10 Z2146 10),(R Z7058 u75 75),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7749 u105 105) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5104⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5386,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1426 32),(R Z6386 u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2436 112),(R Z7310 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3635⟩,⟨⟨(R Z536 u9 9),Z5649,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1643 96),(R Z6648 u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2807,(R Z7445 u77 77),Z2807,Z2807⟩,Z3881⟩,⟨⟨(R u51 Z945 51),Z5856,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1929,Z6847,Z1929,Z1929⟩,⟨Z3121,(R Z7574 u119 119),Z3121,Z3121⟩,Z4926⟩,⟨⟨Z1164,Z6122,Z1164,Z1164⟩,⟨Z2208,(R Z7081 u77 77),Z2208,Z2208⟩,⟨Z3337,(R Z7800 u105 105),Z3337,Z3337⟩,Z5146⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5484,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1488 u25 25),(R Z6434 u119 119),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2483 112),(R (R Z7336 u75 75) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3703⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5727,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1712,Z6712,Z1712,Z1712⟩,⟨Z2959,(R (R (R Z7479 u77 77) u118 118) u119 119),Z2959,Z2959⟩,Z4760⟩,⟨⟨(R u116 Z1019 116),Z5954,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1977,(R Z6894 u105 105),Z1977,Z1977⟩,⟨Z3158,(R (R Z7613 u105 105) u118 118),Z3158,Z3158⟩,Z5037⟩,⟨⟨(R u32 Z1212 32),(R Z6248 u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2281 112),(R Z7103 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3412,(R (R Z7828 u105 105) u119 119),Z3412,Z3412⟩,Z5211⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5554,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),Z6488,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R (R Z7379 u75 75) u105 105) u119 119),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3816⟩,⟨⟨Z739,Z5794,Z739,Z739⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R Z6769 u75 75),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨Z2997,Z7500,Z2997,Z2997⟩,Z4805⟩,⟨⟨Z1070,Z6020,Z1070,Z1070⟩,⟨(R u112 Z2061 112),Z6963,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3225,(R Z7662 u118 118),Z3225,Z3225⟩,Z5064⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R Z6292 u75 75),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R Z2345 u77 77),Z7136,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3455,Z5257⟩⟩⟩,⟨⟨⟨⟨Z158,Z5293,Z158,Z158⟩,⟨Z1380,Z6350,Z1380,Z1380⟩,⟨(R u48 Z2402 48),(R (R Z7294 u75 75) u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3572⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5597,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1601 96),Z6624,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7415 u77 77),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3864⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5836,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6810,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z3052,(R Z7549 u105 105),Z3052,Z3052⟩,Z4894⟩,⟨⟨Z1129,(R Z6082 u118 118),Z1129,Z1129⟩,⟨Z2176,(R (R Z7064 u75 75) u119 119),Z2176,Z2176⟩,⟨Z3318,(R Z7753 u105 105),Z3318,Z3318⟩,Z5122⟩⟩,⟨⟨⟨Z262,Z5427,Z262,Z262⟩,⟨(R u96 Z1440 96),Z6398,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2467 48),(R (R Z7316 u75 75) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3661⟩,⟨⟨(R u10 Z568 10),Z5679,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u96 Z1647 96),(R Z6680 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2844,(R Z7450 u77 77),Z2844,Z2844⟩,Z4736⟩,⟨⟨Z967,Z5860,Z967,Z967⟩,⟨Z1934,(R (R Z6864 u105 105) u118 118),Z1934,Z1934⟩,⟨Z3132,(R Z7590 u105 105),Z3132,Z3132⟩,Z4974⟩,⟨⟨Z1177,(R Z6150 u118 118),Z1177,Z1177⟩,⟨(R u48 Z2248 48),Z7087,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3359,(R Z7809 u118 118),Z3359,Z3359⟩,Z5160⟩⟩,⟨⟨⟨Z309,Z5490,Z309,Z309⟩,⟨(R u89 Z1503 89),Z6448,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u113 Z2507 113),(R Z7354 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3741⟩,⟨⟨(R u10 Z676 10),Z5742,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6734,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2976,(R (R Z7483 u77 77) u119 119),Z2976,Z2976⟩,Z4764⟩,⟨⟨(R u116 Z1024 116),(R Z5968 u75 75),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u99 Z2010 99),(R (R Z6925 u75 75) u105 105),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z3181,(R Z7617 u105 105),Z3181,Z3181⟩,Z5050⟩,⟨⟨(R u32 Z1219 32),(R Z6262 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2300,Z7108,Z2300,Z2300⟩,⟨Z3424,(R (R Z7844 u118 118) u119 119),Z3424,Z3424⟩,Z5221⟩⟩,⟨⟨⟨Z354,Z5561,Z354,Z354⟩,⟨(R u96 Z1556 96),(R Z6542 u105 105),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u116 Z2672 116),(R (R (R Z7388 u75 75) u118 118) u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3825⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5803,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u99 Z1845 99),(R Z6776 u75 75),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z3005,(R Z7508 u119 119),Z3005,Z3005⟩,Z4817⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6030,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u112 Z2070 112),(R Z6994 u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3235,(R (R Z7668 u105 105) u118 118),Z3235,Z3235⟩,Z5068⟩,⟨⟨(R u89 Z1293 89),(R Z6302 u77 77),(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2350 48),Z7149,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3488,Z5261⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),Z5305,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1395,Z6362,Z1395,Z1395⟩,⟨(R u48 Z2411 48),(R (R (R Z7300 u75 75) u77 77) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3614⟩,⟨⟨Z519,Z5621,Z519,Z519⟩,⟨(R u96 Z1605 96),(R (R Z6634 u105 105) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u51 Z2792 51),(R Z7420 u77 77),(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3871⟩,⟨⟨Z927,Z5845,Z927,Z927⟩,⟨Z1911,Z6821,Z1911,Z1911⟩,⟨(R u116 Z3080 116),(R Z7559 u118 118),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4900⟩,⟨⟨(R Z1144 u118 118),Z6098,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z7069 u77 77),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3323,(R Z7763 u119 119),Z3323,Z3323⟩,Z5137⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5453,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1450 96),Z6410,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2475 112),(R Z7320 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3668⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5704,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1651 96),(R Z6690 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2921 113),(R (R Z7463 u77 77) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4746⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5869,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1954,(R (R Z6874 u118 118) u119 119),Z1954,Z1954⟩,⟨Z3146,Z7595,Z3146,Z3146⟩,Z4993⟩,⟨⟨Z1188,Z6166,Z1188,Z1188⟩,⟨(R u48 Z2260 48),Z7092,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3380,(R Z7813 u119 119),Z3380,Z3380⟩,Z5183⟩⟩,⟨⟨⟨(R Z322 u5 5),Z5501,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R Z1516 u77 77),Z6464,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7359 u75 75),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3760⟩,⟨⟨Z717,Z5746,Z717,Z717⟩,⟨Z1755,(R Z6741 u105 105),Z1755,Z1755⟩,⟨Z2985,Z7489,Z2985,Z2985⟩,Z4773⟩,⟨⟨(R u116 Z1031 116),Z5990,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z2027 u119 119),(R Z6943 u77 77),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3194,Z7631,Z3194,Z3194⟩,Z5056⟩,⟨⟨(R u96 Z1235 96),(R (R Z6276 u75 75) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2312,Z7115,Z2312,Z2312⟩,Z3436,Z5231⟩⟩,⟨⟨⟨Z379,Z5567,Z379,Z379⟩,⟨(R u96 Z1560 96),(R Z6554 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z7392 u75 75) u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3831⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5809,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z6785 u77 77),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨Z3018,(R Z7526 u118 118),Z3018,Z3018⟩,Z4848⟩,⟨⟨Z1095,(R Z6044 u77 77),Z1095,Z1095⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7012 u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3261 u119 119),(R Z7672 u105 105),(R Z3261 u119 119),(R Z3261 u119 119)⟩,Z5072⟩,⟨⟨Z1307,(R Z6320 u77 77),Z1307,Z1307⟩,⟨(R u48 Z2362 48),(R (R Z7154 u105 105) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3495,Z5265⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z5280,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u89 Z1338 89),(R (R Z6334 u77 77) u119 119),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2378 112),(R Z7165 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3517⟩,⟨⟨Z405,Z5581,Z405,Z405⟩,⟨(R u32 Z1576 32),Z6568,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2725 113),(R Z7403 u77 77),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3849⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5814,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1858 116),Z6796,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z3037,(R Z7539 u105 105),Z3037,Z3037⟩,Z4858⟩,⟨⟨Z1114,Z6054,Z1114,Z1114⟩,⟨(R u10 Z2140 10),(R Z7033 u119 119),(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7744 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5097⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5312,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1411 u75 75),(R Z6376 u105 105),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2433 112),(R (R Z7306 u75 75) u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3620⟩,⟨⟨Z531,Z5638,Z531,Z531⟩,⟨(R u32 Z1632 32),(R (R Z6639 u105 105) u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u51 Z2804 51),(R (R Z7427 u77 77) u105 105),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3878⟩,⟨⟨Z941,Z5850,Z941,Z941⟩,⟨Z1924,(R Z6844 u119 119),Z1924,Z1924⟩,⟨Z3108,Z7565,Z3108,Z3108⟩,Z4910⟩,⟨⟨Z1155,Z6114,Z1155,Z1155⟩,⟨Z2193,(R (R Z7078 u77 77) u119 119),Z2193,Z2193⟩,⟨Z3331,Z7768,Z3331,Z3331⟩,Z5143⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5478,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1458 96),(R Z6424 u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2480 112),(R Z7329 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3697⟩,⟨⟨Z628,Z5720,Z628,Z628⟩,⟨(R u96 Z1656 96),Z6704,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R (R Z7470 u77 77) u105 105) u119 119),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z4756⟩,⟨⟨Z1016,Z5946,Z1016,Z1016⟩,⟨Z1972,Z6888,Z1972,Z1972⟩,⟨Z3155,Z7609,Z3155,Z3155⟩,Z5024⟩,⟨⟨(R Z1199 u119 119),(R Z6242 u75 75),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2275 112),Z7099,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3395,(R (R Z7825 u105 105) u118 118),Z3395,Z3395⟩,Z5192⟩⟩,⟨⟨⟨Z346,Z5516,Z346,Z346⟩,⟨(R u32 Z1531 32),(R Z6478 u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2558 113),(R (R Z7373 u75 75) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3810⟩,⟨⟨Z736,Z5785,Z736,Z736⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6765 u75 75),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2993,(R Z7497 u119 119),Z2993,Z2993⟩,Z4799⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6012 u118 118),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2048 48),(R Z6955 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3210 u118 118),Z7650,(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z5061⟩,⟨⟨(R u96 Z1244 96),(R Z6286 u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2342 u105 105),(R Z7133 u119 119),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3449,Z5242⟩⟩⟩,⟨⟨⟨⟨Z141,Z5288,Z141,Z141⟩,⟨Z1360,(R Z6344 u77 77),Z1360,Z1360⟩,⟨(R u112 Z2388 112),(R Z7169 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3525⟩,⟨⟨(R u10 Z478 10),Z5585,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1582 32),(R Z6614 u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2749,(R Z7409 u77 77),Z2749,Z2749⟩,Z3861⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5831,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6804,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z3047 u115 115),Z7545,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4875⟩,⟨⟨Z1121,Z6070,Z1121,Z1121⟩,⟨(R u10 Z2151 10),(R Z7060 u75 75),(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7750 u105 105) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5106⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5414,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1430 32),(R Z6388 u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2457 48),(R Z7312 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3637⟩,⟨⟨(R Z538 u9 9),Z5658,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1644 96),(R Z6650 u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2811 u53 53),(R (R Z7446 u77 77) u105 105),(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z3885⟩,⟨⟨(R u51 Z946 51),Z5857,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1930,(R Z6856 u105 105),Z1930,Z1930⟩,⟨(R (R Z3126 u53 53) u57 57),Z7575,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4928⟩,⟨⟨Z1166,Z6130,Z1166,Z1166⟩,⟨(R u99 Z2223 99),Z7082,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3339,(R Z7801 u105 105),Z3339,Z3339⟩,Z5147⟩⟩,⟨⟨⟨Z300,Z5486,Z300,Z300⟩,⟨(R Z1489 u25 25),(R Z6436 u119 119),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2484 112),(R (R Z7338 u75 75) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3704⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5733,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1723,(R Z6715 u75 75),Z1723,Z1723⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7480 u77 77) u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4761⟩,⟨⟨Z1021,Z5956,Z1021,Z1021⟩,⟨Z1980,(R Z6896 u118 118),Z1980,Z1980⟩,⟨Z3163,(R (R Z7614 u105 105) u119 119),Z3163,Z3163⟩,Z5040⟩,⟨⟨(R u32 Z1215 32),(R Z6254 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2285 112),Z7104,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3417,(R (R Z7829 u105 105) u119 119),Z3417,Z3417⟩,Z5213⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5555,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1546 96),Z6492,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u116 Z2668 116),(R (R Z7380 u75 75) u105 105),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3817⟩,⟨⟨Z740,Z5797,Z740,Z740⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z6771 u75 75),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨Z2998,Z7502,Z2998,Z2998⟩,Z4808⟩,⟨⟨Z1072,Z6024,Z1072,Z1072⟩,⟨(R u112 Z2064 112),(R Z6964 u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3226,(R Z7663 u119 119),Z3226,Z3226⟩,Z5065⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),(R Z6294 u77 77),(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z7145 u105 105),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3460,Z5258⟩⟩⟩,⟨⟨⟨⟨Z159,Z5298,Z159,Z159⟩,⟨(R Z1383 u25 25),Z6352,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2404 48),(R (R Z7295 u75 75) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3589⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5601,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1602 96),Z6626,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7416 u77 77) u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3866⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5837,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1899,(R Z6811 u105 105),Z1899,Z1899⟩,⟨Z3075,(R Z7550 u105 105),Z3075,Z3075⟩,Z4896⟩,⟨⟨Z1138,(R Z6084 u118 118),Z1138,Z1138⟩,⟨Z2179,(R Z7065 u75 75),Z2179,Z2179⟩,⟨Z3319,(R (R Z7759 u118 118) u119 119),Z3319,Z3319⟩,Z5125⟩⟩,⟨⟨⟨Z263,Z5429,Z263,Z263⟩,⟨(R u96 Z1444 96),Z6400,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2471 48),(R Z7317 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3663⟩,⟨⟨Z590,Z5692,Z590,Z590⟩,⟨(R u96 Z1648 96),(R Z6684 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2865 u52 52),(R Z7451 u77 77),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4740⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5864,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1943,(R (R Z6865 u105 105) u119 119),Z1943,Z1943⟩,⟨Z3133,(R Z7592 u118 118),Z3133,Z3133⟩,Z4984⟩,⟨⟨Z1180,(R Z6154 u119 119),Z1180,Z1180⟩,⟨(R u48 Z2249 48),(R Z7088 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3372,(R Z7810 u118 118),Z3372,Z3372⟩,Z5163⟩⟩,⟨⟨⟨Z310,Z5491,Z310,Z310⟩,⟨(R u89 Z1505 89),Z6454,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u113 Z2508 113),(R (R Z7355 u75 75) u105 105),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3756⟩,⟨⟨(R u10 Z677 10),Z5743,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6735,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2978,(R (R Z7484 u77 77) u119 119),Z2978,Z2978⟩,Z4766⟩,⟨⟨(R u116 Z1025 116),(R Z5970 u77 77),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u99 Z2014 99),(R Z6933 u77 77),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z3182,(R Z7624 u118 118),Z3182,Z3182⟩,Z5051⟩,⟨⟨(R u32 Z1221 32),(R Z6264 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2303,(R Z7111 u105 105),Z2303,Z2303⟩,⟨Z3427,(R Z7849 u119 119),Z3427,Z3427⟩,Z5224⟩⟩,⟨⟨⟨Z374,Z5563,Z374,Z374⟩,⟨(R u96 Z1557 96),(R Z6544 u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u116 Z2673 116),(R (R Z7389 u75 75) u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3827⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5804,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u99 Z1846 99),(R Z6779 u77 77),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u51 Z3007 51),Z7510,(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z4821⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6038 u75 75),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u112 Z2071 112),(R Z6997 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3236,(R (R Z7669 u105 105) u119 119),Z3236,Z3236⟩,Z5069⟩,⟨⟨(R u89 (R u73 Z1296 73) 89),(R Z6304 u77 77),(R u89 (R u73 Z1296 73) 89),(R u89 (R u73 Z1296 73) 89)⟩,⟨(R u48 Z2351 48),Z7150,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3489,Z5262⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z5306,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u89 Z1397 89),Z6364,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2428 112),(R (R (R Z7302 u75 75) u77 77) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3615⟩,⟨⟨Z520,Z5624,Z520,Z520⟩,⟨(R u96 Z1606 96),(R (R Z6635 u105 105) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u51 Z2794 51),(R Z7421 u77 77),(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3872⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5846,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6822 u105 105),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 Z3086 116),(R Z7560 u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z4901⟩,⟨⟨(R Z1145 u118 118),Z6100,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R (R Z2186 u74 74) u105 105),(R Z7072 u77 77),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3325,(R Z7764 u119 119),Z3325,Z3325⟩,Z5138⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5455,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1451 96),Z6412,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2476 112),(R Z7322 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3670⟩,⟨⟨(R Z616 u75 75),Z5705,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1652 96),(R Z6692 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2924 113),(R (R Z7464 u77 77) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4751⟩,⟨⟨Z989,Z5870,Z989,Z989⟩,⟨Z1957,(R Z6879 u119 119),Z1957,Z1957⟩,⟨Z3151,Z7596,Z3151,Z3151⟩,Z5001⟩,⟨⟨Z1191,Z6168,Z1191,Z1191⟩,⟨(R u48 Z2261 48),Z7093,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3384,(R Z7814 u119 119),Z3384,Z3384⟩,Z5184⟩⟩,⟨⟨⟨(R Z323 u5 5),Z5502,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1520 32),(R Z6466 u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7360 u75 75),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3761⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5748,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R Z1759 u97 97),(R Z6743 u118 118),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2988,Z7491,Z2988,Z2988⟩,Z4775⟩,⟨⟨Z1036,Z5992,Z1036,Z1036⟩,⟨(R u48 Z2039 48),(R Z6944 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3205 u118 118),Z7644,(R Z3205 u118 118),(R Z3205 u118 118)⟩,Z5057⟩,⟨⟨(R u96 Z1236 96),(R (R Z6278 u75 75) u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2313,Z7116,Z2313,Z2313⟩,Z3443,Z5233⟩⟩,⟨⟨⟨Z380,Z5577,Z380,Z380⟩,⟨(R u96 Z1561 96),(R Z6556 u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7395 u75 75),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3832⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5810,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 (R u99 Z1852 99) 116),(R (R Z6786 u77 77) u105 105),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨Z3028,(R Z7527 u119 119),Z3028,Z3028⟩,Z4850⟩,⟨⟨Z1096,Z6046,Z1096,Z1096⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7017 u105 105) u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3262 u119 119),(R Z7683 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩,Z5077⟩,⟨⟨(R u10 Z1324 10),(R (R Z6322 u77 77) u105 105),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u48 Z2364 48),(R Z7155 u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3496,Z5266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23568 ok23568)
