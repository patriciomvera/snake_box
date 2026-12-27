import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s41808 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 69827243663423) (lf 9224434964440348983310) (lf 2113540)) (node (lf 125906229502117) (lf 9371720687753653223440) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 9298140892434703007788) (lf 118210990497927) (lf 118210990497927)) (node (lf 14832738461) (lf 11007172644) (lf 14832738461) (lf 14832738461))) (node (node (lf 7379454317793297612932) (lf 3277079) (lf 115459056353306) (lf 7379454317793297612932)) (node (lf 61026184060967) (lf 8043681219631762702360) (lf 61026184060967) (lf 61026184060967)) (node (lf 7315497029) (lf 8855337977568157040698) (lf 7315497029) (lf 7315497029)) (node (lf 1958119) (lf 141300398456900) (lf 1958119) (lf 1958119))) (node (node (lf 10182981059645553156100) (lf 3244363) (lf 111061815083046) (lf 10182981059645553156100)) (node (lf 1499287) (lf 9371846795140289593372) (lf 1499287) (lf 1499287)) (node (lf 14027432081) (lf 9372026973210245202010) (lf 14027432081) (lf 14027432081)) (node (lf 9298240007368015970476) (lf 8707502788712033533960) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 87421711769739) (lf 3506559) (lf 9224281871739832057924) (lf 87421711769739)) (node (lf 17114325167) (lf 9371927861033094037534) (lf 17114325167) (lf 17114325167)) (node (lf 5973385289) (lf 1044923633766301710) (lf 5973385289) (lf 5973385289)) (node (lf 16711868599) (lf 8707529813608332689422) (lf 16711868599) (lf 16711868599)))) (node (node (node (lf 2483200005) (lf 1056893) (lf 108861583835156) (lf 2483200005)) (node (lf 127004935774343) (lf 9371846788543219826704) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259970569) (lf 9150485876150976970798) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967038159) (lf 891803996489564198) (lf 14967038159) (lf 14967038159))) (node (node (lf 1171471) (lf 3490077) (lf 8781695098869074690074) (lf 1171471)) (node (lf 3288719377) (lf 6198817663272125448220) (lf 3288719377) (lf 3288719377)) (node (lf 61028331806795) (lf 8855355999663247949896) (lf 61028331806795) (lf 61028331806795)) (node (lf 132506789388489) (lf 1157562556476244038) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7822230220957885309060) (lf 3539291) (lf 8560181054193896308774) (lf 7822230220957885309060)) (node (lf 16711622837) (lf 9372062967922403770396) (lf 16711622837) (lf 16711622837)) (node (lf 64327135158341) (lf 1157503178686709768) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507191861423) (lf 693629117190586376) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1946378261) (lf 1144046259834699888) (lf 8781596046065551425610) (lf 1946378261)) (node (lf 1564833) (lf 7379517376979811090472) (lf 1564833) (lf 1564833)) (node (lf 1794139) (lf 17248190484) (lf 1794139) (lf 1794139)) (node (lf 13872528070709319761976) (lf 7748371179367729233934) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 84672461881366) (lf 11208417415)) (node (lf 101716168335525) (lf 6420169582758764707864) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 9298239972726016966702) (lf 128106595131529) (lf 128106595131529)) (node (lf 1827033) (lf 13557309514) (lf 1827033) (lf 1827033))) (node (node (lf 113811198697607) (lf 3424553) (lf 115459727441956) (lf 113811198697607)) (node (lf 16174686353) (lf 6641584557038233780252) (lf 16174686353) (lf 16174686353)) (node (lf 122609439695047) (lf 9150512914241415659596) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906726091) (lf 1157555960211685458) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782161559) (lf 3244399) (lf 137452107808836) (lf 118209782161559)) (node (lf 8389107771) (lf 8855220868584682405918) (lf 8389107771) (lf 8389107771)) (node (lf 121510330671253) (lf 1157536164036034568) (lf 121510330671253) (lf 121510330671253)) (node (lf 111225898279995991998988336) (lf 111059801817096) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 34636696838159) (lf 6346382602065745772560) (lf 34636696838159) (lf 34636696838159)) (node (lf 1728707) (lf 8855364989270316662824) (lf 1728707) (lf 1728707)) (node (lf 122610245066955) (lf 10805755926) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204713140411) (lf 115458251046926) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 84122371432583) (lf 3326221) (lf 10067279894) (lf 84122371432583)) (node (lf 8560118009301034123400) (lf 9150296712871999160344) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129206509478091) (lf 9372062981116543303732) (lf 129206509478091) (lf 129206509478091)) (node (lf 1876163) (lf 2105460) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059465) (lf 3178821) (lf 9224263839749136498724) (lf 114908697059465)) (node (lf 12685058213) (lf 6862999529118679597084) (lf 12685058213) (lf 12685058213)) (node (lf 5436465229) (lf 9298239990318203011150) (lf 5436465229) (lf 5436465229)) (node (lf 139104127639757) (lf 1126029660020228204) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84122774184073) (lf 3473785) (lf 130855977467986) (lf 84122774184073)) (node (lf 4228341807) (lf 9297996769550045495326) (lf 4228341807) (lf 4228341807)) (node (lf 14564384979) (lf 725164211931660302) (lf 14564384979) (lf 14564384979)) (node (lf 1007733) (lf 8781559980984648679432) (lf 1007733) (lf 1007733))) (node (node (lf 270353) (lf 8043492064049366286352) (lf 270353) (lf 270353)) (node (lf 8412670172896167502018) (lf 9371765739143089799212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369947) (lf 891801247240732698) (lf 8389369947) (lf 8389369947)) (node (lf 68727732019293) (lf 8560181040999756775438) (lf 68727732019293) (lf 68727732019293))))) (node (node (node (node (lf 1138823) (lf 115457138711704186097745982) (lf 7453160227091591118868) (lf 1138823)) (node (lf 1026919682362613892) (lf 7600842263873569800208) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127007486173319) (lf 9372062976718496792620) (lf 127007486173319) (lf 127007486173319)) (node (lf 8523604059) (lf 891802896977936420) (lf 8523604059) (lf 8523604059))) (node (node (lf 13624270987) (lf 3408153) (lf 10335715354) (lf 13624270987)) (node (lf 61027123585039) (lf 8043708241229526974488) (lf 61027123585039) (lf 61027123585039)) (node (lf 121509793849541) (lf 9371873833230728282170) (lf 121509793849541) (lf 121509793849541)) (node (lf 1892519) (lf 1157536168196784198) (lf 1892519) (lf 1892519))) (node (node (lf 99516071190661) (lf 3391821) (lf 130853024677926) (lf 99516071190661)) (node (lf 8120639543) (lf 8855355975473992138780) (lf 8120639543) (lf 8120639543)) (node (lf 1728595) (lf 9298276037806919712880) (lf 1728595) (lf 1728595)) (node (lf 69826572574799) (lf 81372987424776) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 120407060603019) (lf 878304192388087836) (lf 9224416979728653418564) (lf 120407060603019)) (node (lf 516145) (lf 9372080983420424912926) (lf 516145) (lf 516145)) (node (lf 5973286937) (lf 1071945231530573838) (lf 5973286937) (lf 5973286937)) (node (lf 15503909047) (lf 8559964868217642598414) (lf 15503909047) (lf 15503909047)))) (node (node (node (lf 11074084997) (lf 2105597) (lf 129752305074196) (lf 11074084997)) (node (lf 1035927981128999046) (lf 9150503874056812068880) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912455614661) (lf 9150503890549486485550) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587295) (lf 1044926383820439590) (lf 17114587295) (lf 17114587295))) (node (node (lf 43433863667727) (lf 3490079) (lf 1125984577426194458) (lf 43433863667727)) (node (lf 7583703085) (lf 6715326497336932417564) (lf 7583703085) (lf 7583703085)) (node (lf 61029271330891) (lf 8855365006862502707272) (lf 61029271330891) (lf 61029271330891)) (node (lf 136905372803273) (lf 1157552661139882058) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 47832447000599) (lf 3440993) (lf 9224281855247157641254) (lf 47832447000599)) (node (lf 1531963) (lf 7379454321087469649950) (lf 1531963) (lf 1531963)) (node (lf 51132995510293) (lf 725164211529007112) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773452495) (lf 7305649318299359805448) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 846764701413228692) (lf 5829855753602429288464) (lf 1044946172009840714) (lf 846764701413228692)) (node (lf 1548449) (lf 7379535391378320605224) (lf 1548449) (lf 1548449)) (node (lf 52232909840411) (lf 909815645347594260) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153058409375531192) (lf 7231871352502177021966) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 1122313) (lf 3449251) (lf 8781388851895389683734) (lf 1122313)) (node (lf 128105521160359) (lf 8043483061248158040088) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560226109437932765320) (lf 9371765743541136310324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1810649) (lf 14093918290) (lf 1810649) (lf 1810649))) (node (node (lf 7600842271574581174410) (lf 3391797) (lf 11006804004) (lf 7600842271574581174410)) (node (lf 1523892) (lf 6862963500321660567580) (lf 1523892) (lf 1523892)) (node (lf 122609439694991) (lf 8855419052257054507084) (lf 122609439694991) (lf 122609439694991)) (node (lf 1126030764565946570) (lf 1157562557281550418) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 819742003801809030) (lf 3375473) (lf 129755660517446) (lf 819742003801809030)) (node (lf 8389107757) (lf 8043591150937750011934) (lf 8389107757) (lf 8389107757)) (node (lf 972894631594852500) (lf 1157552656710696968) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192107217) (lf 130851011411976) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86441664369572614550798350) (lf 7379400270195359711248) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459208065542299652) (lf 9150539916047970631720) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 122610245001371) (lf 1062938032812687382) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578660539) (lf 9530408974) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 110511187370119) (lf 3375377) (lf 909809595886157846) (lf 110511187370119)) (node (lf 4094009381) (lf 6641584554839210524696) (lf 4094009381) (lf 4094009381)) (node (lf 129207314800843) (lf 9150485880549023481910) (lf 129207314800843) (lf 129207314800843)) (node (lf 128658297356482) (lf 891820489163980868) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 7674638256168252850312) (lf 3342661) (lf 909817292467552292) (lf 7674638256168252850312)) (node (lf 1499191) (lf 7379535384781250838556) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 9371909876321398472788) (lf 5436448841) (lf 5436448841)) (node (lf 132507057823949) (lf 1157562559160598638) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 130857453863016) (lf 7969822190145161576584)) (node (lf 4228309023) (lf 8043681222930297585694) (lf 4228309023) (lf 4228309023)) (node (lf 122609976631495) (lf 1157516373229092878) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 8781596009781667708936) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319057) (lf 7379454313390888255504) (lf 1319057) (lf 1319057)) (node (lf 8412670172895966150788) (lf 7600977387255553949740) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241820701) (lf 945844442769276954) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658419772) (lf 8560199055398266290190) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1089541) (lf 17114816703) (lf 7453223277486374420500) (lf 1089541)) (node (lf 1324087980348211239) (lf 9371729694952907980816) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486466154191170060422) (lf 7527091332868290822190) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376054815) (lf 1157552658589745188) (lf 6376054815) (lf 6376054815))) (node (node (lf 5167620113) (lf 3522841) (lf 882790197145141274) (lf 5167620113)) (node (lf 131403384938639) (lf 9150548914451132366872) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 9298140900131284402234) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642281) (lf 1157552660871446598) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117108525670533) (lf 3342675) (lf 7453367402570055188518) (lf 117108525670533)) (node (lf 8120639529) (lf 8043735265026314502172) (lf 8120639529) (lf 8120639529)) (node (lf 1522266157846528083) (lf 88519813898248) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1648386740367253550) (lf 82472499068936) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 120409073901723) (lf 900827138461597726) (lf 8781560015069509140550) (lf 120409073901723)) (node (lf 499745) (lf 7600842277067709333544) (lf 499745) (lf 499745)) (node (lf 16711885015) (lf 1125988427059118094) (lf 16711885015) (lf 16711885015)) (node (lf 136354878636214) (lf 84671925010446) (lf 136354878636214) (lf 136354878636214)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 9224254823753788719124) (lf 13221798021)) (node (lf 31338833174565) (lf 9371900831738748370960) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 8855364992568851546158) (lf 128107132035271) (lf 128107132035271)) (node (lf 761945) (lf 141298385190950) (lf 761945) (lf 761945))) (node (node (lf 113809185431691) (lf 3309861) (lf 7453232293481722200100) (lf 113809185431691)) (node (lf 11879702701) (lf 7600770212876601507868) (lf 11879702701) (lf 11879702701)) (node (lf 100948774286038799349235726) (lf 9150539933640156676168) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579048063176) (lf 1157555959674814538) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10256777044239291973655) (lf 3539297) (lf 8707908129171172032550) (lf 10256777044239291973655)) (node (lf 16845873339) (lf 7527046288075924013086) (lf 16845873339) (lf 16845873339)) (node (lf 102762974726248130400632852) (lf 1157516372826439688) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017742) (lf 9224110701968642834440) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 990895282853224596) (lf 7526956208386795044880) (lf 1071972167820623954) (lf 990895282853224596)) (node (lf 2105529) (lf 7527172394363048755240) (lf 2105529) (lf 2105529)) (node (lf 67626072694811) (lf 1157552657516003348) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827377979451) (lf 8560036925811680657422) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 40134925950981) (lf 3383707) (lf 8560036930209727168534) (lf 40134925950981)) (node (lf 101716168319113) (lf 9371648634557661675544) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 9371864822732938641460) (lf 1663051) (lf 1663051)) (node (lf 1777873) (lf 15838576673) (lf 1777873) (lf 1777873))) (node (node (lf 1140973577) (lf 3350935) (lf 882795694703280164) (lf 1140973577)) (node (lf 33538661720085) (lf 8043555121041219354652) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405532684431) (lf 9372026965513663807564) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722466349) (lf 127554154299496) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870386419851398) (lf 3482023) (lf 115462277578826) (lf 963870386419851398)) (node (lf 12685107357) (lf 7379535385880762466334) (lf 12685107357) (lf 12685107357)) (node (lf 48934106488855) (lf 1157555955245629448) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507191877809) (lf 7748515291257270468616) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8191075032088930599054) (lf 7895909104260166680592) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 9298239969427482083368) (lf 125907840344261) (lf 125907840344261)) (node (lf 138003407855771) (lf 1125988427595989014) (lf 138003407855771) (lf 138003407855771)) (node (lf 1144052860663316666) (lf 7748515294555805351950) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 110512261111941) (lf 3490065) (lf 7305649328194964455450) (lf 110512261111941)) (node (lf 130304812884133) (lf 7895981166252251250712) (lf 130304812884133) (lf 130304812884133)) (node (lf 8634004080183119200394) (lf 9371909859828724056118) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676933) (lf 945863684692525124) (lf 15906676933) (lf 15906676933))) (node (node (lf 29139004497941) (lf 3260743) (lf 8781695104366632828964) (lf 29139004497941)) (node (lf 1515703) (lf 7896044218846057807900) (lf 1515703) (lf 1515703)) (node (lf 5436416017) (lf 9372026969911710318676) (lf 5436416017) (lf 5436416017)) (node (lf 132507057627309) (lf 6051171642093026263048) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 50029859676187) (lf 3441021) (lf 15838642284) (lf 50029859676187)) (node (lf 12819325111) (lf 8855364983772758523934) (lf 12819325111) (lf 12819325111)) (node (lf 118211661586583) (lf 882794047180668942) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 1044909888126124040) (lf 7852433461) (lf 7852433461))) (node (node (lf 1315075283132653572) (lf 6715389541134645952528) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1468220762757857351) (lf 9150503889449974857772) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832853205) (lf 1062938033081122842) (lf 14832853205) (lf 14832853205)) (node (lf 139105067180253) (lf 8560235084195285319694) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 4630585349) (lf 17114718399) (lf 8560036929110215540756) (lf 4630585349)) (node (lf 100617059377319) (lf 9371765723749927010320) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 8043618181331607306286) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070935) (lf 11141390374) (lf 14967070935) (lf 14967070935))) (node (node (lf 1206988891270283268) (lf 3277083) (lf 891797396399898650) (lf 1206988891270283268)) (node (lf 1071961176731410574) (lf 9371927857734559154200) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1062970472097464516) (lf 9372026955618059157562) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1621357445551554600) (lf 1157555959406379078) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 954848893111279748) (lf 3359063) (lf 882796794214907942) (lf 954848893111279748)) (node (lf 12416639129) (lf 9150566931048665137180) (lf 12416639129) (lf 12416639129)) (node (lf 119860996235458) (lf 141302814277665) (lf 119860996235458) (lf 119860996235458)) (node (lf 132507192090831) (lf 84671522357256) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 981886983952629915) (lf 954873085252239432) (lf 8781713137456840015942) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 9150368779262130241576) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14564368537) (lf 747686058761961492) (lf 14564368537) (lf 14564368537)) (node (lf 66528306077753) (lf 90169483231246) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 8707773011286746021908) (lf 13355786375)) (node (lf 57727112224777) (lf 9372080975723843518480) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 8855401021365870575662) (lf 128107132035269) (lf 128107132035269)) (node (lf 1056849) (lf 17248583748) (lf 1056849) (lf 1056849))) (node (node (lf 96217938911371) (lf 3227943) (lf 9224119724561060380708) (lf 96217938911371)) (node (lf 11879686289) (lf 8855148809891132719132) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 9372026963314640552008) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150666052579047833768) (lf 1157562556744679498) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 100615985504407) (lf 3178861) (lf 127556503011396) (lf 100615985504407)) (node (lf 1126004373065261210) (lf 7379481342685233922078) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510330785989) (lf 1157532865501102088) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372026984762097385646) (lf 7748380183268449107976) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 52228882915351) (lf 9297843639466133225488) (lf 52228882915351) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 9371846801737359360040) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003542139091) (lf 1125988427461771284) (lf 138003542139091) (lf 138003542139091)) (node (lf 8523833435) (lf 9224119712466432475150) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 40134926082057) (lf 3326217) (lf 115458787917846) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 7600770210677578252312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181424653697099) (lf 9371927873127721943092) (lf 181424653697099) (lf 181424653697099)) (node (lf 1712289) (lf 17248927854) (lf 1712289) (lf 1712289))) (node (node (lf 5435957257) (lf 3473729) (lf 8560181053094384680996) (lf 5435957257)) (node (lf 11363716799950966136852) (lf 6862972507520915324956) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8781587041621250719886) (lf 8855419053356566134862) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1639371844329504812) (lf 1071986464491683948) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 84626873552489231146975240) (lf 3375481) (lf 13556940874) (lf 84626873552489231146975240)) (node (lf 16980091061) (lf 7896044219945569435678) (lf 16980091061) (lf 16980091061)) (node (lf 103366625961301253300994070) (lf 1157562552315494408) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445818464107210014896) (lf 8560181037701221892104) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1318945) (lf 6346391609265000529936) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 9372080988917983051816) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224371956933029675162) (lf 10335035418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 882783600075374606) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110512261243017) (lf 3227925) (lf 91269800181786) (lf 110512261243017)) (node (lf 129754989985965) (lf 8043564126041450856472) (lf 129754989985965) (lf 129754989985965)) (node (lf 59928551710789) (lf 9372062982216054931510) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 1062957275004371012) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182836931263069331460) (lf 3457353) (lf 1071946879053185060) (lf 10182836931263069331460)) (node (lf 12819292311) (lf 9297996768450533867548) (lf 12819292311) (lf 12819292311)) (node (lf 16174948559) (lf 9372026971011221946454) (lf 16174948559) (lf 16174948559)) (node (lf 139104127393965) (lf 7305550239107557474312) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1270064574955225115) (lf 3359103) (lf 16778215540) (lf 1270064574955225115)) (node (lf 12819292335) (lf 8043744273325080887326) (lf 12819292335) (lf 12819292335)) (node (lf 8191327264458147414166) (lf 909815644944941070) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329169461) (lf 81373390077966) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125905692598437) (lf 7822194185559232315408) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 9298086849239174463532) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832804045) (lf 1125988427864424474) (lf 14832804045) (lf 14832804045)) (node (lf 1153060609606779068) (lf 8781695092272004923406) (lf 1153060609606779068) (lf 1153060609606779068)))))) (node (node (node (node (node (lf 1106053) (lf 14093889002893577404510) (lf 1071934784425279502) (lf 1106053)) (node (lf 810742502202318980) (lf 6715398548333900709904) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127007083520135) (lf 9150666019036560490540) (lf 127007083520135) (lf 127007083520135)) (node (lf 16980353181) (lf 17248321572) (lf 16980353181) (lf 16980353181))) (node (node (lf 7379454317793767399558) (lf 3293463) (lf 127553684439066) (lf 7379454317793767399558)) (node (lf 34637770711055) (lf 9371846792941266337816) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 8043699252721969889338) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 1126007669787672644) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657349) (lf 3260747) (lf 115459861659686) (lf 86321931657349)) (node (lf 12819292327) (lf 7600977378459460927516) (lf 12819292327) (lf 12819292327)) (node (lf 16174948553) (lf 9298276025712291807322) (lf 16174948553) (lf 16174948553)) (node (lf 9298226494919463764140) (lf 8781289765007005958152) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 102815008792731) (lf 3539327) (lf 8560235113882099269700) (lf 102815008792731)) (node (lf 17114325151) (lf 9298239963929923944478) (lf 17114325151) (lf 17114325151)) (node (lf 8120901717) (lf 1157552657113350158) (lf 8120901717) (lf 8120901717)) (node (lf 17114652887) (lf 8781316789903305113614) (lf 17114652887) (lf 17114652887)))) (node (node (node (lf 4630683653) (lf 1056889) (lf 111060607123476) (lf 4630683653)) (node (lf 100617059360903) (lf 7600977371862391160848) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485877828) (lf 9371846805035894243374) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114587351) (lf 1157533967026012198) (lf 17114587351) (lf 17114587351))) (node (node (lf 25840603766799) (lf 3522845) (lf 1044919783730774042) (lf 25840603766799)) (node (lf 7583703087) (lf 6346391615862070296604) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534087) (lf 9150503904843137646664) (lf 52232104534087) (lf 52232104534087)) (node (lf 136904835899593) (lf 945866983227408458) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1237015) (lf 3318163) (lf 8781541983078813581350) (lf 1237015)) (node (lf 12416524441) (lf 9372080982320913285148) (lf 12416524441) (lf 12416524441)) (node (lf 46734814781461) (lf 725160912994074632) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773485263) (lf 6125057697579801018376) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 4093878299) (lf 1144050657881211000) (lf 945866980207509578) (lf 4093878299)) (node (lf 2105535) (lf 8855256902879259574312) (lf 2105535) (lf 2105535)) (node (lf 67626206978075) (lf 1157532866306408468) (lf 67626206978075) (lf 67626206978075)) (node (lf 113643749955257345633878072) (lf 8707601871202370748430) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 13355901063) (lf 3326211) (lf 7231817313704694988822) (lf 13355901063)) (node (lf 92919941079177) (lf 6862891440528599253016) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 9372026949020989390894) (lf 128107132035209) (lf 128107132035209)) (node (lf 1827025) (lf 17248632906) (lf 1827025) (lf 1827025))) (node (node (lf 6420178585566483398790) (lf 3457321) (lf 127554355527716) (lf 6420178585566483398790)) (node (lf 12550856885) (lf 6862945485923151052828) (lf 12550856885) (lf 12550856885)) (node (lf 131405532717255) (lf 9298086866831360507980) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846282987) (lf 115459526393938) (lf 16846282987) (lf 16846282987))) (node (node (lf 100615985488007) (lf 3285391) (lf 111063962566726) (lf 100615985488007)) (node (lf 4094074925) (lf 9297942726354516951070) (lf 4094074925) (lf 4094074925)) (node (lf 990910679573217476) (lf 945844441561317384) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 111225898279995991730552880) (lf 115457848393736) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 52228882882575) (lf 6420169578360718196752) (lf 52228882882575) (lf 52228882882575)) (node (lf 1613893) (lf 9150512894450206359592) (lf 1613893) (lf 1613893)) (node (lf 138003676356819) (lf 17248206870) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067032763) (lf 127552879132686) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 92918464454791) (lf 3211535) (lf 137449020801046) (lf 92918464454791)) (node (lf 8560118009301034107016) (lf 9297870665461944008728) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 113813212455051) (lf 9372080995515052818484) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925351) (lf 16778215457) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559497) (lf 3195205) (lf 8560199067492894195748) (lf 114910844559497)) (node (lf 12685058197) (lf 6863008536317934354460) (lf 12685058197) (lf 12685058197)) (node (lf 5436465225) (lf 9372026966613175435342) (lf 5436465225) (lf 5436465225)) (node (lf 139104127639725) (lf 1157562559026380908) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101715094446217) (lf 3506553) (lf 14093811794) (lf 101715094446217)) (node (lf 4228341791) (lf 9371783745845017919518) (lf 4228341791) (lf 4228341791)) (node (lf 119311441748119) (lf 1157509776159227918) (lf 119311441748119) (lf 119311441748119)) (node (lf 958547) (lf 909801899304763400) (lf 958547) (lf 958547))) (node (node (lf 1319071) (lf 9297870661063897497616) (lf 1319071) (lf 1319071)) (node (lf 7822338331541218279556) (lf 7527109346167288709164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241869853) (lf 1157533966220705818) (lf 6241869853) (lf 6241869853)) (node (lf 68727732019261) (lf 8707754993589701623822) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 1597575) (lf 14093889002892771967038) (lf 84672327663636) (lf 1597575)) (node (lf 1026919682631049348) (lf 7895990169053459496976) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466157489772093634) (lf 9372080991117006307372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6376087583) (lf 909817295487451172) (lf 6376087583) (lf 6376087583))) (node (node (lf 13624369291) (lf 3424537) (lf 137449289236506) (lf 13624369291)) (node (lf 97318524477583) (lf 9371873814539030609944) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871749) (lf 8043744288718243676218) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 945864784204152902) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235077) (lf 3359055) (lf 11141021734) (lf 117108257235077)) (node (lf 3825639449) (lf 9371864809538799108124) (lf 3825639449) (lf 3825639449)) (node (lf 50033618231379) (lf 9372063014101892137072) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826572574767) (lf 7231790284410349322248) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120409073885339) (lf 900827138327379996) (lf 8781713136357328388164) (lf 120409073885339)) (node (lf 1056831) (lf 7527046293573482151976) (lf 1056831) (lf 1056831)) (node (lf 8120901657) (lf 1157555955648282638) (lf 8120901657) (lf 8120901657)) (node (lf 139654621610198) (lf 9224047654872394416142) (lf 139654621610198) (lf 139654621610198)))) (node (node (node (lf 13221568645) (lf 2105593) (lf 130851816718356) (lf 13221568645)) (node (lf 1035927981531652230) (lf 9371864802941729341456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 9371864819434403758126) (lf 119310502125765) (lf 119310502125765)) (node (lf 778333) (lf 1157552658723962918) (lf 778333) (lf 778333))) (node (node (lf 1216014782356914191) (lf 3178789) (lf 91270471270436) (lf 1216014782356914191)) (node (lf 3288670225) (lf 6862900449926877265948) (lf 3288670225) (lf 3288670225)) (node (lf 61028197556239) (lf 9150512912042392404040) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905372803241) (lf 1062960573539254346) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 47832447049751) (lf 3473761) (lf 8560235097389424853030) (lf 47832447049751)) (node (lf 67624059232283) (lf 8043537107742221467678) (lf 67624059232283) (lf 67624059232283)) (node (lf 64327672045589) (lf 1157509775756574728) (lf 64327672045589) (lf 64327672045589)) (node (lf 140203773452463) (lf 7453223270889304653832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 990879889489084564) (lf 6198790635077291409424) (lf 1062960570519355466) (lf 990879889489084564)) (node (lf 2105533) (lf 8043618178033072422952) (lf 2105533) (lf 2105533)) (node (lf 67626341195803) (lf 945844442366623764) (lf 67626341195803) (lf 67626341195803)) (node (lf 2056315) (lf 7305658328797149446158) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 738672810045767702) (lf 13745036271621)) (node (lf 128104447402121) (lf 8855139800492854706200) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 7527172400960118521908) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1810641) (lf 17248698450) (lf 1810641) (lf 1810641))) (node (node (lf 7600842271574581174406) (lf 3424565) (lf 137449960325156) (lf 7600842271574581174406)) (node (lf 1523894) (lf 7379472334386467536924) (lf 1523894) (lf 1523894)) (node (lf 131405532717199) (lf 9298140910026889052236) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 1157554862176436328) (lf 1941613) (lf 1941613))) (node (node (lf 963857191877664902) (lf 3408241) (lf 130855172161606) (lf 963857191877664902)) (node (lf 8389107741) (lf 6863008537417445982238) (lf 8389107741) (lf 8389107741)) (node (lf 990909030104334484) (lf 1062938031873163272) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192107185) (lf 9127755784) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86441664369572614550765582) (lf 7526974222785304559632) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463588810756) (lf 8855401018067335692328) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 138003676356763) (lf 1157555956185153558) (lf 138003676356763) (lf 138003676356763)) (node (lf 138004481663163) (lf 137448483930126) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 110512261111943) (lf 3408145) (lf 8781695096670051434518) (lf 110512261111943)) (node (lf 59927477723173) (lf 8043537104443686584344) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410416439435) (lf 9371846809433940754486) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906709733) (lf 1157533969039278148) (lf 15906709733) (lf 15906709733))) (node (node (lf 936845490254913672) (lf 3162439) (lf 9224281854147646013476) (lf 936845490254913672)) (node (lf 1396149973103861782) (lf 7527109337371195686940) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 7583965261) (lf 9371927890719907987540) (lf 7583965261) (lf 7583965261)) (node (lf 132507057823917) (lf 137449758998644) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7969822190145161560200) (lf 3375485) (lf 15570206824) (lf 7969822190145161560200)) (node (lf 4228243487) (lf 7600977379558972555294) (lf 4228243487) (lf 4228243487)) (node (lf 14967038163) (lf 9529729038) (lf 14967038163) (lf 14967038163)) (node (lf 8121131061) (lf 945830696323792904) (lf 8121131061) (lf 8121131061))) (node (node (lf 1351717) (lf 7527028265980833103888) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7822338316140471222316) (lf 1630279) (lf 1630279)) (node (lf 8389369933) (lf 1157540563290570778) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658288700) (lf 8707773007988211138574) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 73733) (lf 140204578824415) (lf 91269397528596) (lf 73733)) (node (lf 161631296618535) (lf 9371756716550672252944) (lf 161631296618535) (lf 161631296618535)) (node (lf 8486466157489704943750) (lf 7600878309163263246382) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523604047) (lf 1157554857613033508) (lf 8523604047) (lf 8523604047))) (node (node (lf 5167751185) (lf 3162395) (lf 9224254827052323602458) (lf 5167751185)) (node (lf 855780697969049742) (lf 9298122867041077215256) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 990906280989769924) (lf 9371927876426256826426) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129453998121) (lf 1062958374515998790) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117110136348821) (lf 3391829) (lf 7748515307749944885286) (lf 117110136348821)) (node (lf 8120639513) (lf 9371900838335818137628) (lf 8120639513) (lf 8120639513)) (node (lf 120410953392339) (lf 88520216551438) (lf 120410953392339) (lf 120410953392339)) (node (lf 1648379043718479918) (lf 7453160220494521352200) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 120409073868939) (lf 927848737299611694) (lf 909835984165224518) (lf 120409073868939)) (node (lf 466993) (lf 7895990182247599030312) (lf 466993) (lf 466993)) (node (lf 14564384921) (lf 1157507577538592788) (lf 14564384921) (lf 14564384921)) (node (lf 139653413519542) (lf 7231817309306648477710) (lf 139653413519542) (lf 139653413519542)))) (node (node (node (lf 9597689991) (lf 3195139) (lf 7453376399873705295892) (lf 9597689991)) (node (lf 22542605918217) (lf 8043744265628499492880) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 9150512897748741242926) (lf 128107668906183) (lf 128107668906183)) (node (lf 761937) (lf 1125991177113255974) (lf 761937) (lf 761937))) (node (node (lf 113809185431687) (lf 3326245) (lf 7748380198661611896868) (lf 113809185431687)) (node (lf 11879702697) (lf 7822131141761518780444) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929432590) (lf 9371900862525073948744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579048063144) (lf 111061479882826) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1252047979033067543) (lf 3178857) (lf 108864805060676) (lf 1252047979033067543)) (node (lf 12819325083) (lf 8043555122140730982430) (lf 12819325083) (lf 12819325083)) (node (lf 102762974726248130400518164) (lf 10805641224) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9372026984762366017710) (lf 91268592222216) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302559) (lf 7895891089861657165840) (lf 1062977063193772136) (lf 1302559)) (node (lf 1450145) (lf 7600959370658021179432) (lf 1450145) (lf 1450145)) (node (lf 67626072629275) (lf 1062938032678469652) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615707) (lf 8707610878401625505806) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 22541666230281) (lf 3178761) (lf 107762206408726) (lf 22541666230281)) (node (lf 128105521160357) (lf 6346391613663047041048) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033081294923) (lf 8855364995867386429492) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105561) (lf 15839010924) (lf 2105561) (lf 2105561))) (node (node (lf 3288473615) (lf 3375425) (lf 9224254832549881741348) (lf 3288473615)) (node (lf 64325524299813) (lf 9297933718055750565916) (lf 64325524299813) (lf 64325524299813)) (node (lf 131406606491791) (lf 9298276018015710412876) (lf 131406606491791) (lf 131406606491791)) (node (lf 68726792233005) (lf 141302814376040) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1253401) (lf 3506545) (lf 127556905664586) (lf 1253401)) (node (lf 16980091067) (lf 7527109338470707314718) (lf 16980091067) (lf 16980091067)) (node (lf 52232641470535) (lf 88519813791752) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507057856689) (lf 9224254817156718952456) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8191210140627843104918) (lf 8043483056850111528976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342661) (lf 9372026945722454507560) (lf 112713432342661) (lf 112713432342661)) (node (lf 138003407790235) (lf 738678859909857306) (lf 138003407790235) (lf 138003407790235)) (node (lf 9372081034554964132026) (lf 8560172033800502018062) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 92919001391241) (lf 3522833) (lf 7748371185964799000602) (lf 92919001391241)) (node (lf 103365905588388) (lf 8043555118842196099096) (lf 103365905588388) (lf 103365905588388)) (node (lf 8634058123378647646346) (lf 9371927874227233570870) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676901) (lf 1157540566109143108) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190542357) (lf 3293511) (lf 1044925281288912932) (lf 46731190542357)) (node (lf 12416639143) (lf 8043618171436002656284) (lf 12416639143) (lf 12416639143)) (node (lf 7583965201) (lf 9372062998708729348180) (lf 7583965201) (lf 7583965201)) (node (lf 139104127590605) (lf 6124958618387998687240) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 50031738724379) (lf 3473789) (lf 137454792163436) (lf 50031738724379)) (node (lf 12819325103) (lf 9298086841542593069086) (lf 12819325103) (lf 12819325103)) (node (lf 14430134423) (lf 1157532865903755278) (lf 14430134423) (lf 14430134423)) (node (lf 68727597867093) (lf 9224416946743304585224) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1315079681179164676) (lf 7379472327789397770256) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 179225630408775) (lf 9298077842039919706156) (lf 179225630408775) (lf 179225630408775)) (node (lf 14832853197) (lf 1157555956453589018) (lf 14832853197) (lf 14832853197)) (node (lf 139105067180221) (lf 8707809036785230168078) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 172037) (lf 9445881521099197104318) (lf 8781397857995132813332) (lf 172037)) (node (lf 96218610196615) (lf 8043618164838932889616) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 7600959373956556062766) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967070927) (lf 17248337958) (lf 14967070927) (lf 14967070927))) (node (node (lf 1207006483456327684) (lf 3375389) (lf 945840591928442906) (lf 1207006483456327684)) (node (lf 8781505959783715618958) (lf 9372026936926361485336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472298815684) (lf 9372062984415078187066) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1621361843598065704) (lf 108862456627270) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 954862087519273109) (lf 3424599) (lf 9224254833649393369126) (lf 954862087519273109)) (node (lf 16711622839) (lf 9298140883638609985564) (lf 16711622839) (lf 16711622839)) (node (lf 119861130453186) (lf 17247928353) (lf 119861130453186) (lf 119861130453186)) (node (lf 132507192090799) (lf 7231817306008113594376) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 981886983818403978) (lf 963880284506996808) (lf 1071965570750857286) (lf 981886983818403978)) (node (lf 1564861) (lf 9297942731852075089960) (lf 1564861) (lf 1564861)) (node (lf 16711885001) (lf 1157516373631746068) (lf 16711885001) (lf 16711885001)) (node (lf 66528305946681) (lf 7231862345302922264590) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 10134610055) (lf 3260675) (lf 909808496374530068) (lf 10134610055)) (node (lf 89464347826477860678582280) (lf 5829873772398985314328) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455598217) (lf 9150548926545760272430) (lf 114912455598217) (lf 114912455598217)) (node (lf 663585) (lf 13288874054) (lf 663585) (lf 663585))) (node (node (lf 113810124955787) (lf 3309863) (lf 107763145932836) (lf 113810124955787)) (node (lf 16174686381) (lf 9150296715071022415900) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967751) (lf 9372062992111659581512) (lf 131405666967751) (lf 131405666967751)) (node (lf 9150666052578913616040) (lf 1044950573076250706) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 118208171548823) (lf 3244397) (lf 129755526299716) (lf 118208171548823)) (node (lf 4094124085) (lf 7600842271570151194654) (lf 4094124085) (lf 4094124085)) (node (lf 121510330785941) (lf 891801246032773128) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372022478413690945710) (lf 8560036922513145774088) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 34636696870927) (lf 9371630615761105649680) (lf 34636696870927) (lf 34636696870927)) (node (lf 1614019) (lf 8855355982071061905448) (lf 1614019) (lf 1614019)) (node (lf 121510733439131) (lf 1157515274254319638) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523833403) (lf 107761669537806) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 9740205143287027277828) (lf 3178765) (lf 127553416003606) (lf 9740205143287027277828)) (node (lf 8560118009301034123428) (lf 7822131139562495524888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 181425459003467) (lf 9150666023434607001652) (lf 181425459003467) (lf 181425459003467)) (node (lf 9445732885817342951584) (lf 950305) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 44533509398537) (lf 3506497) (lf 8707755005684329529380) (lf 44533509398537)) (node (lf 93091568025198314593222676) (lf 7527055294175667142684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781650092566125297806) (lf 9150566958536455831630) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1639378441399271468) (lf 1157555961956515948) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 84628054252200188107210772) (lf 3408249) (lf 137452510462026) (lf 84628054252200188107210772)) (node (lf 16980091053) (lf 8043618172535514284062) (lf 16980091053) (lf 16980091053)) (node (lf 12617996333166656897046) (lf 725160913396727822) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 9445818464107209818288) (lf 891787500795248648) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 270367) (lf 6862900443329807499280) (lf 270367) (lf 270367)) (node (lf 125908377247941) (lf 6715398563727063498796) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224371956933029609626) (lf 10805788698) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 9224254820455253835790) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 6198790635083801870468) (lf 3277077) (lf 107762474844186) (lf 6198790635083801870468)) (node (lf 129754989961380) (lf 7896017195049270280216) (lf 129754989961380) (lf 129754989961380)) (node (lf 5167996997) (lf 9372080996614564446262) (lf 5167996997) (lf 5167996997)) (node (lf 1908967) (lf 1157554859760517188) (lf 1908967) (lf 1908967))) (node (node (lf 10182981046451145187332) (lf 3490121) (lf 9224443983734231646244) (lf 10182981046451145187332)) (node (lf 1564855) (lf 9371783744745506291740) (lf 1564855) (lf 1564855)) (node (lf 14027448465) (lf 9372062999808240975958) (lf 14027448465) (lf 14027448465)) (node (lf 9298240007368016167116) (lf 7453124191697502322696) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10404369013426501156891) (lf 3383707) (lf 8781541999571487998020) (lf 10404369013426501156891)) (node (lf 12819292319) (lf 8855419026968287068190) (lf 12819292319) (lf 12819292319)) (node (lf 5973401685) (lf 1157536164438687758) (lf 5973401685) (lf 5973401685)) (node (lf 17114800359) (lf 7231790287708884205582) (lf 17114800359) (lf 17114800359))) (node (node (lf 99517145063557) (lf 7895981161854204739600) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007486189767) (lf 8855392013067104190508) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980353237) (lf 1157562553523453978) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513899808129212) (lf 1044913186661007374) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 1138821) (lf 14093889002893577404478) (lf 9224443971639603740686) (lf 1138821)) (node (lf 1026919682631073957) (lf 7379481334988652527632) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127008023109831) (lf 9372026947921477763116) (lf 127008023109831) (lf 127008023109831)) (node (lf 6376087639) (lf 882795697723179044) (lf 6376087639) (lf 6376087639))) (node (node (lf 7379454317793767399556) (lf 3326231) (lf 129752707727386) (lf 7379454317793767399556)) (node (lf 61027123585063) (lf 9298077831044803428376) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912724082885) (lf 8043708259921224646714) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911015) (lf 1157562556342026308) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339658901) (lf 3293515) (lf 127554489745446) (lf 99516339658901)) (node (lf 12282290327) (lf 7822338307344378200092) (lf 12282290327) (lf 12282290327)) (node (lf 14027399313) (lf 9372063002007264231514) (lf 14027399313) (lf 14027399313)) (node (lf 9298240007367613317292) (lf 639585921662042120) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120407194837147) (lf 900827137522073616) (lf 945863681672626244) (lf 120407194837147)) (node (lf 516157) (lf 9372026940224896368670) (lf 516157) (lf 516157)) (node (lf 5973385241) (lf 1062938032275816462) (lf 5973385241) (lf 5973385241)) (node (lf 17114652855) (lf 5682272792713718054926) (lf 17114652855) (lf 17114652855)))) (node (node (node (lf 4630814725) (lf 1056881) (lf 115458653700116) (lf 4630814725)) (node (lf 1035927981531660455) (lf 7822338300747308433424) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 99135754527527676485877768) (lf 7600977388355065577518) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14967038111) (lf 1157536166049300518) (lf 14967038111) (lf 14967038111))) (node (node (lf 43432789811215) (lf 3359007) (lf 8781713113267584204826) (lf 43432789811215)) (node (lf 3288703017) (lf 6420178592157042720796) (lf 3288703017) (lf 3288703017)) (node (lf 61028197556295) (lf 9298077857433082495048) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899561) (lf 1157540566511796298) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 30238650343447) (lf 3375457) (lf 8560199068592405823526) (lf 30238650343447)) (node (lf 16711622825) (lf 6346436652957855711262) (lf 16711622825) (lf 16711622825)) (node (lf 64327135158293) (lf 1157506477221642248) (lf 64327135158293) (lf 64327135158293)) (node (lf 140203773485231) (lf 90169080578056) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6241361947) (lf 1144052856904466556) (lf 8707908148962381332554) (lf 6241361947)) (node (lf 1548473) (lf 9150404808059149271080) (lf 1548473) (lf 1548473)) (node (lf 67626341195859) (lf 891801246838079508) (lf 67626341195859) (lf 67626341195859)) (node (lf 16712016089) (lf 738668411999256590) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 90170020102166) (lf 13356032135)) (node (lf 128104447402149) (lf 7526974227183351070744) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 9372062977818008420398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105567) (lf 14093533217) (lf 2105567) (lf 2105567))) (node (node (lf 7600770206283894702214) (lf 3506473) (lf 129753378816036) (lf 7600770206283894702214)) (node (lf 12483739828) (lf 7379454319987958022172) (lf 12483739828) (lf 12483739828)) (node (lf 113813078204559) (lf 8855392030659290234956) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943819) (lf 141301337981010) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532423) (lf 3309935) (lf 115462009143366) (lf 118208171532423)) (node (lf 8389107765) (lf 9371729702649489375262) (lf 8389107765) (lf 8389107765)) (node (lf 8117540287063797563540) (lf 1157540562082611208) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111225898279994892218925104) (lf 127552476479496) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 86440483642843358226989070) (lf 6715317483540607893520) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 46734412161093) (lf 9371873823335123632168) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245066907) (lf 1157533965952270358) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578791643) (lf 129751902421006) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 110510650499207) (lf 3244303) (lf 7453367393773962166294) (lf 110510650499207)) (node (lf 1417261) (lf 6346436649659320827928) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 8043618185729653817398) (lf 129207314784459) (lf 129207314784459)) (node (lf 1892547) (lf 16778535034) (lf 1892547) (lf 1892547))) (node (node (lf 936836693155233928) (lf 3227973) (lf 8707773020082839044132) (lf 936836693155233928)) (node (lf 12148056213) (lf 8043600157037493141532) (lf 12148056213) (lf 12148056213)) (node (lf 7583965263) (lf 9372062995410194464846) (lf 7583965263) (lf 7583965263)) (node (lf 130307900154029) (lf 141303217029230) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6789122479188201341064) (lf 3539321) (lf 137453047332946) (lf 6789122479188201341064)) (node (lf 8523341883) (lf 7527172388865490616350) (lf 8523341883) (lf 8523341883)) (node (lf 14564384967) (lf 738678859104550926) (lf 14564384967) (lf 14564384967)) (node (lf 1007699) (lf 9224281838754483224584) (lf 1007699) (lf 1007699))) (node (node (lf 1319069) (lf 6346436645261274316816) (lf 1319069) (lf 1319069)) (node (lf 8412634141899923931268) (lf 8043618180232095678508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241820749) (lf 909815645750247450) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366109) (lf 891790799330131982) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1597579) (lf 17114816751) (lf 90169885884436) (lf 1597579)) (node (lf 1368103) (lf 8043564121643404345360) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 7600869301964008489006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6376054863) (lf 945846092506480676) (lf 6376054863) (lf 6376054863))) (node (node (lf 111061010333835) (lf 3473689) (lf 7305793443383040573466) (lf 111061010333835)) (node (lf 131403519221927) (lf 9371900836136794882072) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629963) (lf 8855419042361449857082) (lf 130306960629963) (lf 130306960629963)) (node (lf 1908841) (lf 1157540566243360838) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 3457359) (lf 137450094542886) (lf 117110136316053)) (node (lf 8120639541) (lf 8043708243428550230044) (lf 8120639541) (lf 8120639541)) (node (lf 6107603027) (lf 9372081028500401651824) (lf 6107603027) (lf 6107603027)) (node (lf 62129856700463) (lf 7748299118475156291592) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 102815008776331) (lf 981891931620196380) (lf 1126007667170377796) (lf 102815008776331)) (node (lf 499769) (lf 8855211866882985787432) (lf 499769) (lf 499769)) (node (lf 14564384981) (lf 88520216444942) (lf 14564384981) (lf 14564384981)) (node (lf 139654621610166) (lf 6051225688587089690638) (lf 139654621610166) (lf 139654621610166)))) (node (node (node (lf 11074183301) (lf 2105585) (lf 9933062164) (lf 11074183301)) (node (lf 1384489) (lf 8043708236831480463376) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 7896134300734210031662) (lf 128106595147973) (lf 128106595147973)) (node (lf 778329) (lf 1157554857747251238) (lf 778329) (lf 778329))) (node (node (lf 1216014783430656015) (lf 3195173) (lf 7231871364596804927524) (lf 1216014783430656015)) (node (lf 7583703081) (lf 7379409283991684235292) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330887) (lf 9371873840927309676616) (lf 61029271330887) (lf 61029271330887)) (node (lf 132506789159081) (lf 1157554860163170378) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1252030385236410391) (lf 3490145) (lf 8781596026274342125606) (lf 1252030385236410391)) (node (lf 67624193450011) (lf 6715389548831227346974) (lf 67624193450011) (lf 67624193450011)) (node (lf 64327135043605) (lf 738678858701897736) (lf 64327135043605) (lf 64327135043605)) (node (lf 131407143362735) (lf 8781388844198808289288) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 8117414157133615939732) (lf 6346364587667236257808) (lf 9224444004624952574026) (lf 8117414157133615939732)) (node (lf 1515697) (lf 8855274917277769089064) (lf 1515697) (lf 1515697)) (node (lf 67626072694859) (lf 1157540562887917588) (lf 67626072694859) (lf 67626072694859)) (node (lf 8523849851) (lf 7453232281387094294542) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 40133315338245) (lf 3514795) (lf 9224110709665224228886) (lf 40133315338245)) (node (lf 97318121808009) (lf 9150287705672744402968) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 9371846808334429126708) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2105565) (lf 15570575464) (lf 2105565) (lf 2105565))) (node (node (lf 7600842271574514024582) (lf 3473717) (lf 7453367401470543560740) (lf 7600842271574514024582)) (node (lf 1482805) (lf 7600833263271384809500) (lf 1482805) (lf 1482805)) (node (lf 131406606491847) (lf 9150666036628746534988) (lf 131406606491847) (lf 131406606491847)) (node (lf 68727060930637) (lf 1071984265468428392) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963870386419859607) (lf 3441009) (lf 13288505414) (lf 963870386419859607)) (node (lf 12685107381) (lf 7379517371482252951582) (lf 12685107381) (lf 12685107381)) (node (lf 990910679573102740) (lf 1157554855733985288) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507192074449) (lf 137448081276936) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87421577519247) (lf 7600761199080276983824) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459212463857246212) (lf 8855419032465845207080) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 138003407855819) (lf 88520753315862) (lf 138003407855819) (lf 138003407855819)) (node (lf 1144052860663447770) (lf 7305793436785970806798) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 84122371432581) (lf 3440913) (lf 90170288537626) (lf 84122371432581)) (node (lf 7315234853) (lf 6420241640352802766872) (lf 7315234853) (lf 7315234853)) (node (lf 8634058124478226456770) (lf 9371864823832450269238) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15638241477) (lf 909834887673495620) (lf 15638241477) (lf 15638241477))) (node (node (lf 1220629) (lf 3211591) (lf 945846089486581796) (lf 1220629)) (node (lf 12416639143) (lf 7600896313666168111132) (lf 12416639143) (lf 12416639143)) (node (lf 5436448785) (lf 9150666041026793046100) (lf 5436448785) (lf 5436448785)) (node (lf 139104396091597) (lf 141304022384756) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1269787) (lf 3391869) (lf 137454523727976) (lf 1269787)) (node (lf 8523341871) (lf 8043699237328807100446) (lf 8523341871) (lf 8523341871)) (node (lf 122609976631447) (lf 10805690382) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566549) (lf 9224317867551502254088) (lf 8389566549) (lf 8389566549))) (node (node (lf 29140078370853) (lf 8043537100045640073232) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 8043699245025388494892) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241755165) (lf 1044923634571608090) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672121417788) (lf 909805197839646734) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1409359877) (lf 140204578824383) (lf 7231871355800711905300) (lf 1409359877)) (node (lf 161631833489447) (lf 7379517363785671557136) (lf 161631833489447) (lf 161631833489447)) (node (lf 1646665) (lf 9371765740242601426990) (lf 1646665) (lf 1646665)) (node (lf 6375989279) (lf 90170758955044) (lf 6375989279) (lf 6375989279))) (node (node (lf 5167620101) (lf 3195163) (lf 8560181047596826542106) (lf 5167620101)) (node (lf 1071961176731410598) (lf 9371909843336049639448) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1062963875027697860) (lf 9150666026733141884986) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66527500509225) (lf 1157554859894734918) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136283269) (lf 3424597) (lf 8560172046994641551398) (lf 117110136283269)) (node (lf 12416639157) (lf 8043744272225569259548) (lf 12416639157) (lf 12416639157)) (node (lf 981902380739748034) (lf 88521021857818) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1648386740299874350) (lf 675614718681071624) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 837756402579759242) (lf 1144021519950659638) (lf 1044943972986585158) (lf 837756402579759242)) (node (lf 401441) (lf 8043564134837543878696) (lf 401441) (lf 401441)) (node (lf 14564368585) (lf 725164212334313492) (lf 14564368585) (lf 14564368585)) (node (lf 2039929) (lf 7748326143371455447054) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 8781541973183208931348) (lf 10134560903)) (node (lf 57727112241189) (lf 9372026932528314974224) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 9298086850338686091310) (lf 119310502125705) (lf 119310502125705)) (node (lf 729169) (lf 13153894433) (lf 729169) (lf 729169))) (node (node (lf 96217938927759) (lf 3162407) (lf 8560036937906308562980) (lf 96217938927759)) (node (lf 16174686383) (lf 7895918118056491204636) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 8855401035659521736776) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855486620552901755048) (lf 141300801110090) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1252047979033116695) (lf 3309929) (lf 111063828348996) (lf 1252047979033116695)) (node (lf 16845889723) (lf 6715398556030482104350) (lf 16845889723) (lf 16845889723)) (node (lf 119311307530437) (lf 17248092168) (lf 119311307530437) (lf 119311307530437)) (node (lf 8855513644349823500462) (lf 7231871349203642138632) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 17044242358287) (lf 8043465042451602014224) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105521) (lf 7822320299542938452008) (lf 2105521) (lf 2105521)) (node (lf 104575551798932480008470554) (lf 88520619098132) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 8781397854696597929998) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 40133852274697) (lf 3211529) (lf 108861718052886) (lf 40133852274697)) (node (lf 128104447385737) (lf 6641539518842936737816) (lf 128104447385737) (lf 128104447385737)) (node (lf 1486237360290627659) (lf 9371873829932193398836) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1777825) (lf 17248911468) (lf 1777825) (lf 1777825))) (node (node (lf 5435957263) (lf 3408193) (lf 7453376408669798318116) (lf 5435957263)) (node (lf 64324987297813) (lf 9371720694350722990108) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125297862) (lf 9372062994310682837068) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639378441600868428) (lf 1126027460996972648) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 13745439023113) (lf 3539313) (lf 129755928952906) (lf 13745439023113)) (node (lf 12685058221) (lf 7600896314765679738910) (lf 12685058221) (lf 12685058221)) (node (lf 47834326425623) (lf 141296371925000) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507057660081) (lf 7453376393276635529224) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8191210140627843104910) (lf 9371648630159615164432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 9298275998224501112872) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224371956933029675210) (lf 747686059164614682) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1135045110511911098) (lf 8707745986390446866446) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 110511187435657) (lf 3178773) (lf 738675009069023258) (lf 110511187435657)) (node (lf 1062952877965025444) (lf 7379481339386699038744) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8634058124478159274122) (lf 9150666024534118629430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15369543845) (lf 1044942876494856260) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801155093) (lf 3342663) (lf 9224416962136467374116) (lf 46732801155093)) (node (lf 12416639127) (lf 8855274910680699322396) (lf 12416639127) (lf 12416639127)) (node (lf 14027448525) (lf 9372081013107238862932) (lf 14027448525) (lf 14027448525)) (node (lf 139104127590573) (lf 78074452492296) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 50031738740763) (lf 3506557) (lf 15972860014) (lf 50031738740763)) (node (lf 12819325087) (lf 9371873817837565493278) (lf 12819325087) (lf 12819325087)) (node (lf 14967038151) (lf 891801246435426318) (lf 14967038151) (lf 14967038151)) (node (lf 68727597867061) (lf 1125974681821544456) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1315079681447600132) (lf 7527046280379342618640) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 179226167279687) (lf 9371864818334892130348) (lf 179226167279687) (lf 179226167279687)) (node (lf 16980353243) (lf 88521021751322) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606910172) (lf 8781596013080202592270) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 303109) (lf 2105473) (lf 747678909788897300) (lf 303109)) (node (lf 127005338443943) (lf 7527172381168909221904) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 7896107279136445759534) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114587355) (lf 882796797234806822) (lf 17114587355) (lf 17114587355))) (node (node (lf 1207006484530069508) (lf 3391773) (lf 9224317877447106904090) (lf 1207006484530069508)) (node (lf 1071961176664227982) (lf 9372062965723380514840) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695823) (lf 7600977402648716738632) (lf 1695823) (lf 1695823)) (node (lf 132506789404841) (lf 141300532674630) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 954862087250813060) (lf 3539287) (lf 7453376409769309945894) (lf 954862087250813060)) (node (lf 12416622761) (lf 9371927859933582409756) (lf 12416622761) (lf 12416622761)) (node (lf 1744981) (lf 137449759055994) (lf 1744981) (lf 1744981)) (node (lf 140203907735759) (lf 7305604282303086018568) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 981886983952621706) (lf 1144024269602144328) (lf 8560235117180634153034) (lf 981886983952621706)) (node (lf 1564857) (lf 9371729708147047514152) (lf 1564857) (lf 1564857)) (node (lf 14564270233) (lf 9932382228) (lf 14564270233) (lf 14564270233)) (node (lf 13872528070710125199416) (lf 7305649321597894688782) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 8781596016378737475604) (lf 11208351879)) (node (lf 89464347826477860678565896) (lf 6198808653873847435288) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906181) (lf 9371909855430677545006) (lf 128107668906181) (lf 128107668906181)) (node (lf 106390194915959185433296928) (lf 17248600134) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113811198697611) (lf 3326247) (lf 108862657576996) (lf 113811198697611)) (node (lf 11879653521) (lf 9297870667660967264284) (lf 11879653521) (lf 11879653521)) (node (lf 114912858267791) (lf 9372081006510169096264) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040960235) (lf 1157552661676752978) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834823) (lf 3309933) (lf 130855037943876) (lf 100615582834823)) (node (lf 4094124077) (lf 7895990176750040891422) (lf 4094124077) (lf 4094124077)) (node (lf 117112149942421) (lf 1157533965012746248) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974385) (lf 107761266884616) (lf 1974385) (lf 1974385))) (node (node (lf 52228882915343) (lf 5829873768000938803216) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 9298077839840896450600) (lf 1630403) (lf 1630403)) (node (lf 138003542139083) (lf 1157516373765963798) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243499579) (lf 108861181181966) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 9740205152083120300036) (lf 3244301) (lf 129752439291926) (lf 9740205152083120300036)) (node (lf 8560081976655523119240) (lf 7895918115857467949080) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 181425459019851) (lf 9298239976024551850036) (lf 181425459019851) (lf 181425459019851)) (node (lf 1892581) (lf 1319028) (lf 1892581) (lf 1892581))) (node (node (lf 82209907429036952849072136) (lf 3522881) (lf 8781541981979301953572) (lf 82209907429036952849072136)) (node (lf 12416622757) (lf 7600842270470639566876) (lf 12416622757) (lf 12416622757)) (node (lf 8781650092566125265038) (lf 9371927887421373104206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873101) (lf 129753177555052) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84628054252200188107210760) (lf 3424633) (lf 127557442535506) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 8855274911780210950174) (lf 16980091037) (lf 16980091037)) (node (lf 12617996333166656798742) (lf 1157506477624295438) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 9445818464106941382832) (lf 9224263824355973709832) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 270365) (lf 7379409277394614468624) (lf 270365) (lf 270365)) (node (lf 117111747289221) (lf 7527055302971760164908) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241869909) (lf 17248239642) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084829) (lf 7453376396575170412558) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 7379382255801213173892) (lf 3326229) (lf 108861986488346) (lf 7379382255801213173892)) (node (lf 1062952877965025444) (lf 9371765728147973521432) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7315497035) (lf 7527172404258653405242) (lf 7315497035) (lf 7315497035)) (node (lf 15638257863) (lf 1157555959272161348) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182981059645553180693) (lf 3162443) (lf 107763280150566) (lf 10182981059645553180693)) (node (lf 12282290327) (lf 7600959364060951412764) (lf 12282290327) (lf 12282290327)) (node (lf 14027432137) (lf 9372081014206750490710) (lf 14027432137) (lf 14027432137)) (node (lf 9298240007368016167084) (lf 7748272096877392019464) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1270064576834273307) (lf 3441023) (lf 7748542345840383574084) (lf 1270064576834273307)) (node (lf 17114325175) (lf 9150566932148176764958) (lf 17114325175) (lf 17114325175)) (node (lf 8120901719) (lf 945844441963970574) (lf 8120901719) (lf 8120901719)) (node (lf 17114800343) (lf 7305577264003856629774) (lf 17114800343) (lf 17114800343))) (node (node (lf 125906229469349) (lf 9150359758868735950864) (lf 125906229469349) (lf 125906229469349)) (node (lf 113812943986823) (lf 8043744281021662281772) (lf 113812943986823) (lf 113812943986823)) (node (lf 14832803997) (lf 747687708901818404) (lf 14832803997) (lf 14832803997)) (node (lf 1153060608667254972) (lf 8781713106670514438158) (lf 1153060608667254972) (lf 1153060608667254972)))))) (node (node (node (node (node (lf 1597573) (lf 14093889002893577273406) (lf 82473304375316) (lf 1597573)) (node (lf 1026915284316102788) (lf 7527055287578597376016) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118211393151111) (lf 9298276000423524368428) (lf 118211393151111) (lf 118211393151111)) (node (lf 6376087631) (lf 1157532867380150308) (lf 6376087631) (lf 6376087631))) (node (node (lf 10403045515) (lf 3375385) (lf 130852219371546) (lf 10403045515)) (node (lf 61026049777679) (lf 9371864807339775852568) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 8855364999165921312826) (lf 130306155323595) (lf 130306155323595)) (node (lf 1892551) (lf 909835987185123398) (lf 1892551) (lf 1892551))) (node (node (lf 117108525703317) (lf 3342667) (lf 129753513033766) (lf 117108525703317)) (node (lf 3825655833) (lf 8043699236229295472668) (lf 3825655833) (lf 3825655833)) (node (lf 16174948497) (lf 9372081016405773746266) (lf 16174948497) (lf 16174948497)) (node (lf 1957999) (lf 6051198663690790535176) (lf 1957999) (lf 1957999))) (node (node (lf 102814874558603) (lf 878288799225069596) (lf 9224317900536851087428) (lf 102814874558603)) (node (lf 516153) (lf 9372062969021915398174) (lf 516153) (lf 516153)) (node (lf 8120901705) (lf 1157554856136638478) (lf 8120901705) (lf 8120901705)) (node (lf 17114521783) (lf 6051207674188580175886) (lf 17114521783) (lf 17114521783)))) (node (node (node (lf 10000343173) (lf 2105599) (lf 127553281785876) (lf 10000343173)) (node (lf 1035923583082487942) (lf 7896125277042280857616) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99135754527527676485861384) (lf 8855355985369596788782) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114587343) (lf 1157540564095877158) (lf 17114587343) (lf 17114587343))) (node (node (lf 43433863553039) (lf 3408159) (lf 1062934182240288794) (lf 43433863553039)) (node (lf 3288702993) (lf 6641539521041959993372) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 9371864833728054919240) (lf 43435743043599) (lf 43435743043599)) (node (lf 128108474212521) (lf 1044946175029739594) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 47830836387863) (lf 3408225) (lf 8781559997477323096102) (lf 47830836387863)) (node (lf 16711622809) (lf 6862945487022662680606) (lf 16711622809) (lf 16711622809)) (node (lf 64327672045637) (lf 725162012505718792) (lf 64327672045637) (lf 64327672045637)) (node (lf 131407411798191) (lf 7231862342004387381256) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 85837127663781805736280084) (lf 5756068777307456864272) (lf 8781695125257353756746) (lf 85837127663781805736280084)) (node (lf 1548465) (lf 9371765736944066543656) (lf 1548465) (lf 1548465)) (node (lf 52232909905947) (lf 1157533965818052628) (lf 52232909905947) (lf 52232909905947)) (node (lf 16712016057) (lf 9224110705267177717774) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7453223278585886048278) (lf 7305658333200028598407)) (node (lf 128104984289447) (lf 7895909108658213191704) (lf 128104984289447) (lf 128104984289447)) (node (lf 7969930299079227113608) (lf 9372080992216517935150) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1826977) (lf 14094180434) (lf 1826977) (lf 1826977))) (node (node (lf 7600842263877932630150) (lf 3522857) (lf 130852890460196) (lf 7600842263877932630150)) (node (lf 1491124) (lf 8043537106642709839900) (lf 1491124) (lf 1491124)) (node (lf 131406606491851) (lf 9371900864724097204300) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846250187) (lf 1126015366369067090) (lf 16846250187) (lf 16846250187))) (node (node (lf 118209782210711) (lf 3342703) (lf 127556637229126) (lf 118209782210711)) (node (lf 4094009373) (lf 6862999530218191224862) (lf 4094009373) (lf 4094009373)) (node (lf 990910679573217428) (lf 1044923633363648520) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192107241) (lf 129751499767816) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86441664369572614550798358) (lf 6862891436130552741904) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459212463857270853) (lf 8855392010868080934952) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138003676356811) (lf 1157552657650221078) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578791611) (lf 130851414065166) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 92919001325703) (lf 3293455) (lf 9224254824853300346902) (lf 92919001325703)) (node (lf 3288703013) (lf 6420223625954293252120) (lf 3288703013) (lf 3288703013)) (node (lf 120410282221707) (lf 8855337975369133785142) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925315) (lf 17249026170) (lf 1925315) (lf 1925315))) (node (node (lf 936845490254913678) (lf 3293509) (lf 8781559996377811468324) (lf 936845490254913678)) (node (lf 846777897163456660) (lf 9371765730346996776988) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5436465169) (lf 9372081009808703979598) (lf 5436465169) (lf 5436465169)) (node (lf 139104396091621) (lf 1126030759531855982) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 129757942218856) (lf 7969822190145161576596)) (node (lf 4228309039) (lf 7600959365160463040542) (lf 4228309039) (lf 4228309039)) (node (lf 119311441649815) (lf 1157515273717448718) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 8707809033486695284744) (lf 8389599349) (lf 8389599349))) (node (node (lf 1319065) (lf 6420223621556246741008) (lf 1319065) (lf 1319065)) (node (lf 8412670170696942895236) (lf 7527172396562072010796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389369941) (lf 1157536165243994138) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 7748542316153569624078) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 106661890015364) (lf 17114816735) (lf 7231862348601457147924) (lf 106661890015364)) (node (lf 30239724216359) (lf 8855220860888101011472) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 7379517380278345973806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523604055) (lf 1044925284308811812) (lf 8523604055) (lf 8523604055))) (node (node (lf 3020136465) (lf 3490073) (lf 8781532969282489057306) (lf 3020136465)) (node (lf 131404458746023) (lf 8855401009271242670104) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323589) (lf 9150566947541339553850) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642313) (lf 1044943976006484038) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516339626117) (lf 3277139) (lf 7305793449980110340134) (lf 99516339626117)) (node (lf 3825541145) (lf 9371873816738053865500) (lf 3825541145) (lf 3825541145)) (node (lf 6107619411) (lf 9372081032898448162936) (lf 6107619411) (lf 6107619411)) (node (lf 69826438094895) (lf 6051207670890045292552) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120407194820747) (lf 878304192522305566) (lf 7748542346939895201862) (lf 120407194820747)) (node (lf 499761) (lf 7379481348182792060968) (lf 499761) (lf 499761)) (node (lf 14564384969) (lf 141296774578190) (lf 14564384969) (lf 14564384969)) (node (lf 139654621479094) (lf 6125012664882062114830) (lf 139654621479094) (lf 139654621479094)))) (node (node (node (lf 13221666949) (lf 3162371) (lf 137448886583316) (lf 13221666949)) (node (lf 26940786663461) (lf 9371873810140984098832) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 8043708253324154880046) (lf 110514274869385) (lf 110514274869385)) (node (lf 778321) (lf 1157555957258895398) (lf 778321) (lf 778321))) (node (node (lf 1216014783430770703) (lf 3227941) (lf 7305658340891777351716) (lf 1216014783430770703)) (node (lf 7583703057) (lf 7526983236581629083676) (lf 7583703057) (lf 7583703057)) (node (lf 61028197523471) (lf 8855392028460266979400) (lf 61028197523471) (lf 61028197523471)) (node (lf 136904835670185) (lf 1071967772794011722) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1252047977422454807) (lf 3514795) (lf 945847188998209574) (lf 1252047977422454807)) (node (lf 12685107355) (lf 6862963501421172195358) (lf 12685107355) (lf 12685107355)) (node (lf 102762089264516544363790356) (lf 747686057956655112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773255855) (lf 738665113464373256) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 990895282853224602) (lf 6420151563962208682000) (lf 1044950570056351826) (lf 990895282853224602)) (node (lf 1515681) (lf 9150422822457658785832) (lf 1515681) (lf 1515681)) (node (lf 50033349713947) (lf 1044923634168954900) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827377979483) (lf 7748380186566983991310) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 22541666164741) (lf 3547567) (lf 7305658333195195957270) (lf 22541666164741)) (node (lf 128104984289445) (lf 9297861658262689251352) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 8855355988668131672116) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1810593) (lf 17248878696) (lf 1810593) (lf 1810593))) (node (node (lf 1187857) (lf 3359031) (lf 8781532974780047196196) (lf 1187857)) (node (lf 31339638464533) (lf 7822194192156302082076) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609439662223) (lf 9298239989218691383372) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727060930605) (lf 1157555961688080488) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963870386017198214) (lf 3457393) (lf 137452242026566) (lf 963870386017198214)) (node (lf 12685107373) (lf 8043600158137004769310) (lf 12685107373) (lf 12685107373)) (node (lf 1761367) (lf 1071945231127920648) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 7453367386077380771848) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7010483411371519295630) (lf 7822122127965194256400) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111747322053) (lf 9150666016837537234984) (lf 117111747322053) (lf 117111747322053)) (node (lf 120410684874907) (lf 141297311449110) (lf 120410684874907) (lf 120410684874907)) (node (lf 1144052860663447738) (lf 7453367389375915655182) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 92919001325701) (lf 3457297) (lf 7231862351899992031258) (lf 92919001325701)) (node (lf 130304007577765) (lf 7527046284777389129752) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 9371900852629469298742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638241445) (lf 1157536168062566468) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944596496389) (lf 3227975) (lf 9224317882944665042980) (lf 15944596496389)) (node (lf 12416639127) (lf 7822257242551085383708) (lf 12416639127) (lf 12416639127)) (node (lf 7583965257) (lf 9298239993616737894484) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091565) (lf 5682236760618164142088) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 32437673631771) (lf 3416479) (lf 130857722298476) (lf 32437673631771)) (node (lf 8523341855) (lf 8043708244528061857822) (lf 8523341855) (lf 8523341855)) (node (lf 14430134471) (lf 17248141326) (lf 14430134471) (lf 14430134471)) (node (lf 8389566517) (lf 8781695088973470040072) (lf 8389566517) (lf 8389566517))) (node (node (lf 1315079681447624741) (lf 6420241635954756255760) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757857351) (lf 8855355984270085161004) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8389369885) (lf 1157552657918656538) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792886373586534460) (lf 9224281842053018107918) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 2483101701) (lf 17114718431) (lf 7748380189865518874644) (lf 2483101701)) (node (lf 161631833538599) (lf 7527091316375616405520) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535120453701) (lf 7600896323561772761134) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523603999) (lf 141298250973220) (lf 8523603999) (lf 8523603999))) (node (node (lf 5167751197) (lf 3244315) (lf 8707755000186771390490) (lf 5167751197)) (node (lf 1071953480082833550) (lf 8855419023669752184856) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1062970472298815690) (lf 9298239979323086733370) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1621361844068098088) (lf 1071965573770756166) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 810733705035423876) (lf 3473749) (lf 8781532975879558823974) (lf 810733705035423876)) (node (lf 12416639145) (lf 8855419025868775440412) (lf 12416639145) (lf 12416639145)) (node (lf 117661972979906) (lf 1319041) (lf 117661972979906) (lf 117661972979906)) (node (lf 140203907735787) (lf 6051225685288554807304) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 981871590655615114) (lf 927851487487967304) (lf 9224416980828165046342) (lf 981871590655615114)) (node (lf 1056817) (lf 8855220874082240544808) (lf 1056817) (lf 1056817)) (node (lf 16711885013) (lf 738678859507204116) (lf 16711885013) (lf 16711885013)) (node (lf 66528306077785) (lf 693632415725469710) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 11208302727) (lf 3227907) (lf 7748542319452104507412) (lf 11208302727)) (node (lf 57727112241161) (lf 9372062961325334003728) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 9371873826633658515502) (lf 128106595147913) (lf 128106595147913)) (node (lf 1056857) (lf 13154656324) (lf 1056857) (lf 1056857))) (node (node (lf 113811198713999) (lf 3211559) (lf 747687705881919524) (lf 113811198713999)) (node (lf 11879686313) (lf 8043492070646436053020) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967755) (lf 9298239987019668127816) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150634525732254580904) (lf 1126010968322555978) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 87421443301511) (lf 3342697) (lf 115461874925636) (lf 87421443301511)) (node (lf 16845856923) (lf 6862972508620426952734) (lf 16845856923) (lf 16845856923)) (node (lf 119311307530389) (lf 882794046778015752) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372026984762365821102) (lf 7453232278088559411208) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 34636696870935) (lf 8855121781696298680336) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105505) (lf 8043681228427855724584) (lf 2105505) (lf 2105505)) (node (lf 121510733439179) (lf 141297177231380) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727731871803) (lf 747675611254013966) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 40134926016521) (lf 3293449) (lf 111060741341206) (lf 40134926016521)) (node (lf 128104984289417) (lf 6862900447727854010392) (lf 128104984289417) (lf 128104984289417)) (node (lf 1486237360290627659) (lf 9371900851529957670964) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2105553) (lf 15973228654) (lf 2105553) (lf 2105553))) (node (node (lf 3288473609) (lf 3440961) (lf 7748524313849688014884) (lf 3288473609)) (node (lf 11363716799950966136868) (lf 6715398554930970476572) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8191291231262545068174) (lf 9372081008709192351820) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639378441600868396) (lf 1157562558757945448) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 31337759285257) (lf 3252619) (lf 130855440597066) (lf 31337759285257)) (node (lf 12685058205) (lf 7822257243650597011486) (lf 12685058205) (lf 12685058205)) (node (lf 52232641372183) (lf 1125988426656464904) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464107210014928) (lf 7748524298456525225992) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8191210140627843072142) (lf 6198817656675055681552) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111478853765) (lf 9372062974519473537064) (lf 117111478853765) (lf 117111478853765)) (node (lf 8191345281055680184474) (lf 1157516374034399258) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1144052309766652090) (lf 8781532962685419290638) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 110512261177481) (lf 3195157) (lf 9224110711864247484442) (lf 110512261177481)) (node (lf 129754184655012) (lf 7600842268271616311320) (lf 129754184655012) (lf 129754184655012)) (node (lf 1679437) (lf 9372026953419035902006) (lf 1679437) (lf 1679437)) (node (lf 1062977070777794724) (lf 1157552660737228868) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 46732801187861) (lf 3424585) (lf 9224434976534976888868) (lf 46732801187861)) (node (lf 12819292327) (lf 9150422815860589019164) (lf 12819292327) (lf 12819292327)) (node (lf 14027448521) (lf 9150666042126304673878) (lf 14027448521) (lf 14027448521)) (node (lf 130307497500845) (lf 7231763262812585050120) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1270046982769180699) (lf 3539325) (lf 137454926381166) (lf 1270046982769180699)) (node (lf 17114325179) (lf 9371900839435329765406) (lf 17114325179) (lf 17114325179)) (node (lf 14430036119) (lf 1157533965415399438) (lf 14430036119) (lf 14430036119)) (node (lf 66528305913909) (lf 6124985643284297842702) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99517413531813) (lf 7600833256674315042832) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167328839) (lf 8855364991469339918380) (lf 179226167328839) (lf 179226167328839)) (node (lf 14832853149) (lf 141297579884570) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606910140) (lf 8707908115977032499214) (lf 1153060609606910140) (lf 1153060609606910140))))) (node (node (node (node (lf 565253) (lf 1056895) (lf 107762072190996) (lf 565253)) (node (lf 127005875314855) (lf 7600959357463881646096) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 8855337970971087274030) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967070879) (lf 1157532867514368038) (lf 14967070879) (lf 14967070879))) (node (node (lf 1207006484530167812) (lf 3440925) (lf 8707908122574102265882) (lf 1207006484530167812)) (node (lf 3288719405) (lf 9372080980121890029592) (lf 3288719405) (lf 3288719405)) (node (lf 44535523139655) (lf 8043699260418551283784) (lf 44535523139655) (lf 44535523139655)) (node (lf 128108608430249) (lf 1126008769299300422) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 954862087519248516) (lf 3359067) (lf 7748524314949199642662) (lf 954862087519248516)) (node (lf 12416622745) (lf 9372026939125384740892) (lf 12416622745) (lf 12416622745)) (node (lf 48933972369477) (lf 725157614459142152) (lf 48933972369477) (lf 48933972369477)) (node (lf 140203907735727) (lf 8559982879317617229832) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286173) (lf 954875284275494988) (lf 8707809069770579001418) (lf 1286173)) (node (lf 1564849) (lf 7822230227550390878248) (lf 1564849) (lf 1564849)) (node (lf 16711884953) (lf 10805739540) (lf 16711884953) (lf 16711884953)) (node (lf 13872528070710125068344) (lf 7453223274187839537166) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 8781695095570539806740) (lf 13355835527)) (node (lf 97318121824421) (lf 6346382606463792283672) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502109321) (lf 9150666020136072118318) (lf 119310502109321) (lf 119310502109321)) (node (lf 1827037) (lf 13556596769) (lf 1827037) (lf 1827037))) (node (node (lf 113810124955783) (lf 3408169) (lf 111061680865316) (lf 113810124955783)) (node (lf 16174686377) (lf 9371657643955939688476) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967695) (lf 8855365009061525962828) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846266603) (lf 1157554860700041298) (lf 16846266603) (lf 16846266603))) (node (node (lf 118207768879239) (lf 3211631) (lf 13154287684) (lf 118207768879239)) (node (lf 4094124061) (lf 8043564129339985739806) (lf 4094124061) (lf 4094124061)) (node (lf 119311307415701) (lf 909815644542287880) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946281) (lf 108860778528776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 52231030431771) (lf 6198808649475800924176) (lf 52231030431771) (lf 52231030431771)) (node (lf 1663171) (lf 9371864816135868874792) (lf 1663171) (lf 1663171)) (node (lf 138003542139035) (lf 10066599958) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204713140443) (lf 111060204470286) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 9740205152083657170948) (lf 3293453) (lf 130851950936086) (lf 9740205152083657170948)) (node (lf 8560118005452542083208) (lf 8043492068447412797464) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 120410416455883) (lf 9372026952319524274228) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925349) (lf 1056884) (lf 1925349) (lf 1925349))) (node (node (lf 97316511015049) (lf 3547567) (lf 891802893958037540) (lf 97316511015049)) (node (lf 12416622741) (lf 8043564128240474112028) (lf 12416622741) (lf 12416622741)) (node (lf 8781650092016033906830) (lf 9150666037728258162766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 141303082811500) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84628054252200188107194376) (lf 3449251) (lf 129756465823826) (lf 84628054252200188107194376)) (node (lf 4228341815) (lf 9150422816960100646942) (lf 4228341815) (lf 4228341815)) (node (lf 119311441748167) (lf 1157507577135939598) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445818463007429755056) (lf 7748542312855034740744) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 270361) (lf 7526983229984559317008) (lf 270361) (lf 270361)) (node (lf 125908377182341) (lf 7600842279266732589100) (lf 125908377182341) (lf 125908377182341)) (node (lf 6241869901) (lf 1157532866709061658) (lf 6241869901) (lf 6241869901)) (node (lf 68727732084797) (lf 7748524301755060109326) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 7379454313395251101828) (lf 3211543) (lf 111061009776666) (lf 7379454313395251101828)) (node (lf 1433647) (lf 8043618169236979400728) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 8043681238323460374586) (lf 5436448837) (lf 5436448837)) (node (lf 15638257831) (lf 107762944999492) (lf 15638257831) (lf 15638257831))) (node (node (lf 10182981059645284720644) (lf 3195211) (lf 108862791794726) (lf 10182981059645284720644)) (node (lf 1499303) (lf 8043681221830785957916) (lf 1499303) (lf 1499303)) (node (lf 16174948557) (lf 9298239996915272777818) (lf 16174948557) (lf 16174948557)) (node (lf 8855504637150434525356) (lf 8559928836122088685576) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1270064576834289691) (lf 3473791) (lf 8781560013969997512772) (lf 1270064576834289691)) (node (lf 12819226783) (lf 9298140884738121613342) (lf 12819226783) (lf 12819226783)) (node (lf 5973401625) (lf 1157540562485264398) (lf 5973401625) (lf 5973401625)) (node (lf 17114800311) (lf 8559955861018387841038) (lf 17114800311) (lf 17114800311))) (node (node (lf 125905424130181) (lf 9297933711458680799248) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023060679) (lf 8855419034664868462636) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980353229) (lf 11006148641) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 1062927585170522126) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p41808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29459c4b6796ce028c60d52d587760f9a969c807255b4ab41cc52d183ee098a932d2650f194b3e28c8578a59b10ac26b52cb877a0ff400752c989ae13743628732a58f044c0d852c5909e24c2961c7a1258321244ae52bb8bba181495d52bf863a0c5c16352bd8d8a19a2959c1e525654aee2bd850b0c7a14bc95cc927256f25bc489492d909a24b431e52b583ca17f40d752b38c0206ba958c64109ad4abe1e7854ca55b234c4bcc97b12f1225644a887f92d221fa955c261008a1132954c95b0f3d381e1728e06912f255c44b4e07833e045a702ce071c0a0ee2953c66d07cd4a96345866885ef0cd417b82caa5471abc3d452a194c61dd4530529f8d7e1bfa94ec2b706aa07dc139529b869e0b2294cc6c709214a5e0f3927b0ca60ee294ac3cf0a854a4e33f8668a52319ac334528f8ce619d4248416583ce0592946c3cf089d4a2e35f8668a513386470d83b8a50f1b0c9395285a04a4a0e3b1902ca50323fc22e527f8b3249ea93ec2e5022d36866cf8da1077149ee0f38168839f078c1ba81cea4cb19943449264a4f302bc93788eea4ef1b0c9385275a38623fa939c6830cd149c63408668a4df255c432526d8d8a0efc34086750cd149ae17282c6906b0fcc476883511fe1162934c80d0d021e4a933c3bd0ade146a932c687008e003a931c3390591240e1e08902a4c31b0c334483990ca20e445c821288170ef4205480b903e184c405525f903e202a92ec8250e86496e1cc894f12a22362481c53d0a3120f60bf8899107a240c22e5259877610b4205525792f6246292ac97b121524e64b38938a4a71a043c8488192862202927c82d1052209c673870b19c1491e1438d6e985720b44148827188e310c3668c2a975f0ed41d5803104f92eb632b83b7076a039a5d4c82d10562ebc5d4868f17590816106882d1052209c3268645076a0e8c10286c30f9a168492387310e66127414980bd0182132c2eb83c1001e00449275233a4660fca928c92311e5493e721924da412117241bc8370001492e10981f3249322ac45a5221803648840009205112d33de416882b19ed211642288e8a48f1a041025245800220fe420883ea487211445e5241917a0fdc91fc84511e948f60da817f015e2254431c96910c548ee32b86450b9a135c91cc5710086054291bc029040d48d6416882b0d621acc20a822d07e6084c919c8f3124622ea918c6790d6148be015800ea45b00b400751c58056476263ac82d10561a4c34a8c7499ef1a4c34a8cf69203255c48042059052209c8e282050f9948ae01281f4a453211445952278ec63b7a102c205244b4894725521b905a20a490d52258ec63982911c1a10036027a8eec00123ba07d243ac96710e948860d0817ca43f00d4007521d806a098290dc48b0df548662a7878aa42f0a1c10b4205a38a20a441385cd040a1f3a90ac41907e5484e0d0801b02014846016811ea41f25a445b8214a41b1974416882b0cae194c33e84470d7522ae4b388aa90b7259c42d520b88b648260008901240b255c41b520380ca03a2102c2051cb12e3623e845a840b2e3432e882d1052480c37d84770b42481441c88ef11ca083441588271c86116c48388450d0e38f425283f70a9e1e3c17482c30409481e01281f0a40b240422d8e42a40720b441588290cae1914343867b09aa390c72a8e3d1cc2393c252873f19be47ee3b38ce0971b0f042d0882d105619a472c91fb171a19bc3368e391c86480c72a8e031cc2105423c80250d72116c11688fd106222ac47081f30ee20f32901ce551c0611e4012845b237f47b41e44905924624125c6d1fb171a46fc33a864d0cae1244416882b1052390c72a8e4f1cc238e439f84792403333c8ffc76719992e368fd882d105620a432b864d171a19d42488e431caa393c7308e390e7e11e46678ccd17761dd40fe8c4ea3fb20d445b8212971b0ec41da820d04b60eac13a882d1caa380c727873f04da2e328fdc20d076a195c3298645076219c4339866b04b6479c26a84451c8638e48df8e4f1c7a129420c8bb2a3f320b4415882717ae2f3c3858b98a38b20a441386c7238a1f44721864d0c8a175c2d086631056209c72c878b23ce153c71e91f7894a47d622e91f387ee47c68ea88fea3df116c1e691ed91fa47ae4b388e0a3d3008c1e651e79056209c2b7878aa3cb09e410351c58d8e1afc331882b104e47143c651e38076003a8f0c1f323bf00048eec8ab12ce20ba8edc02104da11f40d0809ea3b300cc00751d788f20f328e3c02103e9471633386630cbe0b0c174882710561e2c2a78e61238a15bc3b18e4aa38b3964416882b238e38f442091c511760fdc10a88ed045a20d43598833237e00040088208a3ab25a44764c0d905620a46068c330eea30d28e9c835116e085a8e8ce9d1d6a129477251cf860215e28e6c5710a3547268e48ea4a3971b443698cfea3931d8c75a51c79c7a23cc41f882d1056195c32683f707ea105435891c51d9e10640008e7d0022125c1f251c5894a390a8e1c969116d470625283f6840b1974331867b117a081470d8215237f393c11a8e02840b22f470d882d10520ed41d58215045a08141048011005200b401882790df611dc72782371a7234946aa852d079946f617f91bb8d121e328dcc4ef055a1a4c3a151b7876a0ec410c825aa36b195c32983f90889) (ReplayFast.packedGroup 6 0x162c53e8079174e08f4012934f87ea4d361e5934ba3d623aa9a4c31106262e9c03c8a7ca68707bc6a68ecb0882209c4168c77255e4adc4a6884912ba20ac63c9341903a1e8295bc1ef104e20b463b881d0cae19343a284eb093631b2957c2ad055e2e9c03b8a18a52b07bc413882d18ee20a463d83cf18da1b346a684411d952b9e076854c83df209c41581ef0cba1e320f7d337104e20ac63c882d1052194c32686fb03de2b9c2c1858718de4a546354c73855e1d12573c1ef105a20a499b86fb26861b2c413882b18f231ec40e86530c9a191495780ed256e1dcc3ba8c6f1892150c0868113091629f457381df0bde0d2c9a08847113a25b40d387ed02da175c63985b10b663a929a0c827105631e4189881d12b61e8295bd3430d96209c4158c79105a31dc4148c7b103a195c1db83b5256e2b9c2f7834b18e21fbc1c98311062625b45d38a7d108e252c3a284ef09e631ac50c807901d54ade95780ed105a4d0c3658827105631e463b881d256e1e8c4ad895d12c6211c424884d12da2534447934114fa077c0af8049241a28649a3c2af09e61d129a0c829104e31ec40e8107020a31bc62485e7267b0d143f752b786260c3453e810518914abe0f788270c9a0edc1d592af267a4d0c3658827105631e44168c77105231ec40e8653076e0ec42f7834b0fde31c44b6839306220c4c4238ba714fa252c0b5874500f213bc63552af904e20ac63c882918f6194c32687730a8e31ba638c34b0bde1e8c3f7899592b618ee4b7896c83df20b441493430d96209c4158c7918ee31ec40e864d076e0eac0f78ba706220ab431d80ed132a31c43d1895b12ba211c424896d129a1d1431987ef06964cf2638c63b01da20b441493370df6209c4158c790ca619342c1858718de4abc63549959052209c4158c790ece31ea31dc827105631e40f78ba706221424414934318f6207432983b707624adc6379341268e26543d18775189218ec638920d1432014c53e810d02d5483632b83b7076a03aa638c82d105634946a4853d241a1aca31dc827105a31dc156882b18f20c449a186cb103a012411e88c111862124425894d111a1d1431d84ef09e6057c6358a1900ea29f24cac81d1052209c63d882b18f24d0c28481ef174e0c4495b934118de20b463b82ad266e1bec36589950cae194c31a857d0b0e1d146388c6b129a0f3c424866911820ffc11e8049088d4d1e413882d18ee0ab44158c7906224d0c365881d0cae0edc1da895d12c22124425894d11861d1411e84f3009203ac50c52b78ee6160c2f387a30a624adc4ad534183de20b441493370df611dc37e82652686209c4158c7918f631bc9a08db10a7a3b4c73b8775268b009492483cca68320ac416867b0d654cd674087611d0949264748c15a45207d2459d2490429211645882819246239a0f7c827105631e49a0882d045a20a499b86fb08ee1bf4132934318f626541d883ab050231240fb82e70cd230543b98c6f0a7a4cd47088e7703de0094459884507994cd64149337105a1bf40fb9334982b19ec7694281904e20ac63c8c6b0b0e20b463b84ef10524d0c3658c7b103a0ed41d18775061a3b4c3d186b10cfe19e44ae8e311dca21244a6874505020a5460a5341a66e209c4ca93410d3e19a29a0c827266e20a49a1882b18f231ec7698775268231229a1c827105a31dc4158c790d1e31ac3488ba70d1a4cdc365881d0cae194c1da83b107560e8c16393410cba19c4339844f04b60b9c024807700d601e411580ed143229f40f082af09e60c4c2c5815f11162124436894d01ba1d04050870705314d064168829253a1bf299fc95f12e11ce6414882718f620ac39c8c789123213c448533d83622b9a99dc071001d4ce636086630cbe20b441588290cae1acc35881f725be1c1299bc8271056198c3c65335904e20ac63c882918f620b432b864d076a0eac13986fd0e0a198c36086b109260f3c39ccc6f0ee6398239bc7390cc61cda999c653076e0ec40b3803502d54cc613c8be0a65f0cdc165532d9c2e20b441383b50762096c718823517a54cae043819ca65320b441486bd0df5243e000890f128620ea993c6810e614c9619b8194a6471a0c9805321839a065a98fc82b104e1a043c5485380ba22d44b38852a63b20a441387cd0ba2081298dc8bd247f48fc1fa5319876a0e8c022803f05254c5e1da83a3008200ec14953158ae24c02989c6bf1dd21d847725311810e003a8e3c2d5238d4c3e41386270cb54c362fb8189035d4c2e1ba818d03a94c2635587a8a60f0adc0fb825895a74c1c1a0833d15a54c1e564834915f14c16411857d0c0a18f2981c57d10460c241b383990f424b0446b5301877a104a973c4fd25cd4b26322882725914bfe27b800f25960eec22352fd874619140ea4187830e003a97dc31f058d1bce3798668a5f319b41f452f783ee0b9a95cc63d257214ca97ac63d100e25e449252f383ca06ba978c35703ca17f496352efa55a202a951c82b25454bb618f8319058d4bae33a8208a5d30ac413c52e7879e111a972c5950a8d2d9e1dd84f70c364b6c5b3865b08be16541f4475f905a140c3af52e384360962970c6450c8e0ee296fc3cf0bf2124a353c69f0d4e19a296ec82d0ebd4b6e2f885f307d14b6622f84d6a5af23541cc52cd8e7e1c4a5b3c4f7259a196a59ccb67014e)) (q (ReplayFast.packedGroup 6 0x74c09d81188a171394279937919ca28dc26b80b1001d060e2f380ed1056209c40e86530c9a19144928927125221444238849114a2274489896d111614cc29787ed0ef214243d58c610baa34143db85b10b5a142c2d28c9b034e379c67d8b21030615e40828b8702462a740e3838702b54dee41588270bce2074329864507560e141a583411642326c959816d0316060c0c38d05170e182c9bc863d257624944938cfb10a2211c4528913038e14bc09185090af14de6413882b105a342c32b864509ca13cc6728a370166135a1c8c02f0776147433883e7082a12b424583c308ee179c076881d0ee6160c2998913122a211c424892712e21fbc1c8881d1d3a3ad441a849f094618f2256c51d095a0eec9b944ad905220b438083b5075612b49bbc67304e54dd63b68e80895b20a44168701051220ac41386570c8a1bec99486630d82135473087730ef233946309375095a39ac73e84a51cdd4dd6416882b253a1aca9b9c67125f14b0e961894ca5f300bc1f44553805e4be2256c82b104e195c32983c3078a111465d42a985520d243f7896d12e2211c42489271296245431e87410a6212b42a983ee83030edc1158149017206029b8c3b72602052c05d818183024bf29b1c82b104e15dc3c552ab98d610849554cc7905a20a44138cc726c634329b7c0eb14694db634a8bd2a6d71a445dc4a838cae194c227882d1056209c54d8a9d258e2a0a9b4c0571a914d9e41488271056343c4168d0d0cae194c2278cbd0d1e01546a453658c7a1e8c9608928a6c71b4460553619052209c32b83b7076a0eac075827d14724d760498c0a998f20b44138cc6a6b30ed41d883ab074600dc0209296a58f1a3c6358e772557106c7484cd5905a20ac3298657088e1ae44138cbb153a2f5c02c8c6a99a320b441586b9104e342c54d8bd319721a5402c8d48998f1b343698c04994f20b441586570ca60ed41d88259088e19fc3584c5188820f925dfc82d105619fc12586b290e7213c439428985124ce41da83ab04fa2efa615c2331c552fd60298d48977f4ce4413882919ae20b46688bf50d9e3952144d339076a0eac13c82889617162c0af4a878cae194c1da83b100d64aaa45fc04504c10a261448827105a334499c882919ae2fd43678ede8513209c4158cd5105a3344144868f194e1a445df879d145620a466b864d076e0eac3ba877318a2331c0fb8bf5011e4b1c585479d8cae0edc1da807701d50a2699c882b104e33544148cd7105a334432683b707561e74628828903ee4d745fa8b0b0d9e06c476f81130ee6331a144c827105633544148cd70ece4d64416866f10561acc33c882719aa2efc18886b926b61e7462881eb05ca209c4148cd7075619341db81b116160d2c2f781dd0ca60ec49b08a2b05120124029816b150d0a26416882719a213cc156882919ae20741da83a3047a22fc4608847109225b443688d7129a1fbc06e83990e860284144829b18554d86416882719a20ab44158cd5103a195c1db83b501d6012403a823d150e230c2c5884b26bf25843d1535d904e1e7462893590cae0edc1da81f704aa2fd4075808f14554d6e337882d105619fc12286b28f3b209c4148cd71056335418683450eea07ac40e82d71192211c4ad879ca6b3209c4148cd7105633543b38ed2a67320a44168701076a0eac9ad8273104e20ac66a882919ae1dcc6639359105a1c0466881f704022efc37d86912672393a9add359105220b4380882710563354668935103ee08045df86fb0d22198c3598ed2a6b320a4413882b19aa335c62893578eea39829aac03d001d4d46414882d18f21c02422c3c9108a07c24b7c89d12de2222382c84b129d1c06382865f0e0131e61da83ab04e531de1da83ab04f931be416882b0d6601e435846bb905a20ac7698e1704aa1ae635d865d0d7131ae69e8d39083235225f0c7a3084e25845d3c95111f129f60188a198056098a39cc3b50762096c130802923b107be416882b1052209c40e86530c9a31ec63b8c79174e31ac27785870d1e1ce40f78a7d03be0c4c6378be105521b3c3a2894d1092222c47b8a1902be4d442135353905a20ac10081f70d754d461e18ae69893213c4634a19904e07bc53e8ba718d6012402a920d143107be6378739104e20b463b882b18f22e9c635868f03de20a463d86530c9a0edc1d883ab17c21b3c7658edf0eea3124086854d05ce05ac336802b268709541035331a666003a636d2a71da52e9e413934318da2e9c0248657076e0ed4075933114314d261e7849a98df07bc1da83ab04f12e9e0f78827105631e44168c77105231ec1da83b118de1a343488ba72692353413186cf17c207dc62487751aa94d26413882d18ee20ac63c8c6f0d222e9c03b8a19268631b4998c82703de0ed41d5809326614d0e0f786570c9a126c1e78738a55f06bc94ac08b001d31be0f78827105a31dc4148c7b0cae193495786cd18da31bc94a849aa56f07dc13e4c6f904e20ac63c8c6f105231ec3b98d55104e20ac63c8c6f105231ec3b9882d18ee4abc3668c6d03de195c326849b08823b4a957c1ef104e20ac63c882d18ee20a463d881d1a9a3b2c22092af256e2534424895d26924d0c63787730b061e8a9a1c827105631e40f78d4d26923b2c21b8441105a31dc95792b7129a21244608e7b1d2a105428e93430afa) (q (ReplayFast.packedGroup 6 0x195c3298027114a111468d8ed31d023a7464d8419133a003c1548e1710630b9432b864d0756047c49092b28553209c4168cb9045a009c2f3851d01da207401283c911c2239c418884111d622c40f981f1059a0aa408e84f300e62882452c66b08ee3a0474e867b177e38c468d868d105a20ac35886b3082a08b412a8e17004a0f2447088e71062210445a88eb1162085410983f503e607c414f83452605051609b877301761474416882b028a2294335867b0d6201ac35948a58cae194c22288a519363b4a452c03700060ed41d8806704b60e46172811c828b0e4409b8773017620b441386570ca619141db83b507620e8c22380e9114a05146aa8ed31b1e3a042108c9b14420984110821b00824b240eb8b38914b195c1da83b7072203a405d8653088e04dc2c18773095a1474413881d07621bdc452935924f604f40f78309170e09845fa810519363a4473b8d4918e2106c5804c9b905a209c64d868f26d9326e416882726d632e25fac3b1076a09843298657088e000c41382091aaa3b4c7408e9d1c62385c119841917712e1e416882b134719ec35848a58ca6195c2238003105a20ac08e88a50d724d4c65348a58ca6195c22388271506213c66892c71442142c5dc484f876a0ec4968450b8d222fd21c8c003026e1dcc05d84ad0a3a20b441588270cae194c32683b7076a0ec41d583a3007600cc01e8447252e047424980eb0d820e449838cd10d724b1c5108bb90d2235240298a828723194c32b8447105a20a441383b50762051437e82610ce633446aa8e311c2e4b1c1198bb8828b20b441588290cd61ac433186fc826f02ec25685e70a3a20ac413850b026e2a742c283910006046408e884f001220ac41389a3103a195c32683b7076a0eac24981af0d8205b4452814501ce11d46728a37030a062c5c38c9b0c2a02941b1863d0392060c4924145904e20ac4168d0b103a195c32283b70746117c68280b3146e0abc26e87070e82253c425892b0c7a18143058cfb170e05140eb48a5801220ac41389a3105a20a41d88033007a335439c93070cd61bf2059c657076e0ed4059484f904e20ac4168d0b0cae0edc1da84e509e6339451b80b38166039a1c8c4ad0722009c413882b1346147432b864d092619341db83ab255e046231ac63d0b4b222c4af89288723209c4158a9d105a12b441486570ca619341db83b5088e335465d849301d61b0451b805518d619ac37e8ca71aaa4d4c1c841378a1620ac41389a3017612b42f380ed0cae193431a8b21069616943bc8c61021204dc00788a5170e213c32b864d0c8a0edc1d1816103a624860458492914b20ac41386570c9a0edc1da849301164aec23180891ac6339407380a5146d228e425886e909f124c41588270ca6195c2238cbb01164aec6ef8de3083634aa09bc82b104e2c8409b8b871146213a09bc6530c8a0edc1d883a3026e49ec01981d69147195c3268493001220ac41381b3259e065c22f8ce4909f195c326849308a220ac41388a5170e4b3c672845f1a0a05c43058ddf034e148445185b5109e2482967c82b104e195c32983b7076a0ec41d583a3259e111c0759297197628dc09f803b014a33ec1f68d76a59f209c415882d1a160184019806900ce28dc65d8bd70d7202943498d82914b19141db83a3026e074a2d2c82b104e12b405d863516420d2c28589a30bce1474076881d0cae19343f78975109a22840d38493114a042495d85a5001d4aee0b6882b104e0edc23380891a0a4bf40b88b86914b20ac41386570ca63a0474e811f004e111c6aa841b197518d641588271346195c32683b70756040c0828c610ef216940078493011606ba2d2ce9d1d02195c32985a500d2111a2d2c82d1056209c65d841b0832355476980670d71142e415882703ba077c5908a9d020a346c1c8c77918c102ee28e882b104e195c1db83b5077600bc33883e7072202ec0ef81e1153a28dc03a80ea817720ac4138391005e0eec28e867107ce12b424585e701da195c3298645076e0ec41d580bb0c5a18d42bd858519f62a742d2816d0a1615e493d806900ea14640078a3725764c340c98087170e2c8464d84d706c60d2c0d38ce51136029442888a50391142e413882b105a342c40e86570ca60edc1da812302c2050409d80eb089a07bc5c38a370d1a0da428545a5904e0e4441580bb0af633ec2c28a9d0c6a18b401783bb0a3a19c41f384ad0916193432283b7075606bc59085a50bb61afc10286691056209c32b86450d021a2426a8e2f1c4638942528ce48b4b20ac41386530c8a34149678827105620b4685881d0cae194c1db83b5024605840a0813b01d611340f78b87146e1a341b481710a170abc3a281c71292060e4bd88a4817720ac4138391105a342c256848b005e0f0c1dd85e701da207432b864526f6060c05d850b0c7902ee07684ad07760f0c017848b07224dec28e867107ce19341db83ab0c5e02ec0d785a4817720ac413882d0cae194c32280bb1a0a4aec5c3861519ca135426b86bd010e003c06080330e6619e422652bb8ca60ec40c78185001e0464034813724f502ee41588270cae1914303860b19ca2e1c26b80bf0176003a2d2c5e701da20ac413881d0c9a19142d28d050bae176c28487ab0a5e1fb499f89148b4b1474076882b104e207432283b707464aec3058cfb170e) (ReplayFast.packedGroup 6 0x1e45c2813b24f5316603980751935315e413882d1056342c18688291a1a1dd440e92a898ab195c329844f005e0f3c08f4c4d861a07742c580f102b52fd6415882723792efe44688c392a2230a5dcc95f1115235e46b839896ef32643db8d00964319b43584b138cde19a2580c2c318bd2a7641688270cae4b2439b4a8d905a20ac41383b5076219e4358865f0cde4b8c3994a83876a0e8c10d829291cf0024001882d104e20ac32283b7076a0ec41d18043007e01140eb826104b22e1433e866f11ce1ac467c92cb024e338c0528d5e9463014c413882b105a342c189858b03be207432b8653111625740ae8123146e28c42264a378012000c41688270c8a0edc1d192cb007e338c69081d7014a2e12518c68d0f412886445895f10d9284e4148827105a34344158d0b0226317c3ba8a9b0ca600fc01992e7197201546aa49a399e2044c62f49218cae194c1da83b104c2113466848e7905a209c32b83b7076a101c01c840119c603a465c8a3500aa029469048e18cde1ac2467c829104e20b4686882b1a161dcc3ba8cf1021a317a09fc97b119d04f6413882b027a04fc3c7484b905a209c32b864d076e0ed41d5849308ce022404584631a02039c0d792fd19c628d458f8b85014a05c46b148319d3a373c41688270ca6191476285790c63155467c421d925e223a0a2ce391c7a106472740bb905a20ac32b8653028a111c05d866b134502ee3298657028a111c05d882d1056209c1db83b5026e32e465d8cb3043a3b4c3ba8c4d021a2a0c3188bb90a1603ac5104631828a04dc3298657088e209c4158cbb043a3b4c3ba8c4d105a20a41da83b104c6213c33986310df9087632681450ca6209c32b8447026e20ac65d899d105a20a41da83b11936098c130802d0ce6087431886fb0dfa48344278a21189a124c3ba80d11b1e1e6e04493548c63209c3298657028a111c4158cbb0c8a1af436084d5195a18c4626877523a118c641688290cae19340fb841d89261c0210ec82b104e32ec6aa877505ca31320a2c82d1056209c32b86530c8a0edc1da83b1077600bc3388145089a0f941f3848b0a7a03ac10e8d0b197628dc1ca8bd704c210743cd8d3d0c62354435e86850aa6135c39846319056209c32b86450e0e18c426a8ce48f3720ac413864d0c8a107c02a8e8d1d122a7406893591aee003c04385d71bc616bc682441d87620ed44158827105a342c32b8653089a32ec1db80eb146e0e545eb8261055e078427780ed103a19343228e911a923af43a2841d01a201544a5894f1b062a74423884b007a0434083889d1256003c6308b21010e0d142f781a70bae18f42d38d04872b1a4c9b4421d8ce200bc1dd86570ca6051422683e50916191410e84d709aa1af41ca4553905a209c34282910e650e5641688270d021ccc05e80c1001d08764168827043a1af4993421d828a195c329844d0ce200bc1dd83e7076a0edc1f280eb0aa6122c416882707620e54130860d0f3632e451081e1055e20c43868c23043a0864420c82b104e1e32418c827105a32e4272881d1dca3a6475887410eea1e5c251894f189a212c089892b160217bc31e479b905a209c3478a350f36107c3188d508f3720b44138e9d1a7a1dd402a8c5f021a2a6a318c41f094a3502306ce911d5212947674553905a209c6568ce3145e1a3c6a48ed300aa1dd4545810d18a90e5632b8653089a209c64d8e911a923aa476784a5195a2f1402b8a2e828b19c4416882b028a268a1c6cc23186e0fb461e41458ce200bc1dd80bb105a20ac41488270cae194c3268645076a0e8c0a28d0b19e64b9c29e82890df64ca435f86c109aa17546728d0508a63a2475c8ea51d6216c4257870d1bce35ec622808726aa0a520a2c68d017620b4413881d0cae194c1db83b5076205141ca933925ce03ac6788ce91462078427982af0e8a252c4a6894f108e2124425896d12ba23642a98c57071a18349a0831306122a340f7814124f51836413881d0ca60ec42c5879b151a49ec082813b02822c4c5bb81ef06960da41cc438d904e20742a98c570c621fbc1c6834b0f462c4c2c5860c8c63209c40e86310bde1e8c58983130c1b041454645538eea0c3425686310f450e56346867107860eec416882b1052195c3268645076e0ed423b87010aa61bec994853d0cc61afc36084d50d6617544528841108e252c075929d26ae20b4413881d142631cc62f414581761a3433883c3105a20ac41486570ca6193432283b7076a20c4973853d05121c0437d93290bd6198c35f86c109aa1acc2ea88a51082211c493894b01d615f44168827103a0514306863d03c20e543a28a34828b337451781e10289210645285eb104e2074484896d095a21042418453253a3152452c82d104e13ac2708ce29083209c94e8c589063153c1dd80ed105a20a4413881d0cae193432283b7076a33c49b9848b01d628c40f084f3055e1d144a5894f108e212c44e892b028a33ac28b85d50bae1afc3e7816d03162c4c2f7834b034d12b63ba933c85530c343d141458bc24c1209bd2ab18d639ac20f8e768177147425680bb026e1dcc0a282a90ca6195c223882d104e0ed41d88d551d023a7420d8cb9106221045dc82630cd6329a420c82d105608b434886b91da520c6413899d005a20c400742a9828a04dc2c18773017612b423b851d104e)))) (q (q (ReplayFast.packedGroup 6 0x34e413882d074619140378123076e074c5c288291a1a20ac68586570c9a0ed41d580d30d9609f424d8c05022a317c3ba826d1c2d04561d883ab05ce000c0918827105a268432983b1058607bc0928a9b24f60434467806926b24a9c9968c6c81a701bc4148827105a34341a585ef1056342c40e83b1075612b43f78c5f05ce0b0c46781ef024a2a6a037c827105a0ed41d580d300de09cc602406f9052209c4168d0d0bde01bc42383b101a620744158d0b12da229436584ad18be0eac1a587ef05ce1dcc678811505ae268432b83b7076a09940478a3501ce03ac019800f16ee0f6c42548a59caa209c41683ab076a034c13e8c05090709b470142d781a620b441383b507560a2416b827d012e301216bd35101a701bc423896d121220a4413882d1a1a0d2c2f789a11056342c40e86570ca6193432283b7076a034c01482d712261b2c33984ad0fde1fb462f87730f5633c463582890df64ca436082e50a9a0f0c21784d519c6229424184530122340451a85db01ce01949884c6b905a209c4148d0d1056342c1a5806f108e25b42f7881d12261b2c3f7877319e212b462f82d70ca619341e782e50a99244e16b80d3005201bc42389131052209c4168d0d0bde20ac68586570c9a0ed41d58c6b09360f0c1e7867519e21dcc2c1853301e62a6c03c91e498d70a241e2c82d104e0ed41d5809704f2301216bc0d3005201bc423896d1052209c4168d0d069617bc4d0882b1a16207432b864d19720b5c67887730fde1b2c630849b05120f147404c618cea0f9a62cc6cb0cae19341da83ab011609e462bc497198e0a2216bc1eb00de211c4648829104e20b4686834b1056342c62b8c6118b2317c3ba830d05ad31860698029105a209c4d0882b1a16195c1db83b519361ae46e38035034201fc6f7931101cd316662b80ed01a600a4037884712da209c41681fd03ee090c12a8c0518b220b441389a10ca619342a683e516ee1ce262cc827105a195c1db83b501ce023c51a4b779052209c4168d0d069617bc40e86570c9a19141d583a3010e022424b86cb0dfa1fb435f85db06722dda62bc1eb00de211c4648829104e20b4686834b1056342c16d8c5f05ca20ac41386530c9a364c2a3886b8ae60c043c741c5905a209c067808f038a301216dc775061a0b6a0e2c02903ee01fc042810d2665034e03788471052209c4168d0d1056342c32b83b7076a03ac51a88d519e2315c3ba8c5f038a023c60281f701a632e4668810d1899034e413882d0cae0ed41db80eb146a01bc423809105122354678865301a64a320e2c82d104e23546788657076a0edc0758a350ca6193407681c510d6153262bc82d104e01bc42388d519e2195c1da83b701d628d44b6889d105234341a585ef103a194c3f587ef0d96315c0e280d310d6113a0e2c827105a0edc1d8865301da05ac54d80f118be195c1da80eb146a07146684c578f56209c4168657076a0edc0758a35105234341a585ef03ba193432281a7012205b4144849b079e32e4626853d0bb23b142d88d00989b209c4168657076a0edc0758a350ca60ec40b58d2500aa2a6a46ac827105a195c1da83b701d628d44b68913105234341a585ef1056342c40e864d0ee6160c3f786cb114e14cc04883c309360a22453c82d104e194c1db83b101da03cc0b58a9a81a7209c4168657076a0edc0758a3501a621ae1e780d581220a22069c66f104e20b432b83b5076e03ac51a806f108e25b44148d0d0bde20ac685881d0ca61934223867d0d66023c0488c05051207dc24d8c5f0d9612b2037c827105a07744158d0b0cae0edc1da888901a6317c0378a9b0b160c4c0ae815b009203b40758a3500a62f4c06a81c583ee023c60240d587620eac173406f8ca60edc1d8806f02ce233c6e7406f92b6209c415882d1a16207432b83b7076a071467c857d00de28d40758c5900e62f4c18887a080df209c415882d1a16071467c857d124e229c4148d0d0bde077440e806f070e0c240f78139170a184431e80d5039501be4ad8827105a034c62f882b1a16071467c857d103a01bc467879e86cf0b0c64c406f91aa07744148827105a34341a5881d18ae0e644938653076e0ec41d5816b00de0d9c01482e686cf4ccc1db83b10ca605ac0678827105a268403f9331104e20ac4168d0b0afa20a468685ef03ba207432b864506ce2e14308836b0c7a310c27684e70512338c42580bd08c610bc26b4367905a209c32283b7027207bc1af83671932310c05c930a80df0edc1d8865302d601249998827105620b4685857d124e21ac4148d0d0bde07744d0881d00f201bc65c84f10c7a4c1406e86111a0202845c292fd031e003a0e2c827105a034c62f895b11aa20a4686834b03ba20ac685881d0cae0edc1da813b02822e140f7830906d20e640e288cf02c204340758cf1146a160c15582a70f462f4c602868d109d0716413882d01a6317c45381dd1056342c32b8653076e0ed41d8816b189a315c51a807301ce316435c80a11b6206840e24c57905a209c15582a717a64a746024c4d905a209c03a8079146a0aac5e940d391aa229c4448829104e20b4686834b03ba20ac685881d0cae0edc1da8775061a313454d8c570c5a15f42c38cf91972373c09d8141170a07bc1b48399039602840738a35105a209c32983b107120aac0698bd30396) (q (ReplayFast.packedGroup 6 0x195c329864d0c8a0edc1d883a302da074c5c2816f02e2326468085d70f3a2a6c0b388cf0a7a3a0475a849308f60a22069c0b300de048c4148827105a34341a585ef1056342c40e86530c9a19141db83b107461dcc2c180d902da074c5c281711a02176c2eb87ab0a121fac4b88849122a14c407680f301a50366413882b105a342c2c188291a1a1dcc059806f02460d2c2f781dd103a195c329864d076e0ec42da8a9b02ce03b40d3889f11422124426891512ea14cc3f783c30926120414440b380de048c4148827105a34341a585ef1056342c32983b7076202cc0b6810b0092036467885b5153607bc0b345b58b06077418980f306cf057c4b781a683df209c415882d1a1603646788583105234343b9810b0166022c0b6834b0bde07740cf89a1103a03b401381a7001e046444e806700d2211c5e98c9b12b60c443d140d9821602cc416882701b234042e7808b00de194c3268543024620b441389a10ca619141db83b1074600ac00780330072075c2bc8b8519f2049c54d8167119e20c2085c82d104e02cc0b681ef021633c20f7c827105620b468583b507460eac1d8806f02464a5c54d83130b16195c1db80eb146a20a4686834b0bde077440e86530ee603cc46a81a7108e227c444895b1092057c3d1891500aa1a342998cb90786113a085c827105a0ed41d183ab076201bc09192971536195c1db80eb146a02cc06c8d010b9e022c4d086530c8a042c00781ef0b6a014c5e98a8711ce1a7c2bc836719f2049c5c245b5904e20b432b83b5076e03ac51a806f0246194c51b809125ce0a220f7c827105a0ed41d183ab0762048c94b8a9b0cae0edc0758a350ca6191465c8cd100aa239c6a285790c6234f2085c827105a0ed41d183ab076201bc09192971536195c1db80eb146a02cc06c8d010b9e174c0858cb900aa35643b28d448217194c32683d70a850366059808b00de048c4148827105a34341a5819f134220ac685881d0ca619141db83b507620eac1d185a101b218b4303860b0c0a338c5c28cf903ae02fc26285790336003c28c8bf502164a5c54d892106261a3433d87a10f1a256c161884718be23243ba80f105b1042e329864d004e00ac2a640d98b4202cc045819f03361684059808b02da01bc091882d104e2684329864d076e0ec4085816701b22a6c07880f318be33c4161933708e607bc245854c88ff09cc37e410b8b4202cc045819f032e05b4228806f1052209c4168d0d069617bc0ee89a10cae193407681a711362284428884d123e25d42da8509021607bc3318367001e00b4017849b0af90d9e322812307460edc0eb882b104e194c01f85790f1507be322806f02460e8c1db80b30116067c0cb81d7105a209c4d086570c9a11cc23a849b017e0f4c007410b8166022c4148827105a34341a585ef134220ac685881d0ca6193436586c10fde11cc3b9848b0a8633c205dc6cb017503660378123105a209c32983b70762059c06c8a9a81a7059c54d40b380de048c4168829104e19141db83a303a62e140598d0102e2182c0698a9b024a07bc06c80f118be042c6fd86c70f99042e4148827105a34343db836681b3209c415882d1a160c4c2c588291a1a0d2c2f781dd103a195c1db83b5034e22744238889124e057c31e804901b24dba069c827105a0e8c322806f02460edc0e98b8502e2194c1d8810a816701bc0918827105a194c1db83b10166034c54d810b82ce233c6fb40d38166209c41683a30c8a01bc09183b703a62e144148d0d1056342c326812719f2042c0698cf10a26176436387ce8217209c416882b1a1602cc4148d0d0f3a33c4069c7731bed02ce413882d074619140378123076e074c5c283ab037205bc64c80b319e2042c54d80f301a5042e4168827016633c41d1864500de048c1db81d3170a05bc64c81b90ca60ec41d5816701da034e23f87ab067102ce413882d074619140378123076e074c5c2816f1932194c1d8879d1536059c413882d074619140378123076e074c5c2816f19321e7454d81b5119e042c05980891b1d02ce413882d074619140378123076e074c5c2816f1932034c4d080b3001d1e76413882d074619140378123076e074c5c288291a1a20ac685881d0c9a162c1898127024a33e40f785130bb21eac27187751601138e1a585ef0fd626543cf447f9052209c4168d0d069617bc0ee882b1a16207432b83b7076a1dcc2c187eb12da25c442388491112249c48a863d0a6611fc144845f19c6139c2718a35197203ac3ce807500922f4c54d831102bd212e289854287a720b4413802f00560f4c1ee8cb919e2229c626457d87560ed4139882d10520a243808cc71ca9034e1d583a30d8e0ce2059c827105a0e8c322806f02460edc0e98b85134215f4069828908e202cc0488a3481a71144416882708be034c671457d80de06d42be81a11aba212c4678d8e909701bc0da81a11aba000c703457d824620b441389a1076a0ec41d583a3006600fc01e929712420b5e33781158cf619a2069c827105a0e8c322806f02460edc0e98b8502de32640dc81b50cae0ed41d883ab01a625ac4b6897110a2211c424890b124e0454019803d01d64a5c12c8a3515362f4c5188cd0822b20a4413882d1a1a17bc0ee882b1a16207432b83b7076a039c6b38a35003a139c000863d0962210c2be8587247d) (ReplayFast.packedGroup 6 0x28e4157806701ba21c4497895307fa1b2c9a343fd9ace20a44138c77181609b46c340679052209c1da83a301460a4c62340659052209c32283a3076e075c5c48063134a195c6c18e911b8e06d46f7800f01162132031c829104e20ac687806f103a0edc32b86450746019465e84ef0d1e161c1fe8049007200d40eb8b8900c63b4c6c18dc7038614ac54f806100ce28e45ec82af014a0c4467384dd0e0e211a295c1db1052209c4158d0f0b0e01bc34784ef103a194c32683130f4225744b0896312be2544497892911f2223c31e842702be14ac1e180ed0c63153467a40639052209c32283a307fa00dc01c806f1056343c0328cbd0d1e13bc416881d0cae0ed403186b91472019c1578a9f0c621d0c383885189ba0a6c41846319052209c4158d0f0626161c037868f103a4b0a1fec06f1052209c4158d0f00ca32f434783b70cae194c32283b507620e8c0748a390c620114021816903ae2a7c5c480551a42352405183fd10930a6c6234631909218c2426cea909ae129c6734849904e20a432b83b5076e03a451c8065105a20ac32283a30d720ff426e883104360a6a418c829104e339c0378c470e1a20c2318c8271052195c1da83b701d228e4037882b1a1e019465e868f09cb360c0688d4887fb20b44158a8d0d7101964168829104e195c329869f1472139424e83fd00ca212422686790c624b22424c4e500ca1c1c037882710521a7c51c84f3055e20ac687881d00d601a45ec8a9f0d220c442c58847a5861d0a318c27f105a20ac32b8653089a111c33686b3043618c4423923501a234c2423c0d11a7918c66bb92351ad1139641388290d3e28e4673863109ca4c5c418c829104e339c4168c470e6e029c6c544e59052209c67384e50c621a7c51c882d076e194c32283b1074605a40eb8a9f171202946908d8b00a61cdc5418bd889cb18c403784e5104e20a434f8a39055e07844158d0f103a0edc32283a3009200d403581d717b22e2434880a50e8603743e9c9530f3b24bc438469f876e195c1da92028c63000c0048829104e01bc41583b507461c1c3868c470536088c020803724c9019632b864507fa1372031c82d10560edc32b83b501d2019403186b88b6b20ac413867b0f1514ce51c850b17b114c6240849b19ad0f4e188831317b201e454f43c589de1a3c2c38be0872b155467e4391905a20ac32b864509b6135c33c83fd0d610d9e0378829104e195c32983b50762098c2268bd905b70e5465e41ef80de20a441386cf011e2c8a0e2c3bd005610bc1f24187905a20ac33e86b281b3036458e8afb02ea2afa06cc0d916c605c4649413d9bde06846d84121877a473205dc82d10520a2438080ba82171a441888103a4b61d1206cc17302de2e0206ac82d104e034e34187308177209c1da83ab04f202ce05989d5012e2802059c09101262b52037c0b301760edc413882d0cae19141da83a300de00cc01b803501ce363c0eb8a35170a028c1498c4280df0eac32683b7104e20b40378b1f036202cc01380bb035e20a468689a1001e061c62c930d19323b7c68087b71dda1afc3e940b38166209c4168657076a0edc0758a35017619341d5806f163e06bc0d889a10ca635540688d8f010e034c54d805519720354001802f0926126c22386c1098a11d40c280c481ab209c4168657076a0edc0758a350176355432683ab00de2c7c0d7808701a62a6c0298bd3016606c44d083b1001e00f4509839104b1034e413882d00de2c7c1d5864d076e06c44d086530762034a059c827105a195c1da83b701d628d405d864d075601bc58f81af0362268432983b11aaa03446c780b3010e2f4c0298a9b01a749ec081813d001d02ee1d5864d076e209c416806f163e06c44148d0d1056342c3b98775134502ce413882d0cae0ed41db80eb146a02cc1d5864d00de2c7c0d881af105234344d0882b1a164a7462f87751aaa03446c7808701a602ec01f800f005a09ca069c64d07560edc413882d00de2c7c0d7808703620a244d083b51dbe09f4240802d03f23a0400783e90a7a00fc01d883081670a24416882701263012037c827105a195c1db83b501a603ac51a80d5104e20ac4168d0b076a0e8c1d583b100de048c069929715360c4c2c58657076e03ac51a80b3105234341a585ef02161dcc3ba8cf118be036496f8cb919a201540f7808f01da4bdc602410b8cae02cc326849307a6125c3658827105620b468583b507460eac1d8806f0246034c94b8a9b0626162c1db80eb146a067c4148d0d103a3554638815500aa014c346808f1b6e32e45e98c0525be213c09040d39052209c4168d0d0bde0d2c02480d319e203640858a9b1056342c2c5831303de03c462f80ed0166268432b86530c9a19141db83b507620eac2a682e7005619d40e2828907ca024421783c5146a4ca4073806509aa003c67180871bce378c2528df2838b20a4413882d1a1a17bc1a5804901a633c406c810b153620ac685858b062607bc07686530c9a03c462f83b10756153401582e71342195c1db83b5079e071451a80e70066003c0438ddc83df07741b3410b81b202cc03781231052209c4168d0d069617bc0ee882b1a16207432b86530c9a0edc1da83b10756059c467810d01da317c0d3889f1142212442688cb12ea0b6c3f781eb0d9609f462b40d9816601bc091882d104e))) (q (ReplayFast.packedGroup 6 0x227c1fe804903de00b407680631052209c4158d0f00de20741da83a314720784272869117b201e41218a9f0f2e38c4189858b02be363c44788a1125e254c31887408f2f209c41488471056343c03784e50d222f6403c8a9f048628e40f08065085e227c1fe804903de00b40768063103a0ed41d187990f2e057c447888b125e257c4a9886d01ba22843a087070536311c1438e1a914320a441389a50cae193436588a109362c8c426c09119ad1396413882914720784423889f07fa01240f780ed03d620ac687806f103a13943838743129e25544a888df111a231c4248bd900f22a7c1898b0a90930c4411e44e580ca211c21b8063076a0e8c27282430d160a6411344e59d9e360c4148827076a0e8c2728e2a908f01240f7802d00ca0fac0318829104e20ac687806f103a0ed41d18cbd09de1a3c2c3842511f624bc4a983091b062eb451c807f055e090c3a18e2b0c631c1c272c28710910c26416882b061107be4148827076e195c1da81ef10990c2633e88e083df019441488271056343c03783b70ca619341d581ef03622c8c272842f086e15341848cf51da636dc07b8691011e318c5ec81f7181513964148827075619341db81ef005206c4591804900de13cc067806507d6018c4158d0f134a207465e807f0d1e161c12a813d084a23ec007892f18b2254c9a343099052209c329864d0a9a33d418485250c6239cc1b3c68723cd0c266db8da30a421a1c8f38dac85b70ed41d88bf504c107be4138829076e0ec4329816b153e0194037864d075606c40f78b2301e603c467a8c630a9a19d404780911816335c0fb83cf17b2061c16d4065914e209c4148657076a0edc03280e9147220b441584e506ce19b4423867f11960c2435848cb876a0e8c41388290cae0edc03280e91472191426e829910610c2641688271052195c1da83b700ca03a451c84e506ce229c336882b108e19fc359868d00de13cc1578d0f103a194c3838a9d0e8608644a78c7b12a20c242be896125ce33d42c187a0908f229c41388290cae0ed41db806501d228e41b3866d105a20ac1d8884704b2232633c86b289cb209c4148657076a0edc03280e91472194c1d184e5089a4d6c423867905262a72272c8271052195c1da83b700ca03a451c882b1a1e01bc65e868f09ca229c33a88271052195c1da83b700ca03a451c882d10564d6c46448a7904e20a432b83b5076e01940748a39105a20ac3298447114e32f409b935b0cde23269188846914f194c32b8447105a20ac41488270c9a0d9c35c8ca70cd6126c428d36119ad07be69280d11ab90196413882900de20ac68780650d1e32f43488bd900ee28e403c8a9f00e2195c329868d088a0ff40248063076e19341d588510486211c38381ef01da06c4591808f01e2302c0fb8c6283df01bc2798829104e20ac6878a9f0b160c4c0ef89a5103a057c447892f12a61d044508b2303de02446058cd703ee0f3c631811d19ea1ddc6db48a1876e19341d581af18b2003a428c06f104e20a44158d0f00ca1a445ec868d0a630ed41d883d397ea096a033c829104e0edc32683b1075603b40d882e7164603c463140659052209c4158d0f00ce0f4c03383fd00ca110444f882710522eb451c81e100922284497887101ba14c44aa88df118e253c4a88961111e20ac687881d114e2f6403c8255153e162c0af87a301da1aea298c06f1052209c40e86570c9a1d0c3a288510d9614c473548a7845a20b44158829104e195c32683b5075608ec11e820d03d6211c33c86b30cd6126c13e88a5a6ba335a450c82710522eb451c806700ca227c1fe80491056343c037881d118a254c3a18707108e08341258bd9062208ea44fc829104e01bc1db8657076a227a032c06707fa01bc4148827103a0edc32b83b51b063a4442880650e86227e279884d81ce28e2032c6570ca6019c222802b1da60ff40248829104e20ac68783b10756253c4aa895111be231c4268a9f00f22f64188823d03d601940b0889d9b620b9c16a8c62909b258441488271056343c40e83130b161e821fec06f1052209c15682af17b201dc51c4067809220a4413882b1a1e01bc40e8cbd09de161c03383fd153e05844268ed31b063a446d88631084e23ec497895310a21d0c8dc82af17b201cc51c48519052209c32b86450e0e12bc26e8ce68c6320a441386530c9a0f0c2968630909b019c413882907fa2a7c0b0882b1a1e32f42c3806f09de20b440e83b107561ae4125825500e60b9c51c8c63055e0c3442387070cf21d0c358894f0cda254435d935e908f195c32283b50746214235dc829104e20ac68786530c9a0ec41d582e70a9a14ae631877719e90ff641488271056343c40e8313197a161c02480670246077c0ae83c5911e24bc4b187a080cf20a44138cbd00920edc32283a303ae2e240338a9f078a3b4c6c183fd1b8d0f16413882900ce2a7c65e804900c620b441586b904aa1aec1e28027175a01f21e2c829104e20ac687831300de2074329864d07620eac1738c630a560f146db83c301ea18c235dc8271052019c54f864507460edc0eb8b89197a012435d8dbb07fa359a295c829104e19141d183b703ae2e2416a8d931aba0ff60e1852a80cf20a4413864507460edc0eb8b8903b601bc65e84ef009220b4415881d0ca60ec40b3802700ca1ae4125825500e6) (q (ReplayFast.packedGroup 6 0xfc05c8cbd09de1a3c2c384231a3223dc47c895f12a224a448b8139001e021c0448def035e3aa4591813d034a068431e85a91a0e175c284853d0a5e33d209cc02b006204e205cc42f104e20a44158d0f00de02e434882db17b1060617e82c68173018c01f842f027200c44148827134a0edc32b864d076a0ec41d5818117b2098434580b905ca003c0758087147206bc5918c55109902e66a480631052209c4d283b70ca60ec46d8816b153e05546e382fd001e052405c822a830304e433a80311052209c4158d0f00de0edc32b83b5045a08240c08a9f0a1603ac51c4181876e194c1d882e502d504e641488271056343c03783b50762098c5ec80658d22393a031c829104e20ac687806f076a0ec4032818100c604e409d8d830d1e1a4465e8bd9085e098a09dc82d105619f42168b20827301941b380631ae6363c41488270ca619343cb8d7e80eb09cc20e406380ca209c41583b70ca60ec40f78075086e0aa40b48063027604e2031c18100ca07bc03a8437085a0edc1d888271052195c1da80e9147219341d18b89014602946238ce700c6096414d8187098619ac248885080c720a44138b8903de019432b83b5076e01d421b80e91472029467383f90762194c154816900c620c2154c8271052195c1da83b700ca07bc03a843701d228e4216818107622a7c154884700a62f645fa8258855320a4413882b1a1e2a7c2c58313030201940f78075086e10b415480ed00de195c1da83b701d228e427982af03c219f434683eb00c6207432283a30a120b4c0918571262a056c67e814b110e223c0ea897b125e24644a985590e8618143838d070b9e136a169c8271052195c1da83b700ca07bc03a843701d228e432283a303ae2e240528ce707f216d2154c829104e0edc329864d07620eac173816b0d7615346318a9f055236da03ac1811052209c4158d0f00de0ed41d8807506121a441e98bd8855303d467a407583de06040328829104e20ac687806f076e19141da83b1074601d43488bd904c601dc51c82a903ae2e2405180a5188e339c8db83f90f1d0aa6037806303020ed41d8826300e201942178827105201dc51c80ed07fa227c024882b1a1e01e454f858b0626228440e81e102be223c49789530e821c1c12d868b07460bf414c822a80eb03b40c08829104e0ed41d88e1105522a7c03a8d4904c62fd46158bd8855320a4413882b1a1e162c154407583de06040328829104e20b41db86570c9a19141da83ab074610bc013807502c228e40eb8dc7171206d40528def19ce4b2c0458c5904e6124c3808eca85530b4c02482a885a7060441488271056343c03783b70cae0ed41d880e904c614ca154c829104e20ac68783131a3220741e2815e83df060403283eb1052209c4158d0f00de32f4277868f0b0e07bc21288f912a222341548d19061203b41698a9f0626057a169c82710520b4c631818100de20ac6878cbd0d1e07bc15483091a323524277858700ca0fac21288f712be24a440e83b70c8a0e8c0b0810d020a075c6e38cf516462e240e185e90c790b4e0f7806f1052209c4158d0f197a1a3c1548d4903020c240768d191da63844277858700ca0fac21288f912a2223447d892f11b620741db86570c8a0ed41d1830d05a6057c54f816103ae371c5c481c101ce0e641578a3886133b4c7088829104e0ec41d5889c855301bc4148827197a13bc4158d0f0b0e01941f5868f084a23ec4978963030220b440e83b1075619f4358866d06120b9c35d82a918c50c26415882d00ca19f4358866b0cda018c4148827134a103c208806f197a13bc687858707d61a3c21288fb125e254c4b1856f0302018c41488271056343c4d2806f103a195c3228847004e1e841c987450e86003c63b8cc70e0e335c23184da83df20a441383b70cae0ed4024884e8303019441488271056343c03783b70cae0ed427280e9147218c40c08cbd06121a3c2ae41818302054c31881ef00ca20a4413882b1a1e20b420a84130cfa19bc21686b3045a229c6c78d730032017c42c88d111d20f2c3bb82e518c5229e41488270c62195c1da83b709ca213e07480d11471104e2098829104e18c432b83b5076e13940748a391056343c03783b104c22f64348855d81a2360a209c181104e1574032882b08260fe4427813982721e3a427c0630aba20c6182815088270194345855d104e20a403189a50aee104a0c0c0631052209c4d281ef005a157400786310cae0ed41db84e501d228e40328a9f00aa014c65e8bd9114e1a2c1229367118e0fe441882190302213a463c657076a0edc0749371109f046408b83cf109e02ea453c8271052195c1da83b709ca03a451c81e103de03b42ae81231056343c2c5831302b6223c49789530c62014c5ec8055197a018c016806f09e60abc032881d07620984346842d11421d122aec631104e20a432b83b5076e13940748a3903c207bc076806507d6194c32283b1074605a40eb8a9f171201540298cbd17b215741fc8ce7106202946af812518f6222e10c82928abb20a4413882b1a1e162c1898cfd024e18440ad888712f624642ae48479a72355441488270ca619346a287978a86148467a46319a6a13960f780ed03d620a4413882b1a1e01bc024884707fa139403b807517b22a7c34883111092077c2c58bbf02bd13964238065085e) (ReplayFast.packedGroup 6 0xeac0428005076e19341d883a31cb213ac044808b1ade0a646ee81af0a661a2434392891c7a12bc23f453381120014332865d0cae191423184dd07f60f92275ce59076a0eac36582790cca197432b864d0c8a390c24b847d07ca13ac29783fb09a914be144882d105214bc65f44eb9cb213ac2528e4f027638f2297c70917d21b3c661452b983632b43858ca8810b19ec71c86630cba20b441486570c9a0ed41d580851c86124c23d86fb1caa09e43438e4f1c7220b441486570ca638f4222841909df32945f386cf194113ae416865d1052198c37d8e5505120ed41d18e590e7e12943878e3d184e1a2c14a40858cf6198c1db86570c9a0ed41d580890116039c6b781af09de02142758e59095e1a1c71e44ef8756022c32b80890cf6393c71c86630cba20b441488270ca60e8c231846b0df61f3472a8e670672120427784c31c7a111420c8c9f194a1edc63e44ef8cae191434384dc89d737746b783b725fa393c71c86630cae194c1da83a3010a396414c847f1c361a2c71e84450832139659c8a1e88ff0edc97e83ab0746491c1028b3b15ba0ce40b78c16889706d40578001240a2192042c82d104e0ed41d187370e621a141494083810a000c04144498e2611644828944883b0be416583750291104e224865108950ff627a92d887cf13f42f9865a87a720943a143c58bf61fe20d8c1e503610e5615c827886130ee416e827285b70d2c3f64141805619b462840b982820c6405c42d38ce20f92154c67107d107be31f8643092d05a62c7862109ee196a09ec03b018503c61d4864f076e1f0c3fd40d581aa28441518a3481ab0abc1508c4281770c4c2c5863d0b4a056a05cc59302cd019e013800e80c7019c05c80630052009c35d8e6080c7193432b80670176124c0318089017200cc4148827134a003a05dc063017200cc4148827134a0edc32683b50756335c05d8279181615f404b802916464c440d740bb80de209c4148cd709d602e44158d0f105a0ed41d586cb0e0209cc33986fb0cc61b0405d8a3901aa01dc12a8cbd0d1e393a06ac0671052209c4158d0f00de20b45ec86b30d2204f205dc0b90092018c0508829104e20ac687806f103a0edc32683ab03c20abc06e887110de24bc4a88953111a4d1c3478691197a2f6403c929d153e318c189858b02be03b407881b1164502e60338829104e20ac687806f105a0edc32b8653076a0eac0758a390172335c06a827904e602ec339844f0df632f4360868f027b3aa423d8e7681ab209c41488a48177209c41480b919ae019c416866b0df61b0471c847b1c8502e632b83b5076e03ac03380631052209c4d2882d0ca619341d583a30926126c04486c1017200fc26280c701aa0a54345840f089e19ac9ad847e81731b2c03788271052195c1da83b701d628e427982af03c2019c03180a11056343c40e8653088e32f4347934712a624bc4388e391c7a106c06e406780c602844148827134a01bc416882b103a0edc32b86530c9a0ed41d883ab00ce1a3409d813d0172021c04481af164607740f780eb14720abc27980bb0d964d1c4a9892f10e203740488cd7055205a40b58a9f00aa03cc65e92e719e90aa641388290c9a018c09e80b9010e0eac1db81af1646195c1da882b105a2694033808903de03ac51c808f1816024466b813b0cda194c15482d30d664b9c94e811e8177195c32683b5075609e424b80ba85a701bc41388290cae0ed4031813d0172019c044813b0c8a0e8c33f8679052a13546238ce70e1a3962154c0670cda2e1a0f7c66d08821ae41f286b104aa125c331847e82d3018c09e80b91b6e20a4413864d010e0eac1db81af1646019c09d882b1a1e195c32983b5076203ac0b58d2514722a7c02980550122023c5ec8cbd19ae302c973929d0a5504f641488271056343c1db86570ca619341da83b1075600ac018802f036203ac173816b164628e46318a9f01e236dc692877700aa33d41eb8cbc817320a441389a5001e04f44138829076e0ec4031803b0ca600cc0b48a9f007a019c09d866d105a20ac05c82e90cf61acc35885b5045a10542a781ef0552061c6de81551a610aa66e281551a7907be6cd8da7030f4c6c10a413d876e0ec4031803b0ca600cc0b4803d00ce04ec336882d105619141da867b0d6616d412c857905ca14f408e40b980ce20ac413867b0f19019e41488271056343c4d2806f0cae194c05c8067027a1a3c3488cbd17b21134035933a827b019c05c8829104e269409e8db1005e003c0318829104e0edc32b8653076a0ec4019803d00763524226826102d232f45ec8059153d04f64138829027a019c05c8063134a195c32980ed061200c4630800f0066113209ec06700c620a441389a5027a061c1848db10062003c019803b266635246e38155153d061e05c813d1d22019c0318829104e26943298645005e14f40078ebd0076371c2bc8394827b019c05c8829104e20ac68789a500de195c329868f0d2232f45ec844d07ae01ac00740678172018c0508829104e20ac687806f076e195c329864d0756021c0d78b2303ba393c3478691197a2f64226807700920ff403c8a39153e13cc189858b01ba21bc4a8888d02be03cc078806719ea318c1e781f7017504e61f183e70ce2125a05cc3c300c620a4413882b1a1e2694037881d076e193432283ab07d6))))) (q (q (q (ReplayFast.packedGroup 6 0x42405080850cca198c32b864507fe13741db8a010d3f191432b81090142137441383b507460a4c4d0890b186e20a461a867b0d3e38aa201c1091c7a12bc72c43b780ca198c1db931d1c350ede08483ff134202841da83a305260eda1ffc1af0cf2393a0d7c68d076a0e8c08480a10526019404286650cae194c32681af0d0626841ff41af80ca0ed41d1810901420a4c04286650cc6195c32281af0d0213744d08a0712f506be34683b50746042405082930cae191434084dd134206bc4bd89d512150ffe44f840307fe003c28b83d712dd214674c873f1d291d0e41688510e861a543488ca88e8720b44158cdf0d2632aa34fc10912160194331931d1056209c7488ecf1dae3aa43d7845d11fe25a447688b707ee485c2a782e90f1d0ede33d81af8c8a195c08480a109ba0edc97e80651056209c34f889f1d9e22846f781af036a21ac6e3469f8c8a195c08480a109ba0edc97e80850cca194c222844d114a00ac007869f0e8625ec59d8def036a371a3a1c3b70212028497e86630cba20b4413890b2436283425787431bc637140da8b44941b0edc05092fd10523ba46f98dcb1dca3b6c0da87db1685282e11b8214940f242c500c5cf08e927560328663134b20a441385cd0f99265601283cc80cb1a1c032497b905a20ac5c88c330d2230c249fc06f19ca1a445e2491f927e3b5a48bc5d30409244e12d8261005200e400740658d12019245ec037001d228674884af1d9d227e41588bc90a320b4415889e81d3174c3e640658212194c32286810cf603a43c4857905962284032891311e60cdc42849139c4612bc7174851922604242578ec10eca3ba2032c109134202841d183b50536191432b84dd105a20ac6188c3300ca2e42074c1090d02268405083a3076a0a6c322865709ba19ec331882b1052209c1db878f05d20c040eb80e910a225ec3e7891f122e244a48fc82d105620a44138c31186e30cc61a8c170f623a8476b868f123d25ee08486810cf6191432b80a109ba0edc1d1882710561e3c18081d701d20b0c7308c0d1c7a245e257891691e70eac1d18205067121464798e2281d30284416882b104e0edc32b83b5185a30e461e8c3b167a1c240528ecf1416214434780e900ee3072485c99512f63a6245ec8bd12162e643478b8e934720b44148c310d9e30d24d0ce1b050e3962450c0850cca0ed41d8825b114209824cac4ab095e3a224bdc4a71d6125be22780270a9925b675087611d39257648488ee929f1dcc5e349418ec23b7a49fc7611da5244e4898ea092431274465452b905a209c295491fa466085a48ccec90ec63bb248bcec10aaa372a484c957128123e68e188e291cf1b3414448bd905a20ac47c48a7842e20fe000883f1175227600e81f0910f3394619870b19bd04260848689109b209c33188290f9e0ed41d883ab07460e3494447bb8aaa232a39cce2f071b0cdc1024109910e1a046b786871cce39644158827076a0ec41d583a31c7a19ec3448e4f052a4a24084878f05d20c046e1884d1c9615540428665105a1eec39c838d113a1c2c48b484d810a19941d583a311ce1eec39c8339113a2134384870b1179213644e882d1056083c3d88ba9192a1a54640420f905a20ac414884c82131a2433d80850cca198c41586530c8a0eac1d1854f0f120b2c19c81090af21eec39c85cf113a229c23a849d07ee23bc4ab8941041e24244858712841f20b4414820f0e162f443d78bcc922f2f2c67b8cb4913b20ac413806f193622743498cba922b009c17349138eca3a321c6c851105a209c47988bd093a0fb41c68709183d23ce6de85551c4d22f610b88bb117a248c46888f3128e0fcc389868f0d2647e2428c82d10562142485c6910d263082484c829104e2e745cd87af172923e661f8b970d2a307a473c6650b9e146a084c085039a00ec084813c91c3007c1e4485198762e4c3488c3880d7096c130806b10a123562da882d104e321c3858c88919f153c465c3f7118f000447689691065229e416882b114e31d4633869118d1229e416882b17462e943478ba0914b021433286570ca61114226802b243d2286014921e910f35bc34086891cb2390c0428665105a20ac32b8645076a0e8c14a867b0d0e393c71e84d5094a1ce43dd8887111d04263328085001e0edc32983b1058e0524084806d02d5221e443870b1782337c34a8ca8913f2f045e1868f17652276415882719362f5a447c82d105630cc618868f1835221e415882719363392438c969127d21be24e845c90cb490410b48518052003a427c54f07ed21366848bd10d2a32da3ddc0850cca195c3298445238a11323dac7bb0f6a018a423cedb094a3a52418c7ad19211e5e75c87778ec23ad23a1c709141e02945a0470f88320f2235dc243040d18c623e8ee28b6b1c3c386806e8b4b281c51180a913bd156627589e101522832275c0a5014e2cfa0d7c82d104e2dd45b8870b16750216331865d105a20a404281af1caa1bec24584eb011a15642bece670ec239822aec7651c9515663318829104e1f3c0c987cc89d713ac3448e1a8a670b9490844eb8c9a021c6ee882d0cba20a433181af1caa1bec042848b1c861a0472c84771056195c32282051cce176c2d9845b11fe25a4476867b0d0e393c71e84d5094a0fcc66c868f19b511fe6658cc90d9e2fb20d7c681076a) (ReplayFast.packedGroup 6 0x339e2ca858d0815338e6b88d730cb533762e8851899b7231c1f94cd7882a1ad266ac4a508b1334631384d490c321844834ccb8c764b5a664c479079a116c663c51d0b42146265ec1a1013e217441b4cbb85ca0b2265cc54f196b147428b4cb38cf219a2656c5d10a3532ae1e09310994f20ec44c8178993f0d5415883b899371a0c2074c998fae1f3c2fa8c4c992b37ac6f483b8992713fc96e4c898a424072643c2e1172d320600091eb23ad31f615d875a98e319fc6384c7b9f26106c7774c7985d2085263ac7e70bc22372639c41b1e3d31c6122822698df4ab44044b9188422e425c3c02317522e1a636c66f04aa10dc35a4c6b88b21b443894c6980323c8a633c65d081d2f5e2208bd698c315c4546841109ee3182631c51d0a313186208851b086630b262fc837185624045904c5998b2006400a900e98b33c9c0118f0698af146428b855f185931563eb87cd06a61ff2628c5dd079931361ac87fc988f12ec218840e92cf129c4b34c43805611dc1f1496792ce0fca61ec27f042d30ee28e8c3997520f32619c53b0a312c8620a8b20986316842a7851a985b16e42e1865a98572ea41e44c27802a20ea610c73f0d3130760228bc2983721844744c0ba37e1162602c02b085e4b525f0c31311b92f7e214840e97b319f4216840e970b08cc5c24bd7805628425e9c4f507c92f0e33e8bc2979b005c9224bcb91520e625e2c5a108b92f0e2168410977f0eec33686689767009c0404bada3da11625d4d1eb00012e9600d92449747107c1fa4ba188423c725cec4a723e611625cdc155002a04cc440883a973300544214b9786620b22301c67516390d76301835d03612e56409873092b7256c31d87ea97270dec0eb4b9188f200641e44b8981a20272590cb21081d2e1e23c852323d12e1600b81f096ef0ba49974933865224ca5bac0d1002620dc42e809c96e3239449586da968b24b44c04b418e7a1b5259ec67507d12c8e33a803107d12c8624e8458963f0cdc1644b1d8062082a4b4c08723c5259e22c895f882a11dc1f24957906647541fa4951885e250e01c807c927711f422c4933859a0b22498c4a707ed24be3a082ad8e0a249a085c2ad02150c261aa830882730eec09c44e39042138a05dc1df0175248e032923485b7208416d44ad904612b247dc82b26111e8e41187a28f43208c3d041a783ba069a403c81f100d202640f88089007207c4014805903e20123cfc8230f3d1fa641087e88e8b20943a2415f83be057a0adc1df02b505660ef815882bb077c0ae47eb90421faa3f7c8210fdd1fb641087ec8e8320943a048d1925e23ea454c92f1151210e4688842910b2344442487d91a221f2430c8d110c1216646888589107248c441485f9246217a42bc92310ad24364a8890c9237257c48d48f792be23da44cc943113121ee4a1887a9257255c49d485d92ae217242ac96910a924a64b389328c7b24c431e4927925618f2492c9290c79236e493863c91b3249431e439991b60e62417c8d90731000641780009087210c000483390660002585c82d00ca209c39841c783b6071a0e4c1db039103760f080dc8397076c0e54b018d8e03a21fec61b07f90f1641483c495f700c463042d387760b4a56ac34f25d10aa61dd82a8953f20949a34a9d80ca31ba54dc3bb25f12a3602193149507019454e4a3980ca4d8a51bc3bb25b528d62ca92e6946307949864a1389fa4b7a508c3bb254d283e2da924e81d707a407540e583d203920d6c1e503590f961dd83e481cf07a407341ab83ca06aa0d4c1e5035111c61df847083af078c0eb41d383c6074a3aec82d0eb91d6e416875a8eb320b43ac4757905a1d5a1f1c3bb07c50fa61dd83e88a2f0f0428b451587821452506c82523710f861dd83e088230ef4208440d877a1032207c3bd081d14661e085188a370f0428d446d877e11b223ac3bf08e905ae0f3816a82cf079c0b3446f877e11ba239c3bf08e5281e360921a8ffb20a43fe47a990561ea20e8c1e303a107560f181d49037209c40d47fb90521fea3fcc8290ff11fde41487f68feb20a43fa41418776050205cc1e70171210603288409183257c46048dd873218f496288dc91a7234c1cc48df8732237c46e4a018d06134401f930089bf073499544d9850e43fa14ec4df0c86136214bc297073e0a7236bc2650dad27568ea88ac934700bc007496f80ca20ac413878a922b1114015844c922720ac413806f19ca1a3c65648eda6960fd245bd1f108b920ee41d8000914b1d9c3b78c5a914320ac41380650f161e343298645239d21ae9a683f290cf00941e5484d842a1a7e17482c688071d9475243ff8ece3bb21e3c06f105a20a464387b119c108863b08ec4843f019433440e99052209c07441af88320f1a084c0651056209c3c6878b05d2153c43240859246219a035c027243d01960d780850cca0ed41d883ab00ca19fc110821f001e0b1c0fd891504c501960d780850cca0ed41d880650cfa244a032c6810806042434089a10c8a195c05084dd07460ed414d8065035e0214332866307620ffc500869f0d1a01ac44743ff82121a044d086450cae028426e882907460ed414d8c35104e30dc331865d105a0eac4268339182e0ffc3d886fd17be268c77143ff87560e8c4268339059206bc0fb8c78876f2dd40518a2e835f1a2434381af00ca)) (q (ReplayFast.packedGroup 6 0x33845e087750da6314c95b8bf69a1f20b45dd8cbf1a7234d2604c0750cae193424b4bd5905a20a48fd47b98d1a0edc20a80750cae19343dc8ea1083e3564015849707c925b620a896d181235021ffcd4d0d1a1a3c1db841500ca20b44158829104e1e2c6ae87b917aa343c1ff8cfe9abb0194413882b0f163534347882d105222845fa8d310fa233fc19b8767040a38c2698c3b7082a144c2e88bd5040a34c420c8e228d7700a435d4d4d9a9a35461b391c89a9b0ef403286950cd20edc20a8a0f10560194413878d05d20ed41d883ab07461b0c72c8d4d093a2fd422e9289241e23fa6a6c68d00ca1ed42079319183d35263b38cce9a8b1da46774d3d86ce489c75f4d0380ea195c3268e95092e340a3dac065076a0ec43da4d35894a39f245fceb908f23a123dac40f007222fa1dbc3b700de1eb43da4c97807e103a5eac0750cae193424b83e08f6b0edc3468415041e20a44168bd50f6a325a5eac82b00ca209c3c68075076a0ec41d58bf50586096c130802904f2082a1dbc075076e2f544a04d03882a01d420c841f1cf63534604c02b07c92f5634786cf00ea20ac41383b507561eb413c8c088eef0d9c75f43b78eee1a3c20a8bd5076e01d44a043b7905620a43d5868d00ea019441386570c9a34d46698491076e1ecc6818d0f0f1534d623b84791a6a34e653e83e49a6b1d847404a7d876a0ec453e43b787760eda698ce1f040a3a12695c2350425349617e814897ab10544158829041e1a4c3478bd49a3300c40074caf85aa07ca543c8e11da52116012884491c30d9c54340798d2232ba03ac07900ca23841e086690ce201d203cc079076a0e8c35e8bf50529245632b86531229343e32686450a261752470cbf511c22282686d243126d342e6e182fd2475341617482cd058d33de3e787cd066e175a672c6bd0cd1238603c8065105a209c1da83a3052a0a4c35e84d10e6101d6672882d1052195c326849311c201d2672c0790d822fd466cc065105a209c1da83a3052a0a4c2658730988349241e44b01845a481a400c3b5074600fc022829a80f301e440086c1188220a441383671d8a1d945fa8eed1c621f3c58088f2988320043608c4100f131165fa9288988320a441387630ec228643e685cd122e30fe5fa8e26986f1d8c7394c23846a085260bc8b103e1212e329864d109530361438212961f00e42084a8b8072019a543c7631d79281e1fc878a900320045038074945f0d9c2eb4a198ec60d9c7644a07940e01e41de80650ce619a435f8a0f86ce2462503c0790abb0d9c2ae4887940e20b44158827110d200603c83bd0ce2019433486bf06ce200477687651d89247e3b08ed690031d843b18ec88a571c2462043b78cae19341da83b115f6286409c407980ca247c03c866b0a560edc1dd8668876f0edc4009312934320fc10a488f9216223a4bdc4a510690ede03c866b105a019441586b1123e14ac22083b7082a035471e83f31a6a24fe47a80131085244e25584a51aed23561da83b107560e8c71e8d6f2512223e4d089228a5720ac41680650cd61acc35886570ca6111c12a8074878f216447a43b7923e390a0a2c013248901e60328145077619c4334891f00f21afc3cb40799002396403c80d5894a38f203cc1450ce20eec032928b1226051432b86531002191448f84d5111e14ac226802b0776019441588271c9e399c03c8c23134235bc01983c7127d01e6733852b00ca209c32283a3150e01dc03c83c701aa02844d083b704560bf40eb40d5905a209c06a8a0f00920eac1d18d6f018e25ec0438361067223521e3ca0f105a0eac1d1870b0f5e0f1c6068cd892f720ac413881d0c9a0eac0378ce5145e2a2c0f084f301ba0c4c2c5886d0f3a2ee41cc815f069603b40d88b0e9227051432b86531002191448f84d5111e14ac226802b0776393c4bd8a871226399c4148c35104e30dc1d583a30f621ebc60b8c2f181b0ce40c9800e9227195c4008645123e1354338882d10521afc37e8e61253a3032447c91f0cae200432284d5082a38f42528913111e393a489ce4f0cae2004322891f09aa283c71e84a5082a05144898c3f0f5a399a61fc671077601949454a078b6a20b44158827187e1c24622496d9d523a2420c8e6e91c319cc37d47b99d423a1420c8ed6828b194c32b84451002191448f84d5028a247c4008e7d1d623a64767841908f62384414882711ca240422d85a10f663ba435f87cc8f671ecc3dc806280eb20b441486570c9a0ed41d58074923f2004503896d123e39643298657088a05160a2852a984700dc1134c1f913e16d43a1452b905a209c29585b5183e1c24611496d940e1b04032882d105620a432b8653076a0eac33586b10dfa1acc223825504e5247e24e8a070d8220b44148827076a0eac67b8d050ce609cc380845f0f9a25b448f8d0d003a342c99a4d0d876a0ec41d583a31c0a007c685c41900ca20ac41383c911c6341e8ea921907dd34161df86c1043d281e3388a069a0310641e48cfda6960fca67dc6730cd133e66a88ecf046e38ba67bc6c1105a20a41da83ab08ee1c049bb86fa9003019441688270d7a1cca3f7c6c108e11e6615784f3069617bc0ee897512a61fb43f787410e8a1e644008398835706ac9798357023933d62fe835125e533ce2f885da99e302240074ceb80620f92674c0450455) (q (ReplayFast.packedGroup 6 0x12441ff80750cde120a211c06f0cda38e2031c06f0cde01d41da83ab04ea018a107c24b0529018e074807500c608b4037866f0cae193433684911dbe083c73d43ff905620a46528bf2841f01d47098025105620a4241920708f622c45f98bf105021dcc1e6406f80ea083c33a806f0c1a3b2a188c82b1052334c3678bf0844320b44158829199e33343ba8c4e80df018c10781fd0cbe14ac5fa8e6100ea1d843b1806f0e7e3b8c75f931d1c5901be416882b105201bc62e876b1a11083e298806281ab0084657406387fe083c031852b0e7e03542978a8708f219b474087610441018e229806301aa01944158829104e0c442118a071985108e07480750cae19341e88490862320b441586b90a560ffc107873f150e0352107c45300c603541f583ff01d20194416882b1052209c6848ce117a20c443c583f90d7232dc10785871d521e844b08ba7084612a4667442389d211e421144a981d23022229ce6107fe03543ed8221977a2862037c82d10562292031c0d507fe14ac032849d0a5e12ac229866d00c601bc39f87431b060f4464b406f88a614bc24e80d507fe01bc0328221007e103c1e88075105a31dc241847d17dd088603184530cda14ac29784ab093a0354037882d1056359c6c18d8f10a20f5421788bf1a41018e229852b0a5e16d424e80d507fe0194416882900c608843848801081e0f4423e8cce88a701d403784530ced128601283c888a7195c074864d00ea124429780d507fe01bc295868d08a61d0c25084a90cae03a43268075092220b461a88e117762f1c23c937491c301d441683b50756238466286d304ea2fea470c82d105620742f3937508f233344d283110b06346c9b2484ba5822492229c5b5093a0194416882b1052018c110870910023424667930108f2114c7408cff1096351245fc239129e2f3a428c065081e200460f47438e12239a297c0e91aa20356074852b0a5e0354721452f80de0eac1da807504ea03a432b864509aa0ffc295882d105219342978bf919c21cfc3688851198514be03783ab076a01d413a80e90cae191426a83ff0a56193445f86d30a5e12441e8866d0e86393a45fc06f07560ed403a827501d2195c32284d507fe14ac416864d17ee1cfc366852f10a312443368e4e908f009420a83ca8eef14841e54201808a08a2037c07501d219d4337806f1dbe1ddc03a8ecb1d5a195c329864509aa1114423874280df195c074864d251e19bc33a852b105a20ac0378eb51d521cfc42888bf0da61d9c3b78c030402316a45fcea91d6a39bc41688290cae194c326820f088a0d9c75285430a4233ba428c82d105647fc48c406f8cde19d4295806f0c1b3b4c73b847911c2195c074864d251e19bc769882b1052191426a860d19861d9c660406f8cea03a441688290c9a191439f806f08f2214445f8367177a39cc74285d50b5a33fa45fc4790cea3a0407487db117e2ef632f80e906ce33da037c73f00de195c074864d251e19bc33a8065105a20ac413881d0ca624646668bbb06221a546508445177a346c61a8cc50b06179c3cf878b12c646d465f8613094224b261ac6530c9a0d9c2a14bbd905a20ac8ff49a5905a20ac666877319892466416882b1052333c5de869119a514ae32f8ee50ec61d847608ee917ea4c74717422180c620b4414852b186903a64d280e91232088266cc92b0db124663b280e8922f01bc366806281d3209c414865f01d21f3448b40e981d2245e4d2891881d320ac03288270f1a0ba43c5854f0b42269432f88290ca619141d187cf122e03a41948d350af2074c5fa8cd91bae36f469c8d69098a022401f80cc9a7306d40bf8895026934d6032882b104e0c043c640e98cbe03a24a0c9411dc534c60198caa934b197c4d2857c810b02140574d0f96b22d2c0948a5696c71ebc5b14d0786720b2a428c70708a221423bbc0750ec61dda66fc0750cae19341da83ab04f2125c23e852f1cb132a62558e5897ab129c41a488790a239841ff8e43076e2f5424e8e3d08fa221a5eac065105a209c39886c317a932963b38bf097ab1d8473348519cc20ffc72180750cae193432284d5092e2f5423e885097ab2f5472c485180ea20b4415882910a24802443c0651056209c4434bd5905a20ac39f84a517aa337a651ce4308fa0ffa625c73f094a32a2443c4591a0e23fa3dcc075105a20ac41483b5075632846528ca3110e1dd43488be70f72312a629c0651056209c90c4bb188f2221e416882919421b3c65247b9a56e2ec239cd31d19ed0ede3dc8c53076e01944158829104e195c32283b5074648941e086690d8613545fa878b1a620a543e888870e7133de41488270c9a191467b47b998a61ee2681c0450821314e1b3922492db01941de92608f6b1a343da874287ff01d472a43b797ea25b41ff83b7141e168441488270fa20e341b38337040a375c2d78e26871b0e347124483890639525e0c02f07c925b6681896d0cae19143dc882710520ffc2d087cd0d86135434a868f082a1a3403a882d0c9a3ad474e8ee5083212947408bc1092e34e24b6c8270f72195c322882907fe16843e686c309aa1a3c4b68e8918122f54416882908a635224b6c6570c8a1ee4413882907fe16843e686c309aa1a5434784150d1a01d43268419083e314c24b896c98a701d44168829076a0eac6048d0f08a6) (ReplayFast.packedGroup 6 0x18c616421f80c60f9a0b4c06302d1086e031830883ff018c5b341f980c6196a032c3b900c701942be86c7077e018c10f407788ee12742384075816e2dfa038c17115f101960328a3900e101966e1828900ea20b44158829076a0eac032807703f234243688279180d07e6144807700ca01d4416882b076a0eac36686d304f2300a09dc61706de4bd203bc6570c9a01d424b828900ca04ec03b806300e225b4416882b199a09d41da83a31cb21cfc3858e4f18524d6c14a412d910204b209dc065051201d4416882b0cae19341da83ab092e09f41104065824601c403a86570ca619341da83b103f2019409d802f175e00ac01882a302ce125c0758ca3090620b453789f517de142c5c540659c8607fc0fc801100e20d9c0328e430436317c61b8e808723185c1b788dc854704ec53e41f983f20a8a102cb0716da05bc64141f980e201dc0fc808700c625b432b864509b635bc1448e431952337a0fcc64d00e220a4413864503f228bc3e841f9840a01c41de806300ca19a43e583b5075601d413c82890cae193424b81f900e2390c6ee85af06ce30fa1c6caa3166605cc59743118a26175a03bc077141e01c2151c071077a086c007428980ea34f40384275922e0a220fcc82d105207e45f68c010d9a2ffa0fcc265105a20a48e581f8826f00c410340778aba01c603188871c9e0c44106806300ca20b441583b507461acc358822d082a01c413f82951c7a084c45d9251071a0fd2038c13700ee01c432b8063105a019441586b10ca61acc12a844700ea209c13a849d0e6e1b245df42759c8604dc03b80710846018c416806510561ac420a8e3d1cce37741f981098b6622da03bc311041a018c41688270cae19141da83a309ae0a4c39b83b707222352038c3ab076a01d413a8311041a018c4438e4300ca20b441586570c9a0ec40508071076e1acc358807704b20124220849103fe120c5ee89f505122fbc151870b09e60f4c3e980dc80e30c44031888704fe01c420181091d21100e03189231c7901c64508063110e393c09b8311041a086c0318065105a20ac3268645076a0ec435986b104b201c465588f30bb60eac1da807504ea0c441068e4300c60194416882b1052207432b864d07621acc358807704b22a74220849103fe120c4fa8a6f17da0a245f18bf117e62fbc0f084e7055e162c18986070bc20d941a088dc826f0c4409b86c30e7104de201813706220814043820d00c6221c10d86570c8a0ed41d184d5052a031c727807780c60194416882b076a0ec435986b100ee0962201c311041a018c32b864509ae100c1db8e3d111e35ba1c8ce431226242c6c5413786220814211808700c6221c10d8407026e003c655866719ed04de03a86570c9a0ed41d58915005200c424b8279026e0e445f34423810e086c0318065105a20ac32b86530d661ac412a844707763462203c0751d9611f472144038d862c2a1dbc063080d0e4632b8653089a01d403188871d96390c32684911cee04dc5d84311876a0ec41d583a31889086e721806300ea0194416882b076a0ec41d583a306220edc4438e3d1caa4a24727803d0d660e446b7821b094e2a0c66f43b786220ed41d883ab07460114944431180c60194416882b076e1ac42018063105a019441583b70d621054359822d062238f21dbc063076e101e4438e4e876f0edc201c40112dd0ede727820d12de101c1da803f00c620b441383a3076e100c149873688071ed41da83b10072098401f86450746010c0eb880110a2227c67c8d8b01522ca21c6c54f263d0c46629818705d22102074cb85002e477a05bcc9102de2c6a031c0b701d2209c414865f06221f3c75c806306ce100a031c0e9016e197c416882700ca018c399827f0e62127432b864509ae3a242a981091c490c4605b865f00c603a418884231af6154c1c64423816e03a432b88270cbe019441680630e6219140508d5109ad0c4607480b70f2d08861888ccc817b151c1f140b78cbe209c05b88290f9e0cdc41388290cbe1f3c19487cd0b4220b403280630e6609fc398849d01d2193432283b507620eac1d182050bae3774944855303aa35bc91e8d0a816f01d44a080bd0c9a191407480b70bb601d432b84970442399c3d981f8844301d432f882d104e0194031873307564ba20fcc82d105211fa05ec075017902de03a80b7017b18c43b0847d1dbd02de03a80b701d2195c326849703f202f473341f980ea0eac1da827d1052120c5f940bd81d201d432b864d092e1eb414440b781d201d432b864d092e19d433781ff051202dc05e8ed31dda1eb448c40bd83f202f20fec93911f907e605b80e900ea195c32684970cea07fc48c8e670fb6395205ec66f123d02de3378e4f03fa07e433a866f01d201d432b864d092e194c22980b70486113c3b080bc83ff11f421140bd80ea18c477182210f721a3c18840b783fe19bc33a865f105a209c03280630e661cc433086570ca60ed41d88261095213440608969017a02dc222922d02ce01f2254c3b50cbe20b4413806500c61ccc1d1829288a708b433a865f105a209c03280630e6609fc398849d00ea3b7c740847908b223fc47e91c323d62e446aa8243042638c2211c07508f639ea1ffc08d001d01be0fc827480c703a4721806f00c6108c73084790cde0eac1da807504ea195c074864d0cda)))) (q (q (ReplayFast.packedGroup 6 0x764195832d19d205bc5be8b7f13c2338c5bd4cf783d207640f281e715e62c6c58c89d314922c5c195832d19c72084189858b055e13cc46f87e192ca25543cf87db0e8118463d58647074220c440d864f07521fec0f181e50d1a338c195832d0fc218444b0cb1902de2df2308cce903d207640f288230626162c3d0895912c2259409f870511be33dc4258cf902de185430881b913a62c3458a82eb05421cbc3c38ad699f31c1c0f481e313c227cc1508b7b0e3e2cfa67bc70703d2078c67b816f13c227cc2738b7b0e3a2dba67bc70703d207944e989f309ce2c5c38e8b0c8fc3193c1d487ab0ff6078c0f28cef16361f743f08edc99df05bc2f78b7e99d3078c0f281e714be05bc524484b90460c4c2c5884b0f41338e38381e903c607640f281e716b6286c6488af314fe323c41085ef0626162c3d0896112c61c144f98c8d0e3a321430a84e71259338632c83b30d564b72418c1e303ca20c406c4cdf81ba228c41748318c9e0ea43d587fb199e33344184cd3824a0c1c5e581ca999f078c0f287bd0f6201d2666c1e303ca1ebc038c07116c1330e17f82c705fe1b0c4068cc30d0a1e349348321199e33143e68335199a186419085910d0a08a4112800300160114020828d0cd215e403285130f5218c433782e6999f1a14361880d05fe49a4662833519861e342c887a9199a08a4112800b051a0a8c032864f1899333634282ff101a1e3493485910f521b0c66283351986216435288fb048e19a4993806525c20efc1de865909ad331617f82ca99870cc418e8359058903de01180f70799330619782c8997f199465bc033262132be18f810d195316640b545838b061dcc3cf4185830a32962fb92f29947051c31281d299430c843d44c9f891611ca64bd3230f6a326a63bc013186d318620884f726013176158827298b71afc3eb4c57a69a0fc2629c47309ea11d2627c7f906a60b841644c4580560f8a620c5f3092d30fe27c875c961f10bc5874c378956493261ac51d023d30b60029320985317cc57d84fd117d307e2e7851a916f1b1c62a446b88d2117c23588b68213129408491c08a6313d41d1851b0a621462604c5351421301e362847495f70eec57d4c03866a300617d82ca97ff100c30d847297f719ec5df4bf9807e031244ec26d11392fde3b28e9e97eb20349934bf183d2078c1d983a10192031401e829497df078c0f380411a492fb632c864f177e19a4335849a97cf19540f4865903ce01ec041802b08892f8e0f481e3007e13140624bd1882a01f25e7cd910ec236325dec41b108b08cc4224bbb9bc2106c6944bb18ade145a5d7ceb70ec23aca44dce3b083634ca0d3c1a7038e060c44d4bad8caa191c32c864f19c6148c6be4b9f804a31025c8c3af0766098c01b825a97172ee446b41c98c2e0dbc0e44b6788ee30aa59ec979100d2cce1a587ea965f1a241144b0b8f8e206a565c85510652b0617f8228953b0b0c0a44a878842106469d431d86621f3a188c31d062a08a2065c5f10c320c42064c0c90012032a541c087039a137c0ca8a7d8bee06c2534c4370072103a51cc2c704f70d34165427784ee0e9c13d4a2f8cd632ca510c4a7119528661d683a5062a0824101867304f1283e040807b0b1e14140fc4a07895e48524f9c2af09e60f4a4e4c3130b16057451080dc934b0ef41df84f709ad25be18b82b3043209824b6c3130f3d18a631481d6929f00d40a841cf92da0b2c0e7837503aa15b44a7496d86f61d0c0ea894f8c3e146a4a0c5950b1a1042138c27104de01921e2c3590789248e1408934923f0224262847092331a2433449178d8a132c238487d90fa23a248ac22906f20c540314085810a2512489c3830c520752485c37d103523ce2cd859715f5239e39888e18e76235615a92dc917f18640fc858f0b1a2bea45bc0310cea2cf42398ceb0b2a186c2f884f703f11ed630c87b4914b1cfc36c48a188f60f2244fc47b175a0f32300c6010361223e2fe81b084a300a41288208910f10841e4459f808a167a442c5030eb9216601e8685052208aa428c20706aa0822420c577029d20b6122867f040e000c1144499808a4c0224ac4990c961252415c78d0f2616443d448298c4e206a413c85911d120763458ce89003055402f47ef8c36188428d47d38b9a146a3dcc5070582039a3dac58f043d1ece255845c8f5b0c6c3d447978be6124a3abc489085607e23a1c37b028e18940eb4739856e0d3c032465b8a5a0f2a121c1e903ce00dc12146579baa06846cc42438052090a329c1a11a45090e121807a8c9b00b40f281e724f9191601781188c6307940f381188c1b13e439082b50eb916d692889348b3f1a2c20745878cc6197438186fd09fe1d722bec0270ce214f454d92d50a2e146421f8619043d157628187568aa704d41fb888511e914c62c6852f8c4207e2295c681101a1e2a285c7c9059513a62e6847289530dd430f819103a5120e04486c708e511fe1aa929a88a715cc28b4423864a4a8a203c30d0eea1e7a201c48b0fdd0f9e1f38091012e27ca1f3cacb01262722075c2c101d50ee611b869b1a1a08521dbc6df0e361d6a1dac59f0f5103ce5348b9f01e62b021d8c5cd0a310eae2fe8518874717cc2fc851886cf047c08c831f24f50c263a386fe85471afc948406380c6327a144c06318c109d60318c568443) (q (ReplayFast.packedGroup 6 0x6960f3812914fe0edc647863703ca2bcc0f48a1b03c62d6c0ec83a90c9e02ec3f4415b834a237205dc2af0b160c4c1a580bb037e06e41cc821d02b502ee1a585ef09e60abc2c5831311ba06dc0d080ba876f18dc09481e714fe079457981e91436078c5ad80db0caa07641d4864f076e0c3c1838bab18ca33843bf8c8d01b213cc3fe8423016e31fc2f78589027518de09481e316b607941d4864f10421fa21dbc129106220141db81e714fe079457981e91436078c5ad80db0caa0ebc0ec83a90c9e0ecc1cc92d711ae168c31d88c118fe18dc5d580530ffa1ea405b868d0d5217bc16d823d191a07ac367827d17c918de0948831100a0edc31b483183c62d6c0f2836f06d203643bf8c64900b07940948af303c62d6c1d4864f06961fa63fe80b68c6f079c53f81e515e607a450d865503b20e642d1842318fd168e10e85890fb10ede0f48a1b05560abc5d58ce1191904a606d81e903c607640f28ce9025205bc19f89e1076e18b431b857f0b12162c5bc8b6916fa138c3be80d909d6156c46f82ab055e2cac3ef8b7a8ab719540f1830f08462caa275c983100d138e0f181e506be0d945a7877f01b10ede0f1812902de07a44f0833f19d207640f283b71656014c155830f0ab603642758b7b104a138c1af8b4f0efe2df4348830f0556014c0f181e507520ecc04781a1071a057c13e888d03d6230c42444e3861e138a275c1e903c627840ec865907661d6c38e861316de032459f84e709d60d846898cde8ab733a418781e903c605bc4f0833f03b2207c1b284e38342156a1dbc1e3025205bc0f489e119d2036c0ec81e50752193c2d183b7070e0c1c1898b4f16fa33845bd84f30efe03643c08b790c1e201c4c0892d0ffa33ba1dbc12902de078c06d81e5076e0d7c1b28b4f01b21f8c5bf81e30efe2df43b384e28fcb0ecc1d082948fc70ea432787fc8c2719641d9871f0eb50ede094816f0b4607a40f189e101b607640f283a90cb2193c1d987e3054e0a84157838d167e2dec1db875b0fbe1c1c390871f16d22dbc06c87d709e2184c3fd880919de2d123f1c12902de168c0f481e313c20cfc674865503b2235c5dc87d916d21f8c2118b7c8fc704a40b781e319d207a44f081d90b460cfc46b8bb90fb22da43ef8b7b11be25dc1d4864f0ffa04a419f816f01b6078c0f283a9076633bc5bf82db0fd61dd43678b49256e0e323efc65907661ab496e47d980aa16c60d0815e8b47078c412882316f633845be45838d8e19a2094c1e50752193c09487fd1635156e02982ab1716057a175c049089904a60f181e5156e0d8c0f489d319d219643ec834102522c64189858b05d61f442ad868d0b060a9c15082af15a22b7c58b871f18f9160e2c583131042076446f89650ece1e8a2adc3130b160bac41081e503d2274c0ec865907664b7458b82af11be25943d0897703ca0ecc32c92dd162e1f6406d81e30c9e1a3c57f855b0fd21fb43b985eb162208141e792990fa9156e4bb896501b6156c3b387ea8ab7162c3f2896c85d720840f281e913a6036c0f181d90cb20bac34687a112b225944bc88df054e0a841578ad115be2c5c63e871f0e0e201406c42eb81b63b8441081e503d2274c32a81e303b2196432783b325ba3b5458b873f055e1a3c36688df15fe08144c18965100a160c06c8b11079e150c16587870a3504a63ec8ce90caa0ebc09487d10f52036c77081e503d2274c0f182eb162e1b34367820515a20cac6ab805500a62bfc3578ac686571964327832b0882126a195c1e907520ecc0f3808304aa09f2175c1e503d2274c0f38ce10d522b1c09fc08300a6355a095c6c30fa904a61a0882103c6079455b836303d2274c67480db03b219641d981e70efe1df4572814d024a0c1c6e8880d0eb62c5c15788d3027e0baa06dc1e303ca0ea432781e70f561fec418832b0efe1df40a680db0b4633a4094816f016e2c540958ae48253078c0f3814d0c9e0ea43d587fb16fe2d3c5bc81290ab5168e0f181e7029a193c1d487ab0ff62d6c6488c8b18ca04ae095855b9b921f6c6e640db8f56191c1d0881b0c9e0ea43fd81e303b2079c2d185b10b560e2c30880711042036c0b887e11a1e2d642bf89251236156a06dc82103c6079c0a681e903b2079455589c715c62bc4092830706d215fc2ad8dc9123a495c3f1889111a6236406d815c8717078c0f287de865720c432783a90f561fec0f181e506560e2c3efc17502e61edc55e438b8f56191c1d0881b03d20794671838b0fbe1f840b889c709e6139c57a871d15d91f7e308858b0626193c1d487ab0ff601c441085ab0b4607a40ec81e50cb20ecc425892d0d1a258c96e879f0fbe237452b8171138e0abc57a4a5783d2078c4ed82af16b90e2e32783a90f561fec03886110c8e0e8440d870714ae0e2a671c1e303ca2d7c0b88af680e3078c0f2807094af07a40f287e102e20dac4e38ad909e61c7c57a47e183d2078c4ed84f309ce2d7438e8b548c23078c0f281e7148605c452b438b87120e1c1c585ab0b46078c0ec81e50cb20ecc2c5884b125a1a344b1895325ba1e7c3ed874116ba05c457a432b8f56191c1d0883110361c1c32783a90ff607a40f181d90cb20ecc0f3861125ba33dc1958b5b1436324453f8c8f191a20841a583130b160abc27987e11122237c0db815b8342056a195c1e903c6) (ReplayFast.packedGroup 6 0x28ec2bf858b156a1df455d412b816e01bc0ba81e503c605cc32383a90c9e0e8430286090b52169c3038ab501b22ac41db81e5016e01bc0b9817503c60ea4327812b068204fe3fe8abc825701bc05b817502e6078c0f2860901b2181c558872f154a0d84391870703ce28ec3028ab50efa2aec189862d03d226f40948ab909e60abc41280db0caa076432c925d07321a34347821d155a0fe4226827d00923a7c0af83ef0036231a094c0b700de05cc0ba81e303ca19641d9875b0252182430380d90e3a2ac2094c0b700de05d40b9813f0252078c0f2865907661d6c96e87e3157a0d042f088210d1a07a44de81e71476036c0ec892d0c7a24944ba88c5112223dc3f581a5155a015421383c306162aec67080830256355a185c1e303ce079451d86550c9e0c4c3b9815f15ce2aca0d2c13f03c6079432c83b325ba1f8c55e868d03d226f40f38a3b075e0ea418587df15762a84189877500a60aac4248aa702be07ac07682e6827f078c0f381e5147616242c58aad06162aea094c06f03c602dc0ba817303ca19641d9875b0fc62af41a088210e0e07a44de81e71476036c0ec862f09ce13c45588aad06561c8418580d9154a2aec1b282a1062631ba037c0b701b607a40f181d903ca0ea432c864f076618440948aab13b604fc0d28ce3062601bc31784f309ce2d745aa875b06561c843fe870701b22cdc038836d05420d2c637406f816e18440d28ce30b160c4c09f81e303ca04a455585e303d2276c0ec806f01b2182431e88910b621f640df8b5100a61f7c59345b1816e18440d28ce30b1607640f181e502522aac2f1813f00de0364304892d12c6260418980db0f4216c438388028b63078c0f4812913b602dc30881e515560694671858b027e178c0ec806f01b218245ae892d01b60ea432787fd03c6079406c80710fa21e6439f8ee680df02dc30881a519c6162c189813f03c607940948aab0bc607641d4864f00de24b44b1879f0ffa1d9c03841bf912216c2037c0b7034a338c0f181e50252263c06d83a90c9e0ecc30285a90b4e181c5ac8b5506562d740df86370e461ca413e87fb1dc23b5403886cf0d220e34334806f164d1de60f183f909862d443478ea684fb0ea4327827c8c6f191c1d4864f07420ede40d83b70c27191c32c84d50ade3a8a0dfc12903c602dc3038b55065618145ac8611034a338c2c5831303d2276c0f28aab0c8e0ea432c864f07421a340df881b0f42258c2d18b5107f233441dbc6c704fb1ff43ea41bf8d1a04a40f18b5d016e18440d28ce30b160c4c0f28aab0bc607a44ed80db0e0e19e43f189f300e2252c1a5863b037e0b6c3b987750d9a1b3c5ab8b4716a609f41c6432b8cb20ecc38e875a834b04fc0f18129016e079419583b7034a18143048b590efa036209fc1e302520ea43278821027d0ede0f18129016e18442c2858916ae2d440f181e913b6079455586590c9e02449a48b52861719641d9830a8657078c0f489db0cb20ecc27984f116ba2d44185c6a925b9069605b81e303ca04a455585e303d2276c30881d90cb20ecc496863d12ea231444881a516ba4b7467086a9164e2d4418787d8834b02dc0f181e502522aac2f181e913b6184406d8655075e0ea432c864f0e7a0abc0d287fd0f5201c4346867b05b61b343678b53071a0cac5ab827d168e0c2c3ec934916a109f61d486590c9e0ecc13e849b0cde07dc1e786b48657078c0f489db07520ecc3bc8b4704fa07ac0fb8b2700a60c3c11e41a583c6079455583a90c9e2ccc09fc7fd16c104a61d4864f0ffa0edc0f481e5016e05c44e3813f15ea13cc15781e3034a036440f81290c16184406d81d900e21f442f08ee11dce1b3c366873f15922bac76a832b19c60c4c2c588dd125a1f9c4b187a2865707a40f289c70656355c02a805315d21abc56143b783d2079405b8171138e04fc57a84f3055e078c0d280d9103e04a4305861101b619541d781d90752193c383880912fe260438283d30d1a08443fd80710bc224b42c587a919c5084636187d6827f078c0f281a501b2207c09481e9016e05c44e3860b0c22036c32c83b303ce1d6c96e87070d1a1f8c40480710fa225f44c089830bc23b84960821119c63384354813f158508460f481e5138e0764189858b0f4624b43f384e711be2bb4150872115b106960f481e5016e05c44e380db03c619641d981a515ea1d6c309871d15b20324051880d1b21069609480b702e207941d4864f0422338c0d280b70c22162c18981e903ca05c44e384f3055e2094094860b03b20ea432783b3109623743488ac30ffa01c45698345256e2b82108c1e903ca05c44e384f3055e2094305861103c607641d4864f03ce1dfc3be8ae3029a2bc409283071b9215fc3fe8dcd18ea01c20d2c5e10ffa2be2094c1e903ca02dc0b889c70c22036c0f1838906de06ec0db836b06d2036456c8ae30c261dfc57a8ce309e62724029804b248a2b0c45d821904221f944068e32816f078c0f2812916b6069464680b706de0dac06c8613183102de0f2812915e6078c5ad865907660694646875b0fc602dc1a585ef0e0e079c53f83b7191e162c189863703d2286c06d81d90fd2036430b88091302260c49688df09ce0a84642872118311fa632c83b30eb607a450d81e316b60764309871d18323214150861509ce23720dfc95b0f45))) (q (ReplayFast.packedGroup 6 0x8460f280b715e62634095806f03c6209440f8d1d0fbe036435f86e7040b1dec33441cb83ce079405b8a49060e2b943bf8802809705bc0f280b715e604ac0f18ab706c607a44e98075042218ac2f585e7040a2c4419681cb01b21f4419f804b01ba2cf4434404b83ce079452481e913a601540258aff18560f3c741433f83ca02dc0f18ab703d2274c0518adf014204ac0e580d904220cb43158af300ea0d04410836303ce29244c6806f0caa0ebc0ec83b30742201c4c188df061e0c1c1898ac715ca1d9c10c87a9080e0a6a0e5c1e503c604ac03a82110bd6081405b8ab703d2274c4c6864707420cfc58681cb01462b7c39787e50de6206a0e5c0b703ca0cfc58680750422179c58881e3025617ac102862b15e60d04410816f156e0d8c0f38a4903d2274c0ec8cd315ca1dfc3b38313105e0e6445188a901ba072c0248055024e2bfc58a83f914690cfe0f280b700ea08442f38b1103c604ac2f582050c562bcc1a0882102de2adc1b181e7149207a44e981d9014a334c572877f0ece0c4c41788a3121a0374024805515fe284c51a845107d612c2196c0750fba3972108c1e5016e2bcc03a8341104205bc0f18ab706c6079c52481e913a604ac0ec832d0f6203640ad8b0d014a1854669821115ca1dfc3b3415b8f56191c1d081e303ca04ac03a80b715e61ec406c881b0e0e26340378655075e056c391846119ed0cb60f280b715e60d0441081e3156e0d8c0f38a49025601bc36581d90fda25ac4bb897911be0c1c1898ae50ece1dfc06c8617100d05be0f280b715e6078c55b836303ce29240f489d3025601bc365865503b218e431984ed09e6139c10287df161a1bc4376807515a6056c3f6897711be0c3c1838313158e2b943b386ab0f59056e095864703c607941d087ab0f6202ee06c871d103502de095806f0d96078c05d8ce902de0cfc2ad80b7070e0cb427187670b16056c03a8cef05b625dc0df812b017605bc0f181e913c233a419f855b016e0e1c03786cb065a056c677807505b625d42d18b6912e61c141b08b3f06be2d3c0248053165625bc34686ad153e1f7a0adc12b017605bc0f181e503d22784037808f071a1be40ad457f84320a522adc1e903c604ac05d816f13c201bc41288210fbe2dfc376815a89d71c7c3ea881a867f07a40f1812b017605bc4f082af0fbe01bc0f282a7071a1bc40ad40b783c604ac05d816f067e33a40ec81e50752193c05b862d0afe162c2c48b790ece2da43be855b01b2237c27587ab0ff2333a05bc1e3025602ec0b78ce900de1b2c0f280b7060e0c4c5a787670efe0364401807519de333c16d896b12f2201c307878116f1200e03783a90c9e1fa662d87f882b702445b640b783b202ec19f87e911be25dc417870503d2078c095816f13c201bc365864703ca0e840ad862b011e02441c682050df21bc403a87df0fda0edc3d580b70e0e206a3f4c1e903c604ac05d816f13c201bc0f284ed09e608143ef87e78de2023c1c647b78cf60a8a2f7c7890cd102ee0f48a1b0176023c5f240bb83d2286c03780bb055e17ba05dc80300ea07a450d806f017617be64686f10fd102ee2f788210fce07a450d81e714fe078c5ad812b00de1b2c32a83af03b2079405d84f30ece1ea4418868d153e255438288df0f6e0c1c5d5870908461dfc63f80d90b12185c493480383d2286c03786f90fd3024464147e7834604aa081c2af09e6040a3f1c1e503d2274c579812b00de0a9c1578ad10dde1f7a156c4f3055a2a7a3efc1e303ca2c5c0b78b7a8f6f0c3c0d188de8f471af4938476782561d9c64740758256078c0f280748f3f0d944034799a42621d4000476783c607944b047098256078c0f28c65169605c457146f380de1afc3ea86890d9b1afc37946378d7e28ba2d8c679177d16160f481e316de28b40518c2e88c328bc3d444078d7a28ba1f7c4cb180d0cae0f481e306550f4e1d983a105261a1414c43b7855e1d02195c00d0016031213ec2af09e624ba108c58b17c104fe406821080df01bc095c1e303ca06646ed4129a412116206dc4211bd902de05b87b70f622e0205bcb6316b501be32a83af03d2078c0ec81e50752193c0f380db016e01bc0ba8173147626f40948ab9104a0abc279812b04fa1c1c09f80d904220d943fd8809157a25fc4bc85e10e0a23641e9858b0d1a1ea455d413f84fa1c1c09581e5016e01bc0ba81e903c605cc4de8129157213cc41281d90752193c0d2832b13e6254c09f892c865702dc037817502e6069413e812b03ca07a40f189bd02522ae427982af104a079c51d80db0caa0ebc0ec83a90c9e0ecc346880d0ff63b8455e85e106821b3c492892d071a4b043d48abb06261a44203839915422a9c1af81f715520bfc12d413f8bc204fa13ec27d0cc6079405b806f02ea078c0b981291572036c1d4864f0ffa1f547708ee70e7e19ec76a427d8256079405b806f02ea07a40f18173137a04a455c84f3104a261c0f38a3b01b60ea432c864f0ffa2af42f0827d01b21f441b28ee11dce1b34384873f155e2ac476a830b0b0a16242c58ab3155a2aec1e786a309221184334430b83b24bd213ec1e5016e01bc0ba81e302e6193c1d487fd157a0d042f0812b03d226f40948ab909e6209406d864703b219641d0881b034a1f5446d86c70c761fb43668497155d06960f281e303ce) (q (ReplayFast.packedGroup 6 0x271c03a86110626208c03781e309da139c2788aeb15da2ba437886ad1592056415380d906de08740ad40bb80de04ac0258171047607a40f289c70c1601d430883130b16208c32381e303b20e840df84ed09ce2bac57686ed00e205743d587af017505760b881e503d2271c0ec86110c1608ec0df84ed15d61bb403886f115a6014c15586cb02b61fb40db89711772057211dc1e50bc2177c03886ed15d506fe02982ab034b05bc31e887301b9056e0f481e5138e1b2c0ec863309da2bac37886ed15a601c446f89770fd902de095806f03d2078c0f289db155602dc11d84ed09e62d4c3f38b5c816f078c05b8b2703d2276c03a804b025601bc32383a102b613b427987e116a62d7440d86dd0dda1f520adc61103c607a44ed805303ca2aac2f1898f0626162c41186cb03b20ea432781bf12ee255431e85ab0c0e0b6c5aa80710ff2035c5ae87b702b1035e3488a9e816f078c4c781e913b604ac03781e50cb20ecc05b8a57054e0a841c68b370de22d4c276823b01ae1c7c3ae40b78096078c0f28aab0bc607a44ed807502561844189858b104601bc36581d9016e0364304815b16a2069410e823b09da13cc2738b5316ba2d5437886ed0c1a0e340388b37068e1fb41b68cca847704ac02581e303ca036410e86091556178c03a86110b16208c03786cb03b20ea4327892d12ea0b6c3f48070843b0ea432787ab0ff233320d2c1e303d2276c0ec868d0d5a06920adc05509e206fc31e40b78096078c0f28aab0bc6263c0f489db00ea04ac30883130b16208c03786cb03b202dc0ad868d01ae06961568b5c81af191c1d080d682b7078c4c781e5155607a44ed865503b219641d9815b16ba1d740ac87070fc21c7c5aa88d90c7a2cdc92a8891037e029c25987d900920fac2268b5082b71b2c32383af03b20ecc1d084f304fa18f438381bf1036012435f826104c61a2467d40b783c6263c095804b0c2201d403786cb0c8e0ebc1d983a10c5e16a42d386070c0a2d545ac80b702b22d740ad881b0c261e1c3c186bf0faa33ec366825b1722120c102822a82b7078c0f28aab03d2276c189858b0caa19643838779076e254c4aa85a3037e0bac5a841598cb20ecc38e875c816f078c317898f0d96191c1d0868d016e1d145ae80d78e8e1a74151881a816f1a3430883130b16253496087a080eb04ac025807502e6078c0b881e913b62d7c4c7806f0caa0ebc0f287a90cf6023c048838d16a61b945f64075809604ac03786cb0caa0ebc0f481e5016e1ea403a80d70c22271c0ac815b09e613c457a86a915d1056e0f481e5138e2b0c02982ab02b603720acc1e903ca271c561805305560c3c0f18aab075e19543d4868d0d9607641d480a1036a028c05281bb15b22bb40d28af5104a2a7c081895312aa08746248159047a03b40f582d105ce2b820d2c67b0c8e07a432c83b30742079c354874701060a6c26e8d270aee340a0adc1e903ca271c561805305560c3c0f18aab0c160ebc32a87a90d1a076432781e710da1e744398bb911ee254c3a28af50d52020c5748d110b12109c31e815f07861774076854d15dd035e1d7865500961ea4346812b00de07a40f181e50752079c0ba89bd1476035c550830f0556014c0ad8ab90d521d1c0418aad1a9e354c2c484f1034a231411e823b03d6084406e886d1772057c07682d505ce2a9a108c20d03c607941d983a101420a1c14d8aa4834b07940f481e3137a13c40f38a3b0b12191c32c879d11a2037421280a107d612bc26e8ab082b7078c0f381e50256012c0ba8a3b03d226f402982ab061e01bc36581d9104a13cc54f894912a625544bc8c49047a007441d883710f621740ad81a501b21ef43cf415b803a0874187892d02be177c2ee921303da027a03ac12b009602dc1d786550f521a3403786cb00ea108c0ad81e903c607640f28611138e2aac57a8ae90c1620942798a9f0b1201544a988d1125a109c2ef85dd037b007c61c415b875e195402587a90d1a04ac03786cb03d2078c0ec81e503ce05d44de8a3b15722ab441284f3153e162402a89530e0a2344213801f108623a406b89270bbe314206bc04b0256078c0f286090c0a03643be8ab4816f078c0f28ce302ea2aea03ac655075e079403a88fb15ed01d6025812b0caa0ebc0f181e502ea23ec55d404b825619541d781e903ca02dc57989d300960aac1578ac70fbe01d447d876680eb01bc05b804b0256079457981e913a60abc3ef80d7054e2b4437586df0726078c55b81e7149226342c5807502ba04940938ae50bde2c5203ac0b700961f8c03a81e503d2274c1538ad100de04ac57982af0fbe1bc458385eb09da0e3c1cb81e3156e1b2c0ec8889177218ec49287ed0c2a056c586416f836a06f431a815c81af07940f480d713a5012e0f280b7009605bc05081e3156e07a44e980a315be02945868803040b0ecc1d0872f053105be02583a90c9e05bc3d587f882df079c0f280b71492012c0f489d302de014c563805515fe01244c6806f0caa0ebc32c83b303721afc35381cb889a0984131868b19f506e61d4864f0ff105be0f281e9016e274c0b780dd10d225e43ce8af303c62adc1b181e7149204ac0e587671392049409381b915ca2c54403878701b1072e02581e5016e2bcc0f18ab706c6263403781d9039608441cc833d15a21b8c37a82051005) (ReplayFast.packedGroup 6 0x30a216dc3bb117d0b462148756817b13d405e42118e0e0842158c31714310ab62458bfe8557004c5c441598ce2056212fc6c1193d097612f83ad04b90a9e3618bf4854310f4604427d8d8e13a211ec66f105908ee33e8c6c843b1a0c623407186ee01c2102c37b1945072e2cb8ca0837f02245f141bb8cfa29a20dcc3830c5106de3458d02834b166c2114175864e0ed20b9c3bb11e503ae28380ea82df19d4675415f803210841e5415d8646059a0adc3bd2549056624581c48257106425040bd8c96194427b80bc820712bc143886481bb0a1c90b871501b3242445c40d786020b1a05dc5f50ff102de158829280eb0acc1bc888a80e31f2430e881a80df19541d786590766098424c844c80971a1c24c40498c8e078c0f283a100de1b2c095804b009205cc0ba80b701b201d4038862b0c5e181c55880bb157a0d043f689730e0a035c40d86bf0fa9035e0f281e903c626f4383871d076e2ae205dc1e303ca04ac05b80d9009601240ba817300de01d40388605156a1e0c0f489bd130e06e435f86cd0cd22abc37a8093071901d61d4864f0f561fe41c5407183c6079409580b701b201d4025804902e6079c0ba8a3b0b1607a44de882300de1b2c32381d9074202ec1c2835f06c22aa4552815900e22af43f68975125a13b42798aaf15721b74275407180de01d4411812b009601240b9817503c6079c0f28a3b0b1602ec05b80d906be2aa41b08aa502b20e240f489bd0d9607641d983a100e2249c3828103155e024c1c686ef157209f406b80dc820701c436581e303ca1bb40818ab882b3078c0f289870752193c2f085df157a2abc0ac872b0d9a1fe20acc6470742206c3c286cc820707940f481e3137a0ecc1d080d70e82037655087070afd02ee0f181e5025602dc06c8075009601240b981e702ea28ec189858b03d226f44c3882300de1b2c32a864703b219641d080bb12aa03741c6833d054e056431985e10bbe177455e8aaf15661bb455c81030e821a343478707155a206c1e786cd0d0e11120acc9770d96078c0ec81e50c7a1fb40388abc81bb07940f481e3137a076406e863d09da13cc55786f1157103760f181e502b102ee03a812b009601240b981e303ce07940ba8a3b062607a44de882300de076406e838d017605662f085df157a1be455740bb825607940f1804b009205d40ec8075104605cc0f489bd03ce28ec18980dd071a162c4c3806f0d960ebc1d980bb157a01c449387050dc61bbc37a8ab9055e0ab406b88dd0d1a2a8419d8aa703ee19a4344825a81bb0cf415388de817701d4095804b009205cc0f181e703ca05d451d83130b1607a44de882300de1b2c0ec83410fda237c4ba82af054e24b455c838d09da1bc455740b780ea04ac025804902e6078c0f381e502ea28ec189858b03d226f4411806f0d9607643de860906ca02dc55e85e106821fb44ba8977125a237c27684f3054e2abc55c86f1071902de0248365009618243de8075025605cc0f181e703ca05d451d831303d226f4411806f03b202dc2ef8aaf0dda1be455c838d055e0cf496940b780de04ac025804902e605d403883650c121ef403a81e303ce079451d858b10460c2a038c1e503d2078c4de84ed09e62abc3768ab8809301d4095804b0c220c4c2c5882300de07a40ec81e5016e182c0b889c701762bd415784f301ba2b2402481a50bc2177c03886f915d501260f2804b025602dc0b880dd159207a44e380bb15ea262430580750c22162c411806f0d9619541d781d90cb20ecc024805300aa2b0c574815900e21b8c37c8aeb0bbe0ab434681ca82b3012c09580b702e2079430881e9138e014c561804901ba2b2405d8af509e60abc30580750626162c411806f0d960ebc0ec83b30bc20ab431e815b0d1a237c131834503ee2b8206ec1e903ca012c09580b702e2271c308806f02b217842ef85dd00e22bac57786e101ba014c0ae8ac281bb01bc095804b02b2178403880b702e207942ef8aeb0dc20ea432787f90bba2bbc0f489c701762bd403a86110d96037405080a3014a2b6457682050fad05760f28aeb131207a44e3805502ba1a9c57440dd83d207944e384f3055e0c4c2c586550c9e0374436879d1772254c0af8a9f01da1a3c2a683cf15d105760f481e5138e195432c804900aa4a34574415983d20794025812b016e05c44e380bb15ea13cc15789890c1601d430883130b16208c03786cb0caa0ebc0ec83a90cb2193c1d981bf04fa0ab431e8ac30e0e1a34347887315d2056403887f90d7e057402481ca82bb05bc06e415b80ea04ac02586110b1607a40f280b702e2271c05d8af509e6208c30581d90c7a21cc03786cb055a1a3418981bf15860abc0dd836b06d2037456c8709009225ba0acc0750b160764025860b104624b44ba8313025601bc365864703c607941d083490fda0e443d5881b01b102ee0f481e5009604ac05b8171138e182c03a86110626162c411806f0c8e078c0ec83a1047602ec56181590c7a24b44488975036e2b24153815d15d61bb40ad807115a61eac3d788dd01b20dac40d871f15b106de11d81e903ca271c30883130b161b2c1d783a907661bbc03884ad15c207dc17380ed02be012402a82630d5a2ba20aec1e903ca024c4e3415b84761b2c0f286f10dda2b4c3f6807082b3012c09580b702e2079405d8ac303d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d720d6c5fd03590de61bc82b500c928b634184cd172903fe0aa801501fd159e021856702d6052250dc52b24ee49a418d866d0f510d86331836108e512b62c684ac884f1b0c2134a19883e336a509c5f10b1a18640fc47b58f6a4b524f0c47b08b51ed61f487b50a31276e30d81f893a744f414390fc9183148446049c98ec6400a4e3c0bf0339263e337916a821f043c300498d811641b23efc01f0fbd21a600a88688e3f007c38f45df8046177a09dc81f02750a2602182888b070efc2c143638d8e0d8a175c2eb1645131633784c4886b1a1c21a477f803e1dfa156c6c1055925460158950911b022c44646e781161b9a1c1c67d07050d1633e834486771a1c19d421f8866087a4c4c8f902bd22be20a88ae930f126c237498381260172493c235124d108e2619322849719fc1258422925f0ef4545490d84aa00a410444c5800e002c48643238112131401f83228f370efc3cd47138e2624ba4c0d2cd12ba0fca4bec6bf123125e6252862e925f47548e183f3125e084a4bbc47b18712236363888c8dcf1b1c3734975836a0a1c37a49738ec645aa4b8c1dd03be03ea4b6c58d0f2125ae86286c1217d258e27f896292cb1adc4b1c2bf0eb5258600f8842921b19fc486495b85d2247a4acc41503ce07a403e8bba92ab1c941154953895618ba4a6d1fd1065252e2d7845c92931d1c35a492f845a335a389c73d0e2524b641f9216925706d40bf4927916607c2298c53103e124963b191589247188c40d490b91d2241c485491f836a246e48d883a8647103c1919300911306d4444883a90e721cc3c5491d803e491248dc8810269209e3638474864706fc2628323123d20060118421046e057c4138800922b1484487c01f0ef1242e23c890a921b31c41228209122a081a1c6c6c50719242e59083c891f745943b0916291ef4524335914691e7437c337919491c316bc46fc47923dd236e4918c2091b308d445448d78cba15dc3c840af850e02ba468c8ff04fe474a462c019084230aa461c4150a3a0f2a40ec27f05d220723eec02505aa14b423d87dc918314b481248bfa2e219ac8b548af88ee1282454c83f1819133e26784bd03f1228e11c8c2091231d8c853488d8ba611ca445c76321111ef61368023090206843de83cc86b70d6c3e74085850e0212224c4ab0891021604292cc911322640bf44358aca10d4208487d86f20a4a436c47510da11c2439c79106fa20a2436c45f0b3e1ed40254869883e055411b805e90cb08dc109486388fa0d02425c47d0eb3007c1a0455d8eb2157416082bf00fd212623c8831804614b461c482f88fa476c430845a905b129c92648258f261eb43c54821894e47d206cc73f01b120260da8807850e2cea402c67322751d7e15386090ea21d7a401c4a708951fbe83a866f21451fb60ee81df01f1177620c85dc8fd345c433990c88fcb1fa433987e48fd3469433790e48fcf4574335915e8fcb19ac87147e3a35219ac8d547e1920e33523efc4810fbb484c43e83cc8fb3217c45847bf803e106461547bd9836027a36fc0210dbd1e861368c148f3f1274427479d84da47723ccc48104da027a3bfc01d0036403a3bdc2d50f311de62408c388ecf09b48e34757803e42ea3a2c01f0036407a3a0c01f003640c2384c5230e111cae15d92dc8e3f120438746e38dc6027238ec26d220d1c26290902c8df3218c05546f5a4f20fca379d0830cd64212377c26104051bb625786eb850e112a373c5d308e91b8e067807e8dc312bc46546df85aa47722a9c2e90aa51b7640687328d9b0b340f946ad8cbe197447346ab846a31e2353c763216d1a86113822b062e098a2dac3f30b6a3082298c5310db11a463b191928c7b005420d865a8bbf106c29185de8c731d8c874463588360fca319c763207518be2d7924c8c5b1d8c864415d82ba01fa315c55512ad18a60b2807a8c2f33644724615883233f409540d98e26036469546138ec24612308c01700423c2a307c2ff0f21182632f865d101a238415346078aaa0fda302d2dd0e6917be5d4815e86ff0dfc0e945eb8b5e178648785108bbf0f2c9a585dd8aaa0fd2079c2d501e516767d787631f6d05960b281670b3a01fa2d5c58d0a8916a603292e10caa15e22d3c61b19e5168e23c8c5e8b1311d423886190be617622bfc31f0b2649ea2adc58d0a99092612482248a970bfc112454986aa0b9a298c92b115d0e3e32e838e8a5f0c0499744ed901a3262275c65f0cba12ec3a487310f7e1c02274c41b185512ce32e84b289c70d440d644b18f8612c2259c55f1282145a258c3530ff112b623a8c530a5d126631f86410a99118632586510a99109e40687cc884700dc11443b78cbe197439886e70f990ed630f81d087330c640b343978a2e146c2f8854c87271d3427e86b887231fbc26b438f901a1e321c6c4c308ea325c238438b8d461e421c4c2ff058d0e1e23a8c530c4e13721c2c90b0f210e0e02184330ace10421b6c5f10bf211ca1b5c65f0cba10cc35081f90c3a1cc21b4c41907e90d962b1851686c7173413e83618a6211d21afc3cd26960fda1a4c5f103f10d1601c843708210d062d7920a867f241c22d433b8aee010c208432d8a9619242a4432785d21e42191c7b508e90c4e08b927f023d0c2e23b8307882a30aa09dc1db02750a2633e82888217208c08542eb8776) (ReplayFast.packedGroup 6 0x2b9e35f868719f501be0378d6c8d5f01bc35783b307421c1c14a81e903c6030c6b646af807e35b2037c3b3077a0ea4343806f157a1afc13c406f8d0e191c32c87070142136c1de8ab903c6079432783a110362b9c2b7840b26021e4c3c5851b0012000c01c85db157a065432f82c304121abc0374ae78742191c38386590142136c1d982950c9e17542ac8e411c8e16b47324ae584f22afe35f8cfa957b2ae41d483b319f609e255dc6470c9e175c19b85d48b0b0ebc1d483b30742161255cc3a9076609ca2c2c287251115660f481e30ab2161255ac4a5095635d2555ce4d084234ca553c02503d2079c6158001082a22ac5808082950f12bc1fb4a638cb2193c2494a618cf61ad2527c239046e37f230acd2d1a8e185469d44098c8e1964204868109b9267e32386590cfa19e426e46e588ee1b9437bc01f185513960f481e309c91b961d483b304f21bdc527899f0786196432784930dca0efc44a8a5b8d0e19a2527c64f0cb20f0c24983a9076609e437283bf04e619ec67d499f88ee267c52747b1877e1ec252ac4cb0529293e00f83b3075209cc6cf8307005207a40f3807d010600e412a8c39108614b44748e9b0e1e3b424cfc3b30752193413949718a4630e2486c65503ca193c0f38543023122565438d4708363a3a272cb3909ca281405489dc89cb07a40f184e48523191c0f481e30cb200f406180c505221352449c5a10652012243cc3bd24e521de06180c9007e135243ace3b075e078c1d483b30742079c72b92891ada37042558287173a29dc0938b3a8a8314fc2a081f89083010c42047f78cde24323f6c173034a10b46508ab48f6300cc67847af86ee0ce23bac42f085a09823b9c5f90a8d17a616e82c6817319d4018824d0172020a2c9c419269d152e23d91ee82cf08140b3427b85fe09ec1c444e38d12152a254c68905fe0d4a209c7f70ffa16e42fd851886f7165c28b435384520acc11542b9806e011420942058b26166428b41e18b322ae20efd1bb14d207762c88ca083b73eb47da84a51f5507463379342831f16342fd81f8831b0dec0a781d082f7494c40d4163806a05220a3c4f5092612542ff86fc826317b42f4899e822f0efc94a410d8ce6081a083c65d0cc61bea082c501092502ee33a820681730ae4103409b85720af4101406180c201ce722806b8ec6396a030c2e900c201ac6ec807305be0b8c04d80b90226329428c40b983be07740ec81e103b628ec4d3837b039e037c032409b83be07740ed810d02c2145c28c8dbf0a9e1684098889502f101ce0358061004e0b240398519023e0d44652407380c201ac05c82c906e2376401381dd03b207840ed82e90a7a38d472d809b0a36153c3c0807306a6007c67a8adf137a058c0b080651b7e037c48f8d6a813716846ec853d1c6a076c0ee82c9065205ec449885b013635ac0138cf5003e045c0b088891b7d026e01383c103ba0784019800f0112007c04d8ae51c7d02e61648027040a146c28b84a919ea058408b406b80c2009c1e0806b0592330458f8ae70a3614646198e5b0f021fe4039818d23b21d0a039c1dd03b601cc0838aa7157a1dd455d407383be076c9508a5480d701841e081df03b60b8c1618e5b00da17142e880bb1cc601ac0398113020a145c52d8a630f021dcc530407383be07740ed8a3b15562af408687b10a2e1e1c55f406b804e0dec0c7806b001e00cc0eb406d8586146c28c81130332066c043874280c301841668d9d03be07740ed82e900da21dc43f807309c6145c28c854f017216ec09887af1b7e051c51d44e39b3a0184166806d00e6006c43c885d03ba07640f084e30b9e17142dd85d11c7e0f1404c809b04ca11dc23d847d1c6a394401585350e020b4c28181f88f5f0d5c0d844e380e6367403082cd00da21dc43f82c303be076c174851b0a9e04c46df8147035b066407ec357111d01ce6ce8061059a01b443c889703be07740ed8dd902f2168428d8519040a02e451d8357035901b60ef81dd03b21fb407e80230042147471a8dff0a2e0bac28c406183ba076c164832900c237640bb889310ea01b427185f7075501b66ce806100da081428b851d003625c2036cd9d03be07740f081db147626f405c80730a2e14744b88023004238d455a8dfe80c30b241e081df03ba07840ed8b1f1cc6293c3d78193032201b451d89bd00c2003a3d7c1df03ba07640f081db0a3614643c380b90b1a269c51d87af0e8618942fd80e103f1293e1648cc10316223c28c406d83be07740f081db147601b44de47af83be07745248a4f0f5e2942573c02703ba07840ed819303160644007811700c226f2572c1d908f611f471a857d1ca12b8e012841919b52b8600d883290af0bc416f82c6823b215c140805f0796054c28e811c95bf045c95a811c95b309c456a4ad38cfa19a2568cb9b184e0ba443d82c7059a03fa564c66d08721ad2563c5f10c3a07e2561c0170466492a123c28d048e0892221c0e304ae110c0414ab9821a059a55bc55b0a312ad601892ea956715ac28d44ad86da12b2235cab308d633cc5914ab38be6117c2ed4aad85ba0bc41634aa58ce61bf254fc3010f252a2e22985730602035c4a78caf029929fe242846094d30bfc344879294af3e9482581b520e928d651a91132232149480a4a35946a322480b4a358a5a148c8974a2f8a0e)) (q (ReplayFast.packedGroup 6 0x794327868103ee0254326813b24ee19a457481970baa0cfc103800300620e5c2a7856f09ce191c0f481e30cb2135c39380c289cf07a40f183b30742031414984e6867f19640fb868102761abc0f281e903c649dc57481970c8e193c2ea86690c9a025432a83af07660cfc0018029006207ec13082c70d760e5c223854f0f021ac438d87190186139e2738bce867f078c323864f03ca2ba40cb85d5032a19640378c410b42193432a820b058616a428983e90e5a390423e857b067d1cb67558db31dba39e4392c47b10611c5e38b86b08b530e5c3c881a507c904ee0fb806f075e0ea41d983a1000e0ef400583c104160f9c2d4872502762ba2392c64703c60794327932524d2175c1618048812b07dc340806f0c8e078c0f283a90c9e330c17f8ae910b208f409d83890cd21abc0cb87fb0baa077c04a872509c507de340806f000a0024006820b040e19a41f381f7048a0bfc4aa81de87cf078c0f3886883ef003493b8ae9010e01bc002864d0cb21a0435782070012191c0fb849d09ae1aec1f38e468d7719541d783b30ade10443ba83968af7367c00d884287cf193c32c84970caa14242a383e907ce3aac736848109dd0f9e1f3845d120e210c3b2874083ef01bc002864d15d2021c1038009075e0ecc0fb9301081e15bc3ba83b307420a4c0378d6d0c8e193c2ea80b70ab213bc1f38dab1d8620c473843e78b5a0f9c77044ef9d6636a44188e6c87cf16b46dc8b871d0507de1d983a115d2021c149806f000a082c326864f0cb2125c103822d0caa191c1d78bcf03ee139c2a783e70baa012416187910f52074469d8d270aaa350a273c06f016e38ec5ce8bae87cf193c32c800515d2125c04386550a360e5c0c983e50596105417483b307420a4c0378bcf016e386471d821517aa470c50441f783d2078c05b80d10b4902de0f481e3016e07dc1f3809713b202a44f743e783d2078c0f289c3015226f20fbc1e303ca024c0528091154502de05b813183d207944fb80971399025634086bb048a02542b7804b0a2e1c8c0e5878a812b0ecc32c824525ba193c24b86550c8e07a40f284d7089a05bc43a809507ce07a40f18a1d16ca029464e409583d207946c283e709dd01be55c806f0d1207dc04a81310e5a0a42098c13100de1a2432f8661157904c650f81f70c8e196426b809500de2ae40988ae9027602540378689156104ee32381e303ca193c00683c10baa065a098c655048619642268689075e07a40f181e50752193c1d983a10f5649dc361880d054e001c1dd83c117de1cec46a890d0a8a21d42d486f1132e26144c58991133226744cd813109ce15ec09d4a1f80de1a2455c824515822ae404a806f0d120ea41d9800b15d502560fb806f1572191c32c83b30742135404a8299143e09142714a1f95da195455c806f048619640fb844d0c8e135404a81e903ca35e468f8d811b1235d455a841f106a287c0488afc95db0ecc1d086470cb207dc26a809505322ae403782431a6638ec5768e4c8657107c625409580de1a2455c81e903c60ea41d9803d018a0cac04a41f780de01143448ab905fe08a40fb8388960f021c9924b01810e065a57fcd7916ea34fa57cc3af07520ecc1d08da095eb34fc0aa8da890eb21d444a8e68844b091433f822495db1954323865907d6107c26b844d09c92b9626a8295019102560438ae515d101be55c864d00de1a0404a800d15632bb455c4875912a39d420f8d3681df0cdc2e8804880df0254037800910ea03bc5588e1881df03bc43a4a7794ee3a1c55a8e9694ef129c2578eae81df0ecc1d082950c8e196426a81e303ca079c7208e571c7637046cf84a70b0a2b7453b8b3b01de2b8609388ca9563078c0f3814902960ba42a78e57020638ea43ac1e903c6191c32c84d507660e8414a80c91ad91cb60068aec812b078c0f380950e5a00ec434c30102911cb670c806f1c76025443a8ab907520ecc396800b00663704699864d1b3e0054419885510d2393420382788f870ea432787c30ff11cb604a8e4110ea2ae40f481e303ca030c062872d0e4e2ac40cb864d157a0eec1e08dc11bb6367c71b8e470046155429185ea9563191c3278ae11562175a570c1e303ca065455d8ab187822af2504cae11b51015e02c8057135d02de04881e303ca2b740518ab0812b01bc323865909ae0e8405b88751572390471d8d6d141238ec25381e503d227340f183a9076609e43398af50b4a11ec04a8e3700620f9420a8cda95eb1af457a4a099412129c0f181e507520ecc0518ab104f21af40488af516d528262538a0895ef00d403e4a0983d228240f28add07520ecc13c86bd0122309457ac6f10d021cd243ac06f1572191c1d781e903ca0ea432c83b30742079c26a829517e2390472b92891c7635b455a828715ba282406880911a6621d45ea802917a121d61d983a1052a191c32c84d5075e07a41d481e71c82395c9448e3b1ada2ad443a828717aa00d453b8a0900aa34ca579c3bd250d2bc63b18e5c95cf0ef45734ae98c8e0ea432783a115d12bbe1de86830d5d01be0378aef1cad2bb63578aec95df2ae41de83a907661a1c5754aed87520ecc13c4a039826280c0528b3495d709e4357c6bd19f513460f481e309a22fe2037c3bd1572191c1d4864f07660e84357806f010e09e43438cfb0d7e2ba619c85db0091) (q (ReplayFast.packedGroup 6 0x794194819502f219347008e37004a191c32780490bb60b2c1748e19034e11c43628bf112a9069e36e81e303ca0ca409d819502f238643268e011c6e0094164864f0c8e01242ed82cd0b4212740d38ddb1ada06d44c2883323ba023c37c41a786520b2c4c881e305920b340f480c30066265c00b81a6932f491445881f3046634ca4c8c3b30742295443e498b842e37f20bcce3706520b2c0bc82ff1c3126160da8ca682f3007c194804903c607940ca86470c9e176c16582e9106e225c10681e903c60ecc1d08179052a25540df8bf1018612740198e3b1136336a4aacd6d125a395a0bcc3290092168436e83af07520ecc1d086c508e2132c6ed8da11ada06840da81788277012432381e303ca193c2ec813b0ba924fe0f181e5032d22f601388bc921b14748f748758c8e0ebc0f481e30cb20ecc1d081e704c225445724869803a4772429c01f12ed178e0f181e50bc51ca62538cda8e33024c567460b83c6079430546e58b9e04f236ec10d1b81182e04381948bc7173c2b3c08b032d13961d781e90766079c130825b007200a403e43e783d2079c015844100f90a7e08686550c8e193c2bc85130f0622da14dc6550cb211345fd844684232b2c02e41c790a608520d3c021004a34dc35d8d2282e31d946ab415780064b520a6d31b042d0526255894a821b043401d83e6827b078c0f28b00821b35b40a4813d021a01bc14d8123075e07a40f181d903ca0ea41d983a103ce2fbc14982591a2e4a246998e01046603444f689bf1356275c4f389e50bc60d1c0b8860b053e0a0c0d381c702ae2f2a0a4c149027a0ebc0f483b303ce00d4015871900f611045f7825a829304f408686590c9e124c5f781491ada38dc720847b07660ebc12c8e01075e07a41d483b307424a24699823301a227aa09ecbef027a052601a83e6827b043409e806f0536191c0f181e50cb2193c1d983a10292065c0a683eb07ce00ec14984d7092616946b64149821a01bc14d8049075e078c1d981e7000a00240a482c30416080c3378260829b035c14d804907420434326813d0caa191c1d781e30cb2193c1d981e7058605340a485670a9a00ec26b8e871aea378428c82930ab216bc745413d821a01bc14d8049075e078c0f281e7077600c433a8207041604f412281d10c9a0b0c0a681490ace002401d819715d2175c27282111bc218560d08da489cb00c433a810d00de04f40e881e303ce082c14d80490586052401d8d6d09ca34ca2ebc67924c11396086806f006219d40f181e704160a6c02482c3029a153c7208013144104f6086806f006219d41058207053601240f181e7153a0ebc1d980412439043614d8049075e078c0f283a907660e841df813d17de0f9c0048003008600d40cb83390d8e11cc23a84e504c2175c326810d04be19d48f2410d8caa196422683af0766098423b81e303ca065c1d0829310ea1b7430a810d1c3a08dc69b410d8cb2193c372810d0935185673a8daf10623b422ebc65507ce010c32c8035077e04f4004829b00920e841d481e303ca065c19c86c708e611d4272844d075e2fbc1d98261093a11dc14985d704be21d430a86dd08cb11945278e288dbb078c0f28b29158a2edc36e81711ac1185630a8d368dbb07a40f18b8f1652028c4f445d787ce002414d804907420ea40f181e5032e0ce436380430cb204f423a864709ba193c2eb8729116d175e1d98659077e04f41f38009053601241d083a903c607940cb83390d8e11cc23a80430c8e137427292dd17de0a4c36e44e5933e2fb202acb8f13ce01545334465846608dc707413d83d2078c1d983a10076022409e80c509962fbc14a429b83d2078c1d983a117de175c14d803b011204f452a80c48537078c54581e303ce0a6c2a7830102990a6e14d800307cd1026567809113f10a6e0f381e308ca0ba40b18d3303ce078c23282e9029a15dc71d8bef0bae079c0f1846505d2058c0a685770292035c1d983a10526002414d893f07ee0fd424e84af082a102420f886909ca3b3214dcd1f1aea004c4ab8d1f082a0a6c20d84e51ae111965f785d703c6079c18080d707ce21040b184651ad921a61df865907661b14340866908e21cd45f686e925b911961d983a1052619541d4865908ca111c226867b17f621a4360846904f21692232c3b307420a4c4aa8409121a0f94232845f0d0226142c2c5851cad26160f481e3140524361d781e507520ecc0f386710cea09e4173811907b626144868ad71822025c5ed498583d207944f88a17012e2712486c1e303ca028c554808f165911961df866908ca0f92272c67b0cda21a41f2440980120efc2728875081211a4486866892ab07a40f18a15181e028c5a6490d8caa0ebc1d4864f0cde150c31882e689cb0ea41d984e510ea19ec43484710b4a1b0413c4869877e11945f647fb93a227ec04b8a268b4b07a40f181e5016e16943fd8bdd011e2b6a3fdc0a3014e2daa2ebc6470c9e1fec2eb852f0ba921662d0845b08ba127405b48398a3a26523fdc1e315151d0601281f28e5b19c4381471983d2079c57b46bb83ca079c29e86448b53122c16944e78cfe2efa056c83901590cfe00b823323c10a6e68f841f1b0108467108e970c8e07a40f2865907660e846ba84dd05360a1c10889c3014a2b720fbc42d142104ee0458194812b01bc32a864703c6) (ReplayFast.packedGroup 6 0x9c07b41179c6e007c2b380db015611dc13381171856046c01c8aaa84cf159c06d81e303ca02ac045819708be38dc23b800302360c1c207411b8ace02ac2f1816d1c6e036c23b8c2b1872046c2918ebb0832265a08dcdaf0832369207bc0db0ace117c71b84770caa19642278c2b081e225207ac56701b6196432786c1093502ae2b383bf01b61c3c46786c1015619f45f640ab81ea159c38781bf1c6e03dc6c0801f023606846d780ab04ce009c20a834284cf38dc5b380da815738dc36e80f50ace1c3c0df80f71b02007c41b926f036a19540f481e30cb2079c2278d4701a227744d480ab00b212744eb859f09c903de07a856701b61c3c0df8e3708ee231407b841504ce0d0c68f801f0236194c13382ce868707a40f38942859f38dc06d8477003e16cc61c42679c6e036c23b88c51a66004407b84150dba03d438781e903ce020c0148027045a13942cf81b7093a153c133844b103a247a133c0db0ace117c38781bf1c6e11dc6ad8d650fca22c414089950a3a14645d640f781b638dc23b86f681eb38dc2b380db003e1b7438781bf1ac2345423b81e903c607640f281e71086491447488b112b234a401c899f010601f41168029004e374c6ca84a1132a07cc55385810a520d0c16780f501ee099c51d89a70386070427888dc933f38dc06d8961803e0c2a4acc70f1c6e036c23b88c51bda19f42b388cf0d820efc5f648cf81b61964327849a8e1f036c32c864f09361c3c71d41d180520742387c5670e1e226e33586c1077e0452387ce37003e036c71b8477108623a43878e4c912719f462f47e581aa363238cc1e903c600cc061456794c6036a202c1e303ca159a13ec49d119d083e904845682f31b340ad809102ef025c4d6415b83d207940f386cd147e024c4d340db81b638da08dc6dd107622640bb40db803e046c10783b307521b7406d81b5048609cc0bc86c70c9a056c23685a1130a06846cf415b87660ea413982790ce61b7405086c7077e191c32c849d0896056c93b84dc82b7130c0ad858481b705e408d888d0d8e0efc38c827d0b9a0ec428d8005001211b428e884311d207a40f38779079637c420a895900fa101469482a301b51c660bc811b111a0e841d483af076632543b18df4841f046c10780891ad9083e0bc811b0d8e07a40f183b30742079c13e8471093a1c646be81bf02fa3a2c42188f507e6105420d84191a863aec0198083041e030a38cc11b0e3206fc6b647198dba1c642aa8e3a8a1729a417f850a8e33046c0bc86c708e2127446587631d35046e08d8ddb112605e438c8c3b19b91c6638c87e502f1224e38c811b02f211ec6f280ef0fcb19540f181e50c9e079c2a18119000a4c9238cc11b02f21954327871908f637942a68eb319ba1d8c75142438486267a366c1e503ce1b3452247199b3e20c472e46cd83d2079c537808f136105de0da8177112626122d9c51d0c61090e0f481e303ca090c277caaf011e277a121c1e903c6079404b80931379046e03786550c9e046c2a682430caa193c2a681e903ca36a475984ef034214b438c89ce84872584483847b13c216842d785191b5620c4761411b923a22c44b0890702f207940f3824302360b3432686310d9a009c0f985b31a6608e472646cd9c1625dc70a85211c1a146470585a113c116ce0f381e502360b348ee8e4104da18c423d8e53000e009c61582a30cfa226a121c06f12c223a40bc86550c9e14742a1890f0782090c366868d187211ec7058eab0fca00b435f8abf0b66081a121c90f00de258447489bf12ee382c7558ea7005a19cc1e585ef0832081c20a8d3f1d0e090c27249bf92c223a4366c99508f6390234ec7a90f15195e33f82a28af71a2455f41bda4521b320bcc6470c9e05e42bd85db137e007c0de8de51bf211ec90585ad0cae37a22d9c69d0dfd06f60bc857b137e191c32785db003e270c4f281bd0b660d0476349e582f22eba4e1c47b175d26466c887651af906f628c851d037916ce2d9920a8af705e42bd8e41137e11ec00f86570b4205e472089bf122f11ec22d8961120d195e61d85188af73904732864703c6079432785d51c8e065c2d680050af505e60bc85e31cca1d947234179938605f40bc83a90742185619c8cc482770ce409d417d8112245a0bcc9c313ca12740bc89bf1bb606fc00f8837112e26442d0817d12c223d430a86571c420fcc20d8d2f13a3009c3d846159386279424e89d1137e247445d8615042927960448bf08c2b26fc00f8837112e247445d896111ea270c4c8817913a230f404481e903c6030c01981bf0b4205f430a889b07e5185630a8d3b0c9a08cc70449d187520e841748d069387270c6ed49cd84c6138a4e1c9bf003e05e436e83a907420ce46b680490b4222224dfce830ec239fa4cfc1e903c607945988aa3012227624cec54f14d1266e0f481e514462fa40478b02933307940f38a3f012229ba4cbce8b0bc637824c8c3a90742012409e8338834f48244f04179865201242d0813b02f200140d385e30af520e635e92728af707940f38e371c8211ec22d88fd120e47ac2bd864d023220e470041a7865204ec02481790c8e193c16582e905920b342d086dd075e0ea41d983a10bb638dc0448ddb1ada007c421891f130a23a42a781a10a2e368428e864d1c02477404b899482f30ca416582ff03c6)))) (q (q (ReplayFast.packedGroup 6 0x28e06085e303ca07a405b81e703c60ecc1d08299026e174c0788a3b134e2904051899081e302ac1dd80f10ce21b0452d40f180e20ecc1d0829903c60ea40f380f104f205c409d8183811e294a0b8c65907661d6c0f481e7136e26b44dd89af13721c2c3678ed882770ea41d9827907420a640f3808f14da028c6b64137815607940f483a90766079c12f89b5149209e40478a7281df19b433e842d0816117c1f240c38cea04da05bc1e903c600fc2a783b309a2030c0df83a1052a06dc03ac0c101560eec32381e303ca193c9929311032e17541eb8516809303040b6804900ea265c0f2808b03c64c945fb40758182012404585e3015607a436e81e712a202dc03a81550182078c0f293251c8e02ac0f281e7053e1d9428e86451b7102de06081e303ca350c992817080eb03042f1808b037e02dc0688074816f03040f181e5264a264203ac1e903ce03044da85d300ea02863b287631dd501d606085e31c8d012605080c103c6079458380a1009201d405b8dab0ec636d205bc0ab03ca079c01782cf023101d607780c080931b7405080c1015607a40f181e503ce4c9419b932f001201241748b9b00ea2544699407580de036c0558e871aea34ec42183e717ce241c03a88588143036c05583bb0c8e1964050813b1d0e135c6ba8843120e117422d8a7700de11f405b8e9307a604f209dc0ab02761aec6cf813b030635e40f380ab03d2254469f86dd0d762bd4068856f1365060e36e80db1086241c0c18155027601bc2b781e903ca079c52389b3011e29c20c1c1e7015607a44a883bb1a3e116c22e84ab1a9e1a0c23e8d4b027b19c467240a1818204ec05586bb0dba07a40f181e7010e028471d8951007e2bd414d80c4814338ec060813b0c1604f404380a101561aec0b68655075e07a40f181d903ca0ea432781e7007e134406280c300e215bc5238a5d13662f0c54a87f90f5232ac306881f06de07245498a9100622a3c0c1834b05ce0abc53d830d11a504ee06086470c9e175409e81a5021a191c32a813b0af2193c2ea899103d2079c4da81e314be02ac4a886dd0c8e0ebc32c83b30386070405280a3151229e41fc84db15021c1c390872f152e2a6492f897f0e0a27cc506868d14d6025413141a58c8e193c2ea80c103c607940cb8005034a18c4167c51d1c8e0a7e06d85e0834b191c32785d503ce02ac0f4810d0caa04ec2bc895103c6030409e81e5032e002436e8af505362f640d28559132106961d783b307420a64149809505fe098c597417b906e2404437413b8c8e193c2ea81e5162a07a4519806f011e2ff208dc02b0f6103de253845881eb11946a38d2d046a34ba079c67d054503060558655075e0ea409d84690d760304343856f0a3603cc17382c90f961f245fd869c81e7195405583bb0ade286c28d850b0d0e0a7c32386590cea00c433487c500de1e2c10387ed0236102c01f84da818304ec234829f01561aec06d83af0752030432f806f01ea0b9c01880f3040e1f2c11682cb05d20bfc4d0817a81eb191c09d8469053e196406086c309aa036c0f481e307660e84163838905d20a540bd9245019222ec6b68585042d03ce23480ab018204ec02487c7053e01bc32f866300622c7410382c30f1a069407b816e818304ec234829f01561aec06d83bb075e0ea432c864f07662fec06080f30eba03d428d854f00de0c1c173867500622464334820702f61e0c1168875248a210c3e688bb120e1ff410986ff0b0a11dc6bc8d8919aa35d207ac0ab08d2036c09d829f059e142c4218907248a22ec5fd8655075e1ea407a82e90b42030407981e903c60ecc1d08295019205ec10b85851af2362455a845c859f04ec234829f01561aec1d783a90a9e144c18382e715f62c8c20a84770b42036c421890712ae0b3a183c13b01562fec23480c101e6036c36e81e903c60ecc1d082c707120ba414a80c91ada247c6ed40f381560eec32c92770ce21822060c0ab17f60a7c35d80db07761b7432a8647075e0ea432c83b309aa0e443408cc3012a49dc406830704b60b9c3388a1b248a0b1c96e854f0a2622ec174873304fe03044c58af917ce03cc6958b9b1a5d0a7e32386590b9a1b1c3e98519060e15bc14f846d0906137214fc0ab07b6122c14f858288d32bc4723444b801201f2183c0ab07760ea43279277084e19c43fe429b893a036c926413b87520e8409d83a90742112c1d483a10c2a0e8432380ab07760c1c32785db0a86206c1d483b306720a5416582e91c32159c2948089053611a45f84567859202ac1dd8a5b0d0e15bc23485170f16102c21681ca8a871a0495e452981b62552272c48b0d821bea079c1e503ce3b446a38daf08ca03ca183c3a107520c1c225c33900910d0e13f88a6860f02ac33a8647075e0ea432783a10bb21aec1739262853702ac0f481e30192022438c80c308be000c14d83e4859f116c74342678c8e07a40f1865910ed05ee1d783a907660e84944411b81560ebc1d986870ade1dd420841178956116204ac0ab0cea0eec34086690d8a025207bc0ab0cea0eec32c864f0b062afc24b40f58c8e0e84165878f0f9205ea06dc0db003619346cf40db803a02ac00d8d970d7638343b18e14815702ac343870e8157159c07a83bf01b62fb4327856703c60794055808b032e178c32a81e7022e150c08c80110006) (q (ReplayFast.packedGroup 6 0x4ee3b090c8826343243b190c10b9a04da093d0c30cd6431486485a1024e12742528131218d04de3b090ca826311e422d91ef0ec21db447e90cb12722d041534127a18619ac86284792192115447f88fd23aa47ac1e6851d0a424304427851681bb15bc28d85a10ade197428b810b0a3a17c40228043007200fc85590451e4a3e64093810d0a6a339c10285370b2e42ec864849d201a1e443c5815510020ba43ff90c30cd6431406e90c7098614ac85f849121961fd423c87db1509049e01f8f9900723c9432e8127081612d425d90bf18ee431a093c0391e4a10a421890bb218604960af80191751043602485f10cba07e4563861b0f2605c4205831b0d461ea2085c0490cba4c0430d8c610a2e12cc1a440f58b2e05d43d482f5029d03c632e8041060a08a43c886a5064a165c3d440ef890a03c400284708183012406080f117b20abc00480ee81e310a4242847107ca002463340ef942611d206dc049091619c415483e1000a000c216842b08520ab41c6825f03f217d437d870305762212060c00507ba11c205dc01f0b2502ce18082ca815702241f740a3806202ec337816f0de22982050c26f057e02ea04ac0490d0e17c42a2856f18c2276c98040918602253a03ac31902d501be024802b085e15c420684110cba04dc96a8121074613d429a89da80930304024808b1c82030402480871ada036c42189070156193c03786590116125c33884770776116425584a71cae20e471d405b8fb20aaa024c06f0092036c421890708ee016c2d0845b1c81012606085e31c8e012406d86dd108623d406080a10dce127430340498182078c0f280490b42065a037c0751ada03c403a80c10156043432a8647075219641d9806f0116178c05185790b42024413c82730806025426e40a5908623d41f840918092036c36e82430216029457080ee80df1b7432381e903b2079432c83b3074201bc26b8243012216940e181c114ee0294149870701ea0494085812713ea27044f884e10bda1e043c389fd0166208c2c58b451015049e08582430dba03d409281e903b2079409389cb142e0d1c10c87810f0e27ac5148a2b061e0a9441192ee824f07a40f2809705fe2712085c6dd048603d409381e903ca1fea078c3eb009203c42d080a303c6079406081991c8216b419b8e6481e303c472340f583d2079c366817702b503c61f580490b42499a051c405018101d60f181e50182021c0cb80750b4207a40f180a3093a032413f806f03d2079c12181790dba012406d92451176030404383eb0522049410b8e18814701bc0f481e70486028c0bc40ef8d9a024c4cc40a381b6012457086dc812307944cd81310126024456640758dba0304043805b0b4201240be8bf1093a1b9403a85551c8d01d602480db1195016e49f80c08093012471d854f0182036c05586dd03d207940f3895100ea0014045806f014606dc025849d00b6049c1218477079e04641078af480b7030403a808b00de07a40f181e503ce016c51d81831351016e2a780a3009612740db8415018201d4045806f03ce02ac0f4895101b6079407789a7135a210c419890710aa016c04b84571a7d03be32386590182021c045804b09b6127403780ab00122f0c0f381e912a20ebc1d980ef04c6079c05581e912a2196432780f102b62bbc24b40ef8c8e196406080870116136c24e868b00de00240f380ab03d2254432a81d903ca193c11382010c1a1cbc07780f11492294451f8a4b02b6064c1b784f3092e290c36587ad067a042c52640f181b60244047820f15fd03be03781e503ce069451e40a3818201d4045806f0156153c0048bc3000a079c0f48951075e07941d98261017603d40e480c1011601bc36e81e903c60794093813a80eb153c36e80a3024e01d407780f103ce02ac0f489510c8e19641d983a100de0a5413384db055e0a6c1d783b304c202ac05d829881e301d40f380ab03d225441d781e303ca0ecc341806f059e098414f80bb01ea04ea077c54f037e03c405581e503d21b7409381e712a2153c06081e305360c1c0778196860f19641d9875d075e098405581e50182078c1d48197032a0a6433a87c30176139413c429987660ebc13081e903c607941d482988537079c05581e912a20ebc0f181e507520ecc00180311786098c14cc0f504e604ee4eb8aa1011e2c9203ac0ab008a307403a8423037e1a2c02281e7015607a44a883bb07660e8414c8306816f4b941f44075809606dc02286470cb202dc03a84da816f012c0558c1d036e1a2c02281e703d2254418680ab077619541a540a383ce02ac0f489510a9e0eec32a86470cb202dc051813b09b61a0c167829b008a06dc186834b8e4e4bfc1ec8668861b011434181e7015607a44a883bb07660c1e68c86a0853701bc14d42cf81560eec32c864f0cda10b45e1800307ca101c24b429b83ce02ac0f48951075e07941d9826105360a7e05580c103c607940018411032e06541eb8517157504ee03781e7015607a44a8854f009604ec28b82af053e000c1eb840c855f19f492c429f81560ebc0f481e50766079c130829b817603d40e4ca3d135606960478a6482e31a1c3c5413b83c6079406081951576065a051c0b70a9e03040f181e501e2028c0ca41378cba0fec1f240f1815619641d983a10d06130c36284030816012c21682930c09) (ReplayFast.packedGroup 6 0x194e24281268bc7178c65d464f846a0fea326c3c10a561e8c19e92688c8f0b2c3c8878f0d0201c21c0c043070119161a382c686f7088415443538b82190c31f83b30a361b04310898681df12d4077433d8cd61e041bd87ac86231e443c68377124508ae1a9822b06220cf2318c66d055118961718b968c2b12041368b710799183e04481e48c1b15c402180750a2d15e62bc8f4c8c17146c28c86058ad217b629c81268bd300bc33a85e385ca0c5e18b82c68bc30bfc99745a98b5e20b22cfcf430b171d8c7a545798ec23d2a1b4c41907e20da22b3c4b908e1137e3438b0e825f2204097416382c2058a266c58f0a2d0d461b184df06a206c2183c4cd060d12a64288278870f1b0c153873b056a21f21c0c57708450d2e79887611e5d0cae7ae87611eb50ae62578980851b093c103428b8782175a144c01f0036004c78541f985fe07e2111c223231a1d948c242238ec21d8c8c341f985da33140fc828d067a0b1a0fcc6890af20e0417681f91036248c32082ff0c1e08f43d441f9998a01c41c085670f8e0a2c0fc84a9001201141c341f98af20e04662856705660ad43e387c1154a07e403887ff05120cac111926b008a030c15c917b2332466c8c8884920690cae66283810952159a15cc0c304fe011401b82b90a3a14642c242b98572239479f914702be44ca15cc90906961c42144ccc50702159c15a85790f8e1f0455282b3018607e4145833712261eac038827f0ffe08342c5851b0a322a2c25483890a9e147401b82b905ca0cac14484af0e2a25741fb4289851245fc8c5847d17390a2605d828920d62b4481f432b87d60a741958ffd1fae0f4c7fc432b8b3e3f547e78fd306563bda2cfc0bb1dfe3dfc5688f888b17162c2cf85a91f2e1d8c7ca45a9a10e12bc38a894524a2281c841459f8b3e16a42ead1610b671d8c8ba45a9895e1c544a29251140e169e4b9915c8b3f167c2d2cfed0ec63f9a2cfc59f13923fd22cfc4a50e2a2514482894b1f81162e061913f0ec644da2c2d1450afb1d8c8a6457987020bb40e48ad500c60bfc16245678662019414a82ed85da17a22acc2dd00c5151632892b08a83034437c88328a63215c01b83890d120bfc25482cb067a08aa294c0030a171a1c279c56f09cb146c270c51709a34c04630861b0be2250409344cf8d0e4c043c9862706ee1c8c58544c58ade0e5a259c61b09ea049a256cf1920fa107c84142758cda00ac1a28bd7038a06ec2c685f90c4209d409341f7885a19f4336856f0822102c00181f703ce146a0fcc66f03f24a4a248c3bd15a50c5e1b8820b04120c5c0db44838b2e25b2235c5970a5511a60b3859907324bea232c39b074e0a4a1d0c6810741117e011865a878f2f0c5ec842d0c420f1a22cc5190a2e16dc2b0812686cb14dc1b244578b9e1214244808b0a7a14d409384570c4a307a22bc19d032e0d443004259856609641ce829288ab11ec22c405d80ba084a222c80d0d860a9c473875119250f1e01783e525aa13d4114405f878e017a202c405083231ca202cba121290fe601a802702c20fe21fdc8b303e50fe6040807b0a0a11121b5c19706d6066a1f8c54f196a0f2a1f7c5170b4224321f3c47917a908862e782210a3503c62b980f108a50f3e2b883ce87bb14f45d8410b8216146a1ecc53d19b906ae0d5811887af15fc08c42218cbe173c045822087a71064476871e80bb029c02e43cf8a36010c08543b38a3608861108518875f06440e78a8a825b04b441d43a9857e0c5c03243a1901a1b0c3994391866a1f5c1be82ca871b00e40e2842f18cd0e0e30d84da86f314e428c437588da11bc32f800507d10a6e261847508da002414d848d090e1ba49918c9b145a163c09343258cc2199435a86b105660c94032436f8c3e0752167c2cf20d90dae1ba81d686c730b44b443618bf213f4093434da17a09b48a4434ba28e452439f914a86930a1c7e5434784560d4c18882cb067b0d341b9806486470074136847d04bf1cfc298415b880619c412f815b0b510c6e29a8126815b12bc14380ac863319e43358948861f13dc093430d8862049a183c4bb024d06360c681d485eb1d8c86042eb804a475a16dc8c1226e149480f42d18e1244fa167c26d21090aa6017853d00910a962e8932f00da2c7a14fc68b0096318430d81268537003494341e78c3617c429a81e7024e056c5e94299803606844c24075829605442cc807483232a2c2b980b30322146a0bcc67d00862a34090857102f20e0c30d827118c216ec09342918c3e189428d42899e763dbc6618f7284eb13d421c83e484e3145c2d3851a84df0f041514267886e00e403f42638d8e0c8a024c0490a2d098627b8503054d090e2de8126809301243da4229809215020c7c049031d089e024837884430124256421f80920d8210dc04908d508660248ac6841f0124509420180922b620ffc049043d07e602484c483d3012443641e78092133a0f2c04906c5078e024836a83b301241c641c9809209c20e1c049141d070602482ea837f01242be41b780921ce20d2c04905b5060e02482d080c70124031417980920a220bbc04904e905be024822082d301240b4416b8092086a0adc04903fd04c6024930e824f01240fc40658092019206ec127217a18b406e90c0824f197c32e90c3177e42ec09890bf003e049a0a7cc990591))) (q (ReplayFast.packedGroup 6 0x121c093855f0a2d060e26186830d8a339c0c18009180e11c41b685c10537121c093418389861a0c362840f084615a4289836108d9029e05380c189861b140608471001203962b784228183130c341856f0846102c00484fd180e17041b08458814f130c34180a701ca301c004840f084644dc34180c10306188c34e40e5814e130c34186c50be603942e483b501de0a6a1dac21d0c26461a072c0a70be6087434185d90c86187434e80c10935029e8af913709861b14236821d08e2002421186190d4217d42f885f70c96048c04586f1076a03041c68b2301ca3d0c7e08277014e06d484e909b059e03443ed89fe814f0f4405384ee87a303444ec40a78da21b4c5b989e31706029c46a8b428537060c4118126848714943bd421d8986087400488270b7a1b1423885c70486049c14d84010b3614aa14dc4c30d06102c261821d0012209c2de85c70d8a11c43ba824389fe0a9a10ec6c50986108c12180c102ae1a0c207858f043a0a6c2de846d0bfe109a14dc12709361864236424389861a0c20784230b1e1b143e1829b01de0f4433888e708da204c121429b89861a0c20787c3077e0a6c55f875e85371f0c2618683081e108c2c781d90d8a19dc14d85c708ce16f4093850309d61cd462e8355172d1ef689b915f218242043de9024930300740098f2690733f043fdc7631f911dce11b8698851b0a3403245078a0e3e620abc66b077e20e2060c4c3085a19b4060815717b1030636284c30181090611f824100c9025e00487fa81274b543b983e4811f023c4e780931609023e047809714490df632f833505960b241be8c9892ff1fc433b4895923e30c4444483fa57e225214fc045053d0ee641f83b88d9b0b348f0469ba452490c1dcc2350d9a308a0dec01707721a6c1748937037a0b1a4b6c5c10b6e0c6c28b4175860205d24b2c0390215258e3f9831c92bb1f944ea8ba292b300dc38549558ed61a6a225c00908962ecc071825a8d9f1b3c47a49518a9e1f4a46bc22d23c1210624e871882eb21040ba88d6929f08d401286cf0dba0da647a83688e2f197c38b47d185961e1c3e8488d88260d645cb435d827e109c1988412821f001419b8b1f111a174c087819a835b0cdc1ae8087035903f61718cc080db146416582c9033601b407e435d854a0cdc2e887d506ba066a4a4c2210a85251604581e49287153c4a0c5a1104124fe3b188be87f3155409a436586ca0fe2330c661196d06b628c851b05960b243a1806d03591d262e69266821715bc08543b78c9a20341538561076e1d240b7492b9086241c22e8c311195246e0128913800220cc45591c3121b24340f946cfa48648a4367490d9a0a085217ec04105fa2322115c03d04550bbe32e80d706020bba476c02511a720dc4218901119f23a466448c98cba1912066c08701992306240826d00b62272184c6bd0cd60c22453c3290b4224aa054c91b108623d41fb80a9114d22ce32f8c548c1319b430486510fb1227e32e881c85df203493481dd0f190b7e312806505be0bbc16344c98992049a44ac25700c921e63608668885710ac2af8410825f06d40aa812f184d131e263812690ef1d8c8b846498c9204e243ac01b107521b632f865d0f0e1cea434c7632225201640290ba8d6f09b443440ff984e21ec07f46b18ec644fa02bc6b712c61ac202ac9650d61014e02a8057140a014c53a485993a63eea1ebc3d7023d213e2db8126905b12046154449850e1122411c5650815207e343881d808a202e1c487fb85fe0d1a3fcc01704660fea3fac74f11911fb62f981ef0bb50a7e2f88941053d0c5e18b82c8835f10640d78cb907e91f9611c801703e51f661dd8a1a8c2b007430a44458d021112274c01909d11506009854085371b1c14d41df85fe077a388c02b0e211f0e3638878853f011414f461b803e227a10dc61b043508061b982008f83263c86443c78cda0f1a06dc6c101b501be01c806e814300c40504543877e150a123c67f048d12ce2f984b286c316541b044b18bea12c221ac03908691dee00d877a83c710c40f1405f883e08dc02f8ba28f6b0eec4d147ada1261d84848479184da2e123adc2c10eb5141e1368fc4818b12fc28380c489f313e439d4721901a20aa282c26d22dd134e2c78505024d031606284d30e411dd62b281268ebb0b0451747399fd611ec7ea45078a0e1cc2397c16f0a351c9e2e581268e4312fc093406386e6018a249c6490ca2124a38cc6870ade102a388c43f15f6166403e470f860202cc2b980710e091c2e1c482ff0d120d1a382c2c70a36145c32387930cf6072a267c80d0f5d0c0e02183bd060202cc34384cf0cd10bce18182f300c90f5e1eb85168df7009c69846f980321bde20d84039086255c47483f0855b1b1c2e6846c845319c42458403055a08a2260c4c1096a049c2cb84588de3022401f81d884532a6c5e084f70451078618f81e08dcb106c2528cda8d3b190c362869c8dbb23a491488e323861b3e10a86cd9a0a1d0235dc4191841028e12a844101451a8e00a8a1886ff03141bf80c6833f0f043d1409f90b647ac04f83cd033e30d2155c26d08fa0aaa350c46d08e2022c2ec444b800a112a34ec4c711cd199615f825a8cb742b485a8419215d196611982351e890b4616d82d122c5043e1ab810e8cab010417e8644897b12f401f84290819) (q (ReplayFast.packedGroup 6 0x42241c584888aef19b415482c7059608ee51c823a871719b411682331e3211045eb81410d6a11a427f861281831d940604303860215dc19d838b06051a8642187e0889f15bc227433d867a1342321d09d0ec2426a268d08b0ec24222227c51b0a2e09c467984d10e32339c3218039089d0cf6445833c8d371a8444846498a4230e219ed081067a41ea22ac27f07410cf683f86f120da0cf4324907f0de61c4c326854f076e1274396869b120e1152396d09507ee23bc48084548e2741fc3679082896f15cc25b46cf846a41f48438419094a1b3c1f946f38782498433486bf20f600943798479210641f484384a51a011bce84f90a5212e163e2528ae2867b41fc378906d0ade163c4b292670e261bcc78d801706791c4e83686770b1d1bce012856f24ce259419ec60b05d20cf43c587c905920b343fc864f1e3d163e1e086690d7e163a378d0810d1a41fc83686f10e261bcc83f88ed20f51c4e13783c124c2185c83d46f1a0fe09bc836858fa10a41ec012858e8dbb21c4389413d877604f2369c3bb0ce24a2a368c265063222bc18446af98463c7a354c47b0f7d1a8623c802510860c9a329c26d2455185e842907d210e11e466a830b11fa153c8f586170a2d1926842908320fa11e411a86dd0255185e28e82ea8bff0b343fc45e9882a0c62182c5e91975017e2aa805e84772fec33d823b0bfd05d62bb81750605099e328849684771e9c17340b1805209540dd823b04ce02c43dc40f18d120f04229830501e2146c3c986690c3a1f14679431b8fee2f5c0f082550282110405181ef0636140404145e3805a178a309c75b0105182e28d851705961c1430e8071101a33ca25bc51b0a2e1c3c1808a8b24d212da11ec41b10cd089611280630479182628e934e8c0b14641eb87cb02ab17dc2ed405f802a055402f45638782181433444438e9e01921b0c56306c20b7c0b084428c0b28e416585ff8f1a1f1c3d745f39312282a270c5710086138409045ed8f8a05c22ecc16f0c151726338860885730a1c15c45bd803e20b22d5c41907cd163e23c8258884710fc2114589893a4c9a2bac51d01750e061c084c28adb0f044b286870ade499c21a85698cd21f14412415d8d0220342958597104901f60ae807c85eb144c2d5418d85ea43220a5c18d0295159e20f923310c90d1e35281dc83030bfc3448041068e0602264c8c90cd1131e8609045024242f225bc29119e512d6360872c81df10a425a80ef0ace132222cc4590b821462236c6c508da12dc26344c98cbe0f92098c4f7026112e625c84c88acf000c00284710cc6103a2b2d103050e3f0226cc08909b23ef2266c5950999151e31f86410a8d14962db837888e71b142388473096e029a18dc5f90635143628d85170b8a0c6a23fc73f08fd13be017811e89831a1c2608872898716342f643758abe15a41f784c309de197c1ba44c38abe12d430280a70a310dd62b4855f07de13bc33183750852130c5ef43758ad2157c1f78605014e0dd2277c0ef014e11b2275c02b0b1e163432440e1805600cc21d80e100f90e3628084fb0719130e00183e4891b00ac217848707c60e8c09c448985aa0fea1f0c64b0ca20f8223fc8651a1a1dca1f0c54708524b541f0800308fd121e2148039180a311432e847f89ea2f7a211c43b024d0c3e1f78539055a0c3c1f2440189ba0ab21f7c4890ca50f4633e826e876b1864310846c872702242b342d3891e10ec01582d2870310ec1f2436d8a7216e428c4361824e05bc2b6851a864f241c474845b0a1a475a185ccd523e2470214fc907119d09662b783ef24cd089e3458517053e146a111c68924ce15bc14f8516843f1554410421d8116173c10f41ff846623020ecc7651f95012e10e804b038f1d8c0c1c76522f1055e3b2906281cb1d9484940d3803600740098f0681831d8c854404b8096130c0608c07003e1b14236868300120c2c20740c18d060efc06986af01a60874072808b0182002421186190bb2192c26186830d8a0efc334866f0d5a1e1c51c81d881a70874072808b00960304004842309861a0c20784150d8a055c0c1873d01a61e1c40c82cb14720ce20c1c01f2182457c1368481038d055e072808b0012060c0ab842309861b141df81d98d06103c2c7866903d21e1c0ec80d283d30b2c16384cf19421e320ecc2f1044e21b20c1c21d01ca022c0608009084618642ec84c30d0617d423386c50de211fc3818a390f0e1cec44f846481cb012c0728183064e130c36284710be6076401c81e901820f0c34186f1044617240ff849b081613fc39a80d304b21df41c9432783061b1434183bf1625088e26186c508e217cc0f4821d0d061bc42c485d90816187439d80d30e9e1aa443e878e838f185c1e441838182457406081d9007208740c18f6d0ec23daa0c1c04b0d8a130c23884771189039634184c30d8a11c402583c303b200e40ab848701ca0a6c2b28961081503963208619089e102a06dc01911f2221a025c0c10095029e2e0884e80970e0482c84c30d061bc4053815701ca036c24584871fa2460c0c1804b0846102c8898039082a3d44227801301a208dc2cd8327038d060e05380db0aca15d414d40db814e039410e84c30d8a11c423680090846186435085f101b6088a072c18301c90a6e246829a8307060c36284c30012301c23885c10b6e) (ReplayFast.packedGroup 6 0x414a27dc623116d13de00b8233248a22ec26cc21505d20b1c166833e83e3017402981f10d8e2fec7dd41f18d8e0efc33d8bfb0546007489d86b7059a0b1c06b82e920a6155448f405d83e2014c26c8025086e210c922883311ea22ec42a8fc11e86009411986350836017226cc1f10997246c119858a813f027c8ee440f804a10da0f8c40f03e2009402984370895118e2a7851d0b25112e7e0915d046a20cc46c91610d02084a207c05303e20efc33d82a30d8e045401284370d1a00948b187e70902103c61c44378b9a146428e851b0a9e232c61c849d08ee0ab21b0c5cd0fa630cc1c88360881f0094000851d0a5a0ec4812915f004e1adc1368481013d10062e68c63121d0cee8b5833b046a084a1dac76306770cec8b54263925a45a20f8c91b046a25cc48d82350cf6160c3b18025000222fc3bc848104da1c248ee8027013f0b3404f41bb8ec63c12029c01d00a5056679e913d0de63eea029c053076a112c131815900961d8c7a58fc90de645d20acc053076a112c0dd823504c6012c92288b103e2103c0ac84010a0d103e92288bb1a5608d4106840e867723648ba41bb92e606ec24e843704c6012c19d87631f9245d4375906088971a1c1da440f92362162200c23511b249142828c1682fb05f42658444876b15f4029438fa28e07fe11a891280a707fc343805284bf3fcc00e826d04bd014e029914480cf00cc033434d8f061f3214dc3a30801014e0ff868703fe014c340914a80a71a1c33d805284bb173428d85190b1a1b1c1d98005091607861da830e80a708342e686c7076613643078707052e146c28c858d000a197455987890f060ebc18782c714721f340f085fb031e104c2a6829b10ae0ab427b84fb089609740298f3e83ff1b1c1df81ff0cd10b6e296877a83ff1a941c7834d228a098c0b6866b0cda1a34383820d0aca44dc3f382971f82458c13b848104da2f7420782db125e07fc7a142db85b61ef2207c00908c6103c0dd8415108a3d0a1a6c6c7071e1a341378583177e0ec428e8749069a453489988f70902185630a876f26890e3e35286cf228a098c1c78fc08de7005c11988a8871f0a1c8ae8d2b071e22ea367c7490c1e3ef48a3801d11b11a96352914500964582352c6c70d4a17342c18bbf24ce0ec428e868d11ee44cc00e87788d4b1a94025874922c11a968a2914b0b9a160c1d887d30b1a1a942138ab312fe223414d846c8d4b0f6c29c846c8d3f0b3434f8c228d3700dc44590808a1f1294243c8cb0a1e49321acc41508ee2f02078c35905cd00de836803720fe121c34080f10cba41ec84382a9094a190c80540f1a0fe00dc3408689090e0fac83680f10d9e41e2078d06d004a41fc01b8681090e03c430290a08c870084495461785d2249a243c0370d0e41f20bbc48702ed166e23d81ae880b129430d851d01c903c633d803681cb145c20285188197107c45140c1a5aa0fa427e859b089900de01b80c1006e039406580f10c85184e29e8517120610162a785a123ed00de44580e520da032c840870b071204c417f8037059a41f430585771e32153c4ae9082826301140fb813081e30bfc2bb824a81cb41fc20280f10196185c846906f01ca19546619043211e1554252880b119600dc3094405880a41b401280cb05fe0b1c1658a39059a0ce41b988d709c5101683686a501e2032c83f84050d350c9e23c8326880b009483f86bf07d6195440586f1006e00f433584050c561ca47c246f19016002c48c46a58196202c022907c8c2f207406542398b5a30da078d08104721eb411c80f10196092e17f870b04f60b2c01b8339073a0e7c1b989cc81e308e4065822301e2092c83e4605894a24aa125d07f05fe0e24385827b0c160b2c12582cd007a153c19c837309c608b43a088ad23aa24c463d83f481e341c406580f1078241fc17f83890e1609ec30582cb0496000c01e87af0a9e15ac19c8f17003e3e343c6839d06e6106c25384e305ce1a943348c570a3a181211cd07b019641b430b8223004a0bfc1c4870b0c160b2c01b854f080a077c3e485190a3a219c9a78281212a3c7411c90988c2f032c836822307820a8c83f8cc30c2d03c62b980f0847308e4458893512aa1f92357c5b91865184e00b8f1a88571064208c3f310d623bc28e8901178a146212cc47b04b1032e0659078871f00749224213a386475440686c3042a084c174827f24d21e7c39d40cb9116032a1bcc56f095a08620aac02f0a7a240c229851707ae15ac0aa42198ade499c28b8535067a33ca098c56f085610446309301104a05bc1bc8130819741b410c80cb21010e2e015867105a6012429c8535024e15ac559833d8c3a2092065c0cb09a106f613680e881970e2c19e86d3037a0e3c83f908720fa0d742d085c30b72108c256854f0ac2032c410816f188a3e4425f8444895b057428b438f8da6184a0dec33d0da60e2c1dd86132106421c93b8f19046a422425681bd0f2a1dac1c782e90ff1184e83f90850c26420a2ffc2e90bfd16d625285b484330cf41c5906d04324202309c2350645086683f856f24ce2c3c30585170b420ba429a88250c3a086467984290f921c64164849d059a11743fc88ff23861aba1c5c88b067a0e2c268448986220b2a11dc0d701660c0411d438b8cda0eec93b86d320da420433682a9096e402c2bb82e90042))))) (q (q (q (ReplayFast.packedGroup 6 0x79c157429987a20b542b785170a3614742d08779053240e216ac17920123c4c19f82d520d113e68198f5504662f3445880d52325137e361880d0d0213e41d0410f821e44ea13ad02104ea407a04ac0950ade137a07ac0350ae6114c07a852a8a3f14f448189430a2d10d62118c42822f007402d8117092210d402984f183fe454a21ac117081f016c21a84910782014c41d889909e2101c44686c320ae2034207835c89e3415c37691568923129c495443582da014c25b805a822f007408b41778a7a05da1dac053096d045e08b805b0ada0ed204ac03924ce15bc21a80950a2d11b61e7923915e60ba41314425a42e49d43d943b5871e045e02d8053076a19b4145814108ee09d48a18843120e045c8a543b580b6014c1da82ef07ff210c1ff867b04de45221ffc29f22650ee633d826e876b450c177c56f06890a8e2f292b880b7007402d425f87760bba114c3bb24ee1f642a285c884272034361813f03db1f3c2fa87fc828700e41ff405b82863f0402d8053028645440ff915d0e521054510854f1066470c421894707d619ec0f686c3101a084c934822d05d20bc417d8319042e09fc1d0873b0e9a1d3c26b80650c7e2e5c626831c83db19ec510854f094e07b48b09059050e1c543ff8a9e83e708d445888bb0d3e07ca0dec6c30b61068e16686b6829308b436841438ff6014c02d8843120e2494253894a813b07fc8ae405b80a602740a1814900b63f7c7f38ff308fa06f477e8039085e09d47f8823504be22747fa88b11936241424e893a80b705240a1809d00a645148af83bb02da454423e805b011a3d0c01c922e8293050c0a480531f8a218c7df41498286027402981a3029208a492288b10546218c8b78af303fe24fa151d155113a08d48a9414984ea19b4421890715e605248b7886322ad05260a486f31e81068e0a1809d00a6068c1c742299086241c0a482288347210c48383bb0cda450c2eb814910c646620a1c143013a0b648a24143813a0b640a1809d0346014c4218907054605243388af30b650a8e33882a285b31a1c36942a381e62bcc8ab822991b2454a0d1c38f0d7e2fea04ec09d226e0274358410f8c6e44f204ec229021e014c04e81a305460b6204fc09f00010b660b69245116202348af892f0f223d0a151c47b0681068e23d834101e6491445883b922b90276029809d22a103ce1de80f2813b014c1518229021e0274487876307690276151800110b6491445880ed0a3e14841da826d0f2212044168799113a477404e81a3046213c416c8425174e23321dad1ab0d961afc3f18491235108a611483b5086f11ec2b243b580a640dc16d91a2845308a4421890713c207c2151c235123508a62d781f180a624920a1c7631fc9043e0298843120e043c0a189e1231d050e421890713c21a42087c053228a16bc3484053821e183c0a1810f00a626340f241e18b9a0d720a1c053021e050c0f082290676112c087805302860784114833b0b9a14647cc900d0a3a14d429c82a310ea11b443d81f0845342ec2e6851b0a32430c2a7857483c3014c85e8749021d050e029810f0b9a1b1c3a490bd0a3614640f2858d000a050c151866d03c1050e08780530eae10dc85d410f8286014c11483b5021e41ca0a1c05304520ed40a19072881f229c3e740d18026034420f82370421014e207810f081e183c02982292101103e0a1840e80b709b402d8790881f103c029801d0bfe08a484085cd0a36146483d854f05462484156440f828617fc0298229081e42022ffc053045242043a4907c8ba7043c0a142298ba6050c11445d38452043e2e986e701120efc0878337138e4c420cecb1f0bfe4cba0a1c08b0ba61b9c3638143066e067431387d6833b4cbc19b8b93033908a6114888a8acb0b4461c41438116174c1df810f265e0cdc00781430339141e00f8f9a89971a1c2c14085895e0212261c54f03660242177c2ef24ed112e00d900c876b014c860822980a618b20f8d0c7201a24b4682921283db3f04376916081d30094308405d866a0b2a029c05d00a6007492288b101121b1c5fd811b0cb22274074822903fe459a074c01d248a22c43638bfb0236196407480d503fe45aa074c01d0d8e2fec0ff902680a7017402981ed0c1e44dc0f8860f1e86007441988550466106c074898309d107c61df808900ce183c0f8424384fe031a0f8d02505a21dec8b141ed80ba07b426586b083db007442188e903e207b4121913e83db068400e883b10f620dc42e891b0a4608b4433921301f610540f6809982a60264067808283e302241df876300ce40b202ec1f100ba3f0c1b0c01d03fd0cee2e6890280bb01740f880530676007492288b106c219c40ff916722ba45ac2e689030ece409a1b0c01d0d8e160c22585cd04ba22341a6851a8677007441983610cba1d8c19d4361803a0efc93b83b480bb07c402e801d03fe44e2151c4850bf2122c1b041f180ba07c41518fbb1f8219b415483b11ef23f2428e877a85470a8c0f8805d00a61b1c1df81590cda16c400e92451162130c8b08f4904ba1e448b744c3895e1bcc46589511e85056679e815904662f3420388b1113a44ea1b0c5cd0fa613ec26142a383e20174029801d0d8e0efc92288b10cf62fec151913f226e44ec3b385cd06c20d74376913c8a0b457c154902886c31b1c89b901f06c2) (q (ReplayFast.packedGroup 6 0x15f4421890704de0bbc31585550f761d8c2f584a3093e397c1a0858105450bbe82981bd20bd08ee11d86b084c716bc177857d04c6210c48d8521120e0c9c116826f20c245d48b885e90c550bbe01f80f30cfa210c4858876847700fc1e3417f83e2014c34d817f0476210c483826f0d620eec33692770b6509ae27b8f488477014c02d869b02fe16bc2be803f0d6205ec5ec417f8b5e14241e1817f05a2098a0bfc70911c215f4079887682c7014c34d805b047624942d7826b05de210c41b8907112e09bc0598301065205fc0d9816309ee3d240de8f3c85df00ec2be83c70d6109ae2d7803b04d6098c27b891b0a4208b47a5802702c2107403d80df05bd0a0e1368481013d08ee94181f100a61a6c1418763047644fa141c5af0a46098c135c2930af9098e421924d122223a428883ed10cd07d68ae82a9204d04fe481902080e703b423d8c390a3a3374168405b803a01cc131805300b61a6c58f932f059a0ba4135805300b61a6c58f82cd265e0ba43279153066e08348b381f522d21a04406813f070e16840bd426380e6098c029805b0d362c7c99782e9059a09ae3278fc284c7014c02d869b265e0ba458f8315066e1afc131880d05f61f3c3f980650e960d0c1d0426380a61a6c99782e9163e0b34327826281531b0c406835b042501ce054807300a6016c34d827d1f821fec039c05300b61a6c99782e9163e0b3413e83370d1a1eac1778073064a0c0c38386c30b620cfc8af8e49226e11e41f383fb01ee105c118822f11fe23f48e188ab23d624e410b922b23ae0a0c13592d724ba18ec36a876d0bce1faa19fc4a70f760cfc3128212867f02cc82e9007170e414a181d32f05d22c7c166833f066e2c7c166932f05d2129c3dd8303016607d482f432580a6016c34d8337265e08341b784070e8e0bec09f83a1054e172c23289a506490dbe02d80530d360bbc1f5827d041a0a5c14e836f0cd61afc2539161050e264c08a436f8cd61afc25380530d360cdc3dd80b3022a417c143899285df016c029869b04fa0bbc1b786c300a6016c34d833709da2c7a1b7c0530d364cbc1748b1f059a1e74181433fa2c2457c0fac4ab050e485c45d88b511722414455890918d607d2181c92d22dd0bbe07985848153014c02d869b015209f665685d1163e4cbc19b82a50fa20c5417387f3111902a602985a504fa014c8a8805300b61a6c99782e9066e0bbc2aa80a885df02cc82b427d80a61694177805300b61a6c13e866b0cbe014c58f8337193220348ab42ef80a609f48ab8af322850a4e33e830284fb014c02d869b265e0ba4496426f894a252a02dc4f700b5050e20d80171086255c474854f196a08f208bc4a50821016e00e805a80eb09841f183fd0889016e029805b022e050c03a829304de09f4357884303fe241c77f8fd30a7a240c2d085c3086a116a13ec3c10c0a07fc4698ff91fee49dc256827d076d0a4e1bc826f9f7e18c41e0862504de18147eb840705160df4495849d054e215c221426f9f7e18941e0860511a609bc361840705160df442b880d06ba01942d0874f0b124932137c3b91ff901d600e81170286016c029820d04de0de430281ff00ea3fe477f86c305de3f4c495849d1806203415386810716239c39d875105250bbe0ff87dd1ff509be08b814300b6014c7df826f0c0a0bbc77b8f030cda0a2a137c05300b6045c0a18fbf07821814137833f0cda2f5c145851d1f061dec801433f906e21747bd8fd7080e476c7ea426f80b6045c02983c311a619ec137840f067d0bbe1e0860511a63c0c2038f00829700840ff4143822e050c0a5805b00a6045c0a182ef07a207dc00b8fbf1f76234c7e2414b802e07fc7e1407583fe3dfa021c043024215c42e18517029601d4654839d06dd0cfe7bd88d31f010bbe00b83831fba0cfc00b83c105de234c1c7433f8466005c92288b101aa3f920a1c01d02850bbe7be86311f99050e08b805b00a6050c77c82ef03fe3bfa177cefb03ee0f4477b88d31e01050e0a1805b05de15b4177811707050bbe02d811700a60bbc3188fcd1fba234c1dc8fe28287016c08b833f08d600ac1e0816d00a6050c1c1446b83ee3ef2207cfff0e7220c219fc1171f76045c02d833f012a0e0e0ff8fe0867f0cfc08b838300b50e3e3db8fe287073ef401c83d10cfa168c7e2433f822e014c19f8fdc86f307fc7f4433f812a016a0f1c1e30e31045e00e8116855f19c415441e78ade12b20bcc3070e31045e08b805b00a605e441991c303ce08cc26c41e789223d020bcc05b03ce045c02982af02f205b40e781ff071e11b41c142af80a6016c08b81e706f205e6318840f055e0ffc1e88179067e0b3416382c905d20ca444a905311a64172207c631055e0ffc1e88f3d11a63d1a157cf41228605e419f82cd058e0b241748329112a415a0f3c2af00b612440f3437983fe3d120f3c11703ce016c1bc816d039e07fc8a3860d07070cfc16682c705920ba4194889520b50de60f381170706103c0f3811700b605b402981ff1eb21a0c1bc82d4881f07fc7b743838cb222a2157c05309e2079e207805b03ce07dc02d8053055e0b562b784c508d6145a157c67d053315bc93384c50a2e19441c18ce683cf016c0f3866d051605b42bb82e9125a452a0f3c05300b6045c1ff84f90cfa0a642b785170a36139400191350cda) (ReplayFast.packedGroup 6 0x499c2d0856f0a2e0d0429a872f249a10a4420434183ce15bc28b92670d0e0ef414c8537104a1f140388669197619da0d6c5d103590c8e0bd8ce6861f09f46568abf04d10c36341851705ea14dc18343098a2e215c29b87a9070a2092181c6830a36145c17785f10a6a0c1a177c51b0a2e102c2f885c519ce0bbc09342f58a2e230c2054275875e048422882750d0e086610c844e84eb1a1c13a856f0a16499c28b80090b421714926849d0e32339c06a82ef88520e5a153d10b050b1d848864277859a0c5a13ac25907ba446c3b0911880df189c39184da808715c41e7806f195a0aa4021426b8ade499c28b85a10a3a4934421849d11d2211c38c42698ba20cdc44687d084bf07dc0fac3bd05ae15bc337867d0bc6131414c87a5086607d40b840b1877a00e401480b1001d089e02282270c8a153c4ad425d80560e0212bc535061d083e02584c0813f18fc04f410d841e043211dc01d0ead08c6338825c845f1a2437841318d1604c20ffc65109d507d633c871683e7191c28d41f18be20bd20e6c191096d06fe24584b4812f1a2404b41a3878249820cec3c1001d05fe00f898081df1214077406183d6018208ec0190239031632880c48297006437241498a5a04020a3cfc9026b1d847e5412183ee0482095c8d3220d0486111856f0a36145c28e85a10a9643f2088d117186e3ea2087c725205d042e33e85170a36102c2ca85c50b760c3206ac1270b7614542fe836a813f16ec1d5836a813b4304030c01d013e07fc04e800110b6014c13e869b00c2454c89c84f71e8a00ac8b580d5204e1894357853d037e4bcc27781a322cd03568ed877b22ce14743388048819b0edc0cf409f813e0274029806100b6253c278860511a611ec8b491671872147428b8519033e15840b784bf076d027600e80d500c2027204fc361019a043c029827d024601848a99147013e189435792f3003a0a8c89c8177005e14f41eb409f80a609f434d806122a6451c81380210002216c8ed916702220b6489c4073813e01ca066c10b019a0184029812120b6415c0a59007003a07cc9288281120a166c82982a9120619c42d08b8d20b90486029810b04fa12da088c2db22d5042e06a9059019a042c088810f01aa458406a8061003a07cc140812104be44da090c47b02550446087858f046a129406a9137003a0c8c0f9915f24a224145d2867107e633541ac9024821f0354030915c82170354030805306c24672066c10b0242043c066805b20be15bc50040cd819a043e82a827d0769042e029810b0d3609f4090410b82420444087806100b6014c09a803f078208d4191817520ba1afc343810b0cd104d60b6823a824303548a280d500c205d482c411180b6018406a810f22ba416c8a3803b0ae20f3c09085170b42147408880210a2e1474000924d23d612742068415099a219c39784bd227104460fa801d0a9644e2087c0d500a6043c34d827d22a1043e0b680dfa2a212dc82b40d586c201844b940cd80c205d2035c08702fd0186035827d00c1027e4b4811106c501ce1b185fd06a1018602d806b010e01840bf807280c30074030806b00e701cc0ce8f4280e7162c0ce806a80c3016c0358053021e0734039808700ce199c0138661197e2c7c01980df265e0b34013806105d2027c89b905908f60fec1168231045e03349158b9f1162105442f86e2819b44dc724916304ca09b4134915f01aa03348b040d588f6129466a830b12f623fc2ab8551082e186c36e8527050a237204fc09f0d6103363a38309028e0a9a04fc47b013e30e4350826d0a4245d40a4917080e70734087806b00b600cc06a80cd226e01cc81240cda65e0ba421b90530aaa49143dd88331176127443f8217026a09fc0d980cc839b043c035805b039a021c4979145010e24bc899847b0c9245320e6c10f00d6016c0e6913708f600cc4499144839b073458f82cd23ba44cc13680f32275073623d897108f600cc4499020821f014c0f8915081ab0cdc58f8087039a2a0c1ab932480d70074029869b01aa01ac08782570cda0a2c1548605205609ac5eb851d0ef645d212bc66d0552408c12b84f71e81095e5eb851d0ef6456206ac10f0cda01ac154805303ee1a6c12b8f3f204208cc92288b101aa453212bcbd70a3a19b415481f7078609d43bd914c847712dc82a406b80a601ac087823b05de19b41dd814108ee175c8a886a122c108ee029805b00d6043c8a88843228a241c01f8bd901e6127449d915e821f0c0c12b823b00a61a6c02991350c0a0f041a0901f0c4a1edc13b84950826043c89f826d0d6e11f43b78bf28683000442d83c10682476c89d4341880e44f219fcf49080e3d1a181c2570546095c02983b906050c96013809e860745648aa86b70ee2243a177c4f71e85095e0358257226d0bae20a807e84af014c035823b22a2210c12b88e922be458c17587710d6d095e92288bb04ae458423d86a084af1d1c0a482cd058e0ba422a82168293210c47491dd0292478211dc05b05de08ec177825700d644dc02d806b01e619f401f88431216457a177c25707fe01ac8a242dfa28a0a8e421890708f62784131ccc71871095e029805b00d645448a1823b807e19f4279417f877647120b1c74f0741037e0138161083a0b7c12b80df00f501ae00e80530d36016c0b1817f124a03b403582630476))) (q (ReplayFast.packedGroup 6 0x440bf81e6810b014c0048003035a0adc0ad829900a607dc0298219006a04ec7d39077209a43dc0da8084856f014c14c805303ee00cc029834b035f004c0bf41ad835a430c0d78053053343ec3b090f8835f0a6485d41878832014c11692bf04b619941cf83a7056e0ce416482cb05d208540c388bb116a153c92882811252145c0d78a070d760f1423b87011f450a6620c8053043200d414c8fa720ee0a548264299806a0d4420c84af050e1bd43b08a56852b12bc4ba4259853241b43768f98844f10642014219875e011a107c4af050e159a0d6c053035a07de87a876121e506b601981ad1e5a433c16a841f080506b601981ad03cf014c1a541ad8066014c0bf801904b21d84868417f846e107c4218cdb129a24dc386877282f312e42374171883e255a0acc5730e1e146a0a4c76522ed04c60d08148824b431403091728243007c450410d803e168a021c73f089100fe021803f0a1503a6230851881b70eb414a40d584da42aa057c0db141501f6008800e80df007c151405b849a48da021c05b008604c402586870ade02bc93385170b6e1704107830919ce131202dc7490087010c02d817101a9010e074805b008619bc33e806e8087010c03e868709c2415a03ec10d0d06048c074807d00b6010c2b78529155a01bc93382190a2e2594090851d098a120c174817e821b03a40ac805a81d305c402d4095861e198c0d6407d8086207c88891250ade142c28b80390a3a049479b405b812a04c4021805b012a03a403e80d481d303a404a405b812a04c402d810d012a010c343856f01aa07dc1ee81e7161e438c80890e71e56005411b88a8821b0254098810d00b7025409880d5012a04c4021881f00b504c6077837512da146a086c095008642c4074c13101a9025604a810d02f203a41134299875e4112113d26700a616dc85d86870ade089a074c09502f2014c02586870ade142c93380af0072170418480e882f3043404a81790e92207c14c90ac82f305e4285410d812a0434057c7490cfa15bc93385170b6e083c38c8ce7015d089e1078322821b089c012810d012a0a66343856f24ce210c2db88e9041e0bd213ac5cf01160eca113c81f012a012c42c90fd2272142c695803911762f3479e410d8e9202560218095021a0446113915a812b0ebc021809504fa0444135d0eb0ec243a2088c09504fa010c13a804322ae025413e881f0222010c113c76122b1044602191290d0e14a42859267050e00e47b28ac3059a0b1c164829905e2044204ac043006e09ac8738f9f208e433404a90b10ade142c305803905d23cac00c892c812b1a2c04a822684d7010c40f826b00fa09d67f787611fd909ae1358687004a210c47482ef0ade09d2177c061220109ae8bf91110a161bcc01c8f4e82ff44d47a085f322a502be21880a6812b007c00e90cc80b7016c880407d9f5a016c7cf4043812a114406a804308a205c2021c09508a2035404a80af0022010c03e826b01a50256057801108a205fc183868305de0d0404a8288868313842f1866f155a499c4b2812104310c0e18182ca860f11440bf82ef02b10c0e3a1819885df11440b8817f815e0bbc0bf415d858e28e4173839d067104362b78517021a0572177c0390a150b5686780191e5909ae35783d90a7a240c28b83d70356157c6528177874a49ea03ec043015e0044228803902ee10bc246853500fa0e3429a85d884bf007c79a80152029035634381f704321a1c2b781f709c2142c9338517001216ec2e2853501aa20942148719060e206c439839d0f5103a60748c5884b3434c00b8f5283eb007c0098f3483470074283417b82f63bc40128ef682f7005c00c8f9a82f3011401c8c692159042e33a82a8815f1144057810b02e315bc34383bd0a36145c0b881f70cea14d42b441718d0e0ef455f81f50681042e05784510216056612f8342821702bc228868309c215bc2948aad0a16499c01c85a1021607d410c812102f60bba090c2e5197604460c58312821707dc0bc406f83ea08640fa85290ade145c1de86690bc60c5c23082ef039601bc0b840af8222042c0308f990242044408580af02b202bc085827d039e0444030850907d6411426392390b420ba4212415988a209f403084b7209102be2288111021609f401b812100c206d441b926f218e12ac05741218216079c08581f7021b1a0c0d1856f24ce048416a8517097614dc086410b88a20d141a184510d0e0d1410c810b0ade09ac12c81591f3509ae1a28451021609ac0bc8302868b042c1a2830c86a31d847d24345821607dc13583039fb61d847ec410b88a2042c18183438ade499c34382190b8a0c2428b829905de14d443988250f520e74414430382161144181817904b209c2181c451021605e4135822282f31a1c10c856f02b305e41548302821705640fb810b04e343443b090d2821715bc228868724ce168408582710647210c47482f4821705ec085415983ee056493385a104d64934255913c82b31a1c2b781f724ce145c2f885a102b20c8c2a6430d9f4a1d847d3427584e20bd2111d13f0ec245020acc3bd0222146c28b83450be2210c474830d02b1078e23c8c0a82f315bc9338517043216ec29a83d502f10486933856f0a2e17c40f141118446048413a81e70ade145c28e92670b420d0c16c897702210d0e228812104ea) (q (ReplayFast.packedGroup 6 0x55c0c080170bc21a6c3b1819300823c520c9c0171ec5052600b83eb0292055e3b28192818325640608157198623ea0abc0c1065e055c47d83bb03b219c44be41d99f823d0c8b0915f22a212bc1494157865e030447d83eb02931b1c27381e6818325640608cc3038d030619781490182032e7e38fbf094a18bc3b2869b0bc23f2a060c14901820bfc1658bfb038e17843e3869b14d216a42a7835081831a2417f818107d6055c34d85e107121c2c24480cb0396000c33880c082af16a417a855520ad05260a4815707d6079c0ec41498292055e346866d0eca1d8c143414983021a241f581e70696032e0ab8149095e181c3b288eb22e645b47a689290195079e17f868907761b1c2648009058e079c16543518dc2455a1a5c3bb0ce221e217ac6e11442255c17a8f60868b207c7de43438c3e075a1a0c765229d0cbe40f85848647129c24342ef901a0bbc28c430f91d20da2184c54f0aa620aa183c02704b10bce42188e9117e10641f8895684af14e42e687d309f6095a124c2f30492019217ec22105550bd620f91a685df109c2fd88b283c7129c20d81e280ef106c47a88e90c6a01dc25042d597521dda15bc32911110aae1df868525790a7e0048f43226e416420d84e9036a06b423b91610d8a11c424e8540850f45ac14391788533197c15442979eca106c8c042959ee6106c8c442939276218415542878cfe160a141c01d0f420a7a137c0210c09096600e82828497129430d4243894a005c4954129894a04a210fc6c30e66258c1d4421da2a625747a041fd914a07f466a421988f613a20c9c7631ee905fe32887a500ab10f402a41758ce6072437f414b807642f209bc03f217904ce1498174822f165c3c5410390ea21ec09840e58782039201dd0c7031a00ec1f590bb027609f48368159208a045c7cc81cf095e040c0da90bf053a052c792895921560a5c4034117a176183c20290be82071f4c11d80ac81db106c08b40d38836146c069851881cb02248f140d38a9e1822056c54f0dc101ce1e085cf00e61462028c41b035900ee01d90c6809f00f438540418b5e087a01dc041217e0144860803b009e00dc25283eb01ca184c29c8535015a411423489592156034c14e8f99039e0a5c40440d381c2112c093924d0b422aca056c04100a2073486040518076010485f84a500a21a6c13785af11fe4754303904501660ca441e84c323ed014601d802b008242fc25283bb07d601ac14e8f99043242ac14b828700a241143b2855521962ddc0814051a43e14bc0598193219616b4617403b808242fc2528f2500764304309900d002a24aa027d0c904fa04da026c56b0a1900ee7928041217e129410c90ab007641143b285550c0e432c47788f111ea2404440924304de41b499782e9042a04cc02787ba8077010485f8f25043242ac252803b0d3609bc2d7862f11fe47dc8ea854f07e603b40268051015a3e6201dc041217e086485584a500763e640bf8287218619b4297867b21961b742d692808077010485f80870076034c3da900c843312940c090450eca181c86588ef120209bc2f0906c8423006c30241518ad6049a076c03b060202cc0a88329036620f2069c0ed01a6143a094c12912be336a0bcc47d003604a20b8c01302e1015e33d866d005611040a080570f4a024a04fc21921950106020866d0cf6160c09d404187d61144007809f02f20844017879b077e022c2e987b5117a0104860821921f63e9c798904d095e004c3dd42198eca43020bcc17904230bfc385824b058e0b2c004803d0d8e079e0ef87c9101e11d462984dc82f3174c34482ff0712122451c832105cd027e04f82a906f614f401782fd0a4a06ac10292ed0a6249ea04fc09f0e1605e40d1c00903c905e617f815d82ba0b2a04fc08b043a173c0bc86550a32146c036809f08ae0cbc0d8846f0c420daa0cec5350e5d056e28c84630a35003e00790d502b642ba007c00f217e067435381a2833b06740d1c1a32166079c32d90ad0806007c85641f78a6e11620f3d0b70ec242e42e68427046222320d1c053027704ec865400f801e068c31c41ad895e336a0d1d0ab001e0676029801882ff3e641078f2480fb1d947d340198eca432a007c00f2182006413e826a8033003c85590c1217a173c04583b3003201f486190c71f3242ec4b58419057101f604585cf0a3614641bd845700da11bc1978621111e0ebc1b54019a18605e42e7851b0a9e146428e807d21763c9400c859280fb05e42e7851b0a9e146428e808b078200cc03e8593217505e62e785190a361634045853908ae05e2007d0bf2156003c0adc053019f43843b090de801f42ac0078053010b43bc3b090ec801f42ac0298299218602140bf800f019e00ac0ce815b0a7a240c29285c108ce108c622415b88960962067c00f00a604ec1a48fa71e6212bc2b3400f82fe02141df80890236003c008815b21e23cb420f823719b608444a6849d019e090a0add0c3077e0214044800f02fe046c0ad417f810a06b40bf90cf21e2061e20c801f080505fe86181f702fe42ec20c8187208a0d943bf840282ff0efc85d841903ce26340bf8295034507de83683af217607dc20c82950346100a0fbcf87041e3c3a0f3c41903cd06b60d6805303ed079e0078011080506b61df80850112003c008817fa176106420190ba82b7) (ReplayFast.packedGroup 6 0x62428c40698a7a00bc28b89030ac215ac620812707c616ec2fb808d023201a43da412f86f6149429e803f005e114c22c890307ae011c32887b5035605dc5184123887612141f14113846a34ac611869904fe0ba439e8735091104261f7839281ef071c47d40ed8e6e1b2206fc6c50b61031601f914c818319ec0bf40a5807e0f8204fc01d089500de0298036812b0f0404a409780764372027c04f002d021634081e880a3192c062404180823e6200cc03f07820062020c0510082005c316809d216501f634088170d39014604f8041807e010485e404587821b143408669008a1164328848508e5011629a83db08e5010601d80510d8a1144020803f002e0112028c03b008200fc1e080170d0204f409d8229037a49dc2a7800f12820bba022c5b1001d010601f90bd002e04ec02080532155010685d90bf094e04ec01d83c124ee0ebc13e9045006e06d4495877f10ae010486282ef0b560372020c681101a0f0420383090c990066203800e802f006400b80411f42207c7ce803b198601f2020c019002e00fc7ce803b19860c3200cc017103e052c0228017198600640204045802e00fc0a58045010a1a1417f838904f603dc0284085802e09f401f80cf002e09f417e826b008a0e2417f82cb066604fc0a4854f0d0a048a022c045002e02147d08f9b007e3e744ac86f91de102160428045002e04dc40f90d6810b005c042803b198609c2042c0170076011486083c101ee256485f801f1e4a129c0f1842b218a101c8614045802e021438580450295021666180188083021400bc0170082330c0a3404180820bfc165870b00060e2404b89590d1209ec1d7812f014a09f406f8310814b1a2417f8041059603041888389025e09ec08484e3045a256400b80a502f61b32060c0410712025c4ac801703ca00fc7e38fbd1f7e090c77a40518596133c30580a50f19005e02082ff059609ec1c4801701da0ccc028854f0a2e07cc19080c1039501460288041002e0e2407b80ed02ae060434280970caa20842d0851915660dac089877f14410606661811082af010417f82cb01da0ccc00b80f719860e243428051027e0444091854f0293145c0e581f2827f0bfc13d83890d0a2fec318866d048e0b9c12492bf0f4e1c6c35941238712025c32a88210b42055c28c40ed8082005c07b82ff05960e241668959198609ec34284cf0c160ce43c6828f014a138c11691e1004a260200bc041075e010400b827d071209ec385868905fe25640978489012e000c16580df8afe0c840c98513031606ea00bc041025e153c17f82cb07120b34344827b075e005c028813f0d36037c24480a50212138c116905f150e03b447588ab0e8104261b9833881db4194084906681bf256428481810246037c788802501d904fe17f82cb0712025c13d813f03ca00940c1814920bd048e82b90530c2609bc80340a586420b9c31881dc802f048c0288041071209ec385868905fe256404b8003059606b4097857f002e029401b827d032612240c58513064206ee08c82e6814b0094097854f05fe0b2c1948389059a2564444884323c21b842d088e9045a1464271851d04fe08f44018f60802f0104097854f035a048c0528016825f0bfc165851b00e229a2052c04107121a2417f827d09120c84166895904f6014405281bb227a3d244ae812f05cd06ee1c4809723ee16840c940a5859a44d410e863105cd005e020803f035a0a741c482cd12b20bfc0918051039e1a6c30581b50a9e15fc0dd91571e92129c00b8a59014a01648f041bb8dc2008400b89811e82184c78441ad80820bfc1658389012e0b344ac827b024601440f281ad0f5e0ce409f8a6906e6153c271822d0e8222b445891d5150e2f347a4413f87121a2417f809703ca122419082cb04f61ebc19c8a6906e6138c1a3822f05ce0a64111412f8c6245a207bc2ff0596330c13d838905fa0aac19c84cf051e29a48dd834709c501460288041007e01dc661914e80a303dc01280510546010207bc04101ee010402881bb08a209f401b8451007e0bfc4ac860b1e7e44cc8a5854f002e30dc09785a1027d06ee01f83af20a906b62e7808b032714641c4815795664bc41b540518082014402080f7807e032e8a780778ec24532028c03f0712025c0f29142808301447e080cb00a201dc0209151004a210c483847b01ed032e0dd805180a2055c06587650325055e0d6815700a2010401280cb0ec6210c28788f5064e17743b29001117e401435e822e8197330c020802502ae014403b80ca835b014403b8fbe82af0d14028c041004a055c191805083030604661905e80a30104012807702ae01444ac83c3035a1d940f341ad8eca46b414b81ac80a325646618f4100a2455a0abc1d91986055a0f3ccc322b5076603b8041004a207c8a1914b05fe08e44a982cb229e0cdc34d407783b201dc7e041d983b201dc0c0905883b301dc02081d911f600941e185d3024642043858959053d076603b81bb903e45120c9c1811f15060e0c0904080ef1d8c0c18cc300ee071a0a4c16d0f5e26743704077829201043fd870b001225640c086c7004a064c788884300ed064e2aa87630dc245d20abc70b008a0d020a4c70b008a15f2020c041226e010435840c1848e0192020c32f0182256400b8f43002e06ec00b80411986055a020c0170292)))) (q (q (ReplayFast.packedGroup 6 0x64c41b887b082a217404c80f880b300fc016828900b241f483d86f71e3101660168289007e016407d802d05120f040b88189030202720c4c28903563d2c20d8193205905c601682890312027604e8289203e3cf489c8875031605c20c4c0fb005a0a241e0866f030206ac37b8f091e92040c30282cd03123d020d5d01f227a21d443d8605020244d42a7860f0dc23eea0adc5cd02b5064e41d8957031721ec2a781008313046418b41018342145c28d851d0b4204044999220830319bc2eb40fb89a200b4144803f030201668998f3f229a00fc0169021107621ec92288bb173223a40d0852d08be04c407d82cd00b221320c0c02d051206020c2c52d0fbd03960e680e5075d060e3628cb28303088c201841b0af1017617c805c813b0274201411783e2045c2a6417f956e146a0bdc333180105de3a68ac882d3006c81241658052095425481d0823b19cc1e58419023905861f492d5087e0fba0aac0290f61028e051815480f700a412a81d10fee214403d8395063e05920aac02904aa07442208851072a01fa02bc0a300ad054e1188257076105161dd914d22b2422493b917512f218148b14123920e23d47e4896722b1046600281e4821b21ec909409d8832027204dc1451e2100b6023809b0446048c04d803f0196048c65d82e5058e0dc417485e30cde026c01681eb021a0ce41a78203045a085445d9243050204643b0916d003e0c3a08cc7e90e3e1f02086c123021a178c3378673013607ac37d8221022204643b0916d22e616ac7e541198fd21f042d58fc8821b043404d80470445043604d81230bc632ec17282c706e20834016866f0562054c19c82e9007e011c06b8313031605540868119065504360868761232d055628c851d0a36153c05d801f269e106c14a87611ee1054e1d3834f0ddd0546362814c80f7081c428839500f505361e09270828f0f0416b413f8ec2456a096c6410c320cf2091c09b01ed047e28e8852821b07ac47985e2813b106c7a2409b821a026c2e6812d0fa5026e2f1810d005a0b9416382e9027e054408c859f13a220e404e8cbb066a174c31281eb15be0ac42c2815302c2019401c811f01360934175411f823e420482c801f024502760a3810d0b3e274441c813f0bc6054420c81eb023e04fc2f1815108320fac339915f013a0ae48b04147827e00b42f182e5058e0ba408c8150821b0434357803f029a051c31282a525e614cc28e8853228504360a681470bc600b417282c705d2054408c81570bc611ec1728b1f0ce619740f58169021a1d8c0aa87e8821b45148af8039021905a67a187630eb23c820abc92522a1046650581191175054633785a6829b051c023813f007e44ca0a3c147029a01bc0a685e3028e061c3379152829b178c0f58047100a011c2f186730cde051c0a681510c4a0df401682e5058e0ac403282a515be081465d82c70562073423e927b049a080c1328ad503fa03f489e41518bc619bc0239138829b011c89a4147829a051c09f85e30d5205420aad163109642220a8c66f0ce607ac8d791b305ca007c4318b1f0fdd05360a3813f0bc619bc33991a3235646a417282c7060241a42aa83d2828f178c09f814708f619bc3b187bf22b905268ae841912f5051e3b19150827f011c3588047226d04e60379158826f0544397412f84964562096c6af0bc60b9433988b30f0e0b1a054c8150151027617282c705d2178c0169145025a22ec10b821504fe08b410185e30ce6189404e8278825b011c89b866f22ba19cc8af82810e3d048e0da812c823f007c2de82d50fd104763379167122a263a08cc23708420472089c1c9040d0426340872081fb0e8426f872a81a345348a489152265033e40684df0e76151426b86211049031689c8fbb01a23cf2054c1ed0fad027615d83a0811b20343618c990152082a023c04700c2023415486750c6200bc29e851712060abc020809d012f158404b409d80c200fc0a5409782de12fc130844507c502360238305013a011c03083050c59021631f85c7101e22da034c1c90519011e07b810b008e03dc1548671011a19b432e853d0a2e146414c802f077601a40aa80fd12d20f5c0c5818505960b241748787059a14642dd85170a9e18642d0803f041a021400780c5082a13340b4844d09a60324281827f0e62053404b8f2921b211fc86d40c587c604e423b850109ea116c46880c8810b196400e83fa80d303dc29e802f0a32023428b8619008e1bec2ed85f7023e0b8c15486710fda0f8c20a864b0cda07fc2d0803f041a01a400780cf0a9e00ec1fa808511de1e1c480886f0d5901a607b853d005e14640468517008e1bec15486710fda0f8c20a81ff0cda215c3d4854f0cba168414c803f022201a40628761229d01a61fa88eb11de23d449489012486116c22e849d022611f48b34047811a03dc106806902aa14f428b81910ac2011a034c08d01ee14f428b854f055219b428c86190b420a6401780690b76108c1f1813908ee13d427f865110ae1ea4020865d007e044422d88ff23860424695827f0e6a1aac24441099f8620848a34069855219c429e85170a3218642ed864b00d1023607b853d0a2e146430c8299005e14941bd81ab011a081408480a6811b03dc1bd820d0a4a14f428c802f035608140538123025d011e29e803f005e011c1b387b5011a) (q (ReplayFast.packedGroup 6 0xcd4031816302d5002e33d866f03021b0c406800d000e002c0218c9900f6321c19a82c300ca49a43c6824f0e9e164435a92ff0e6100ce0088157006619d4016801105a207ac05286b125061d8c5c387e8814b40948af91370046320202dc06500520934101820101f900e619a8038806700cc0088156806700cc052802d00b64a0c0738033163e016c096858a81531d8c0a2913e814b00a418b405b8022454400880e700660294016805b0052028c1058209045a06dc16282e902d22682052c33505f60b1202dc317002200c41638f4305d202ba021c007062d00e636180a88067043401980a500520b7417080e7005a010c032824d00b609941ca8039124a1d8c8ba917122d6453405fc47d03f900e601c81330c5101ae16e810080870cd417d88111056198c64c4033821a01ac052802905c2004401681a9204a45448af915d02d242048b0847d03421cfc02186a11f82451401980fb0aba1254584406b805a0044812801122a2043400880a522c6457c8ae916108fa010c7e0806b0e4a44da052c0a5005a02fc09081310c6600b405280bf024204c4009902910c6402a098c925025b00543b1917110c64222090c58b0149043616e82e101ce040610982c3021102fe07380a5017e004c99782e9134208dc4b940bf8022167a052c0a501ce04045798011059a00b47a1902522c6457c8ae908122c22e9404c873f046e24d43b48696814b0404073932f05d200440168f43014a02bc8d1919d206e04348be40afa26e11ec057915c814b0ef434386690a5e0cdc170803100da029405f803500e616fc0d285ec821b14b42f9410180220b8416680e7005a04340808121025a41fc8d1919f030a40da096c2190b0904867b58f671ebe21247864101866e084c080915108f605242c2410d802244dc008915101ce0eec93b8011005a04340188121002245148ae8237083e457c2da916082433d5c7af81291ed1043e4d08f43046e4572086c01300363c32080d1a1207a1c948d840fb885e071460280930bf2099a05ec0bd09a903be32884390125039e00880f6816f02dc1f240bf82e6328205cc039005219d4077842f0236301404987110b3202e407340a385ba094203dc66f05ba094c10440738596066c0cc82fb010e075a036c54703de0fa201ac88f0c020fa2008c02d006a02740088059866e33742e88cad00da223c02c4011807e0044065404d8ce603ea008c0110cea00c418b82cd0092147401a802d032211a40268073205a418407f8f4a80e71d848178f4d01fe418a026c09d0cea00c418b82dd02f601940248539017210ec026842280b3021c1814011806a00b4008805904ea173c04586c10e8a146428e851b0a9e44fc0bf917107461204237849d06bd01660088139227d004601a802d0022016413a85cf01161b0428d817f0a9e0e8c237849d07ee23ac8f5876122e6088c38f916c80b300b41118761021e0442008c035013a00fc1e0802d0cde016413a85cf0116060c360851b0a3205fc1a9854f0a3a118444783a3032e11bc24e84dd017e0fdc039931100f623ac00891eb04460f2c1af841b0201016601a80a30cde027401f8aad02f619ec0348065039200a402c87530d6629843d284470c9613f46278700820312047a340a38cde00d404e802d155a05ec0a380650d92093c3a787f514c21e9420a83970a9e0fd447591eb0446048409f409d85c2330202cc1fb049e33040324035806a00fc83e8059006219d401a8317059a012428e803f005a0264810403580b200c433a80a302a600d4016809d20fe402c1089086813b016433a809d014503860968ab2814700d484480f5006b01640518035014300c433a831705ba0b8402485350a72300c03281c901424a7c2478136806b016401886750146054c18b82dd009214d4284802d020200d408690230a0a40ac81384a508fa20d41858043083e153c7bc81cd1e121cbc0b380e0806b016401886750146054c0168101037a00d407cd023205603e4094410d8782040e33a9276820300c433a80490a3a0c5c1668098814701640188675062e0b34024851d005a040404c902c806b19d405180350635040602c80310cea0c5c16680490a3a1d8404c802d205d03e601680131e110266086887480b300fc016874500b241f483d8099044e420a04cc059211241ec016809920fe03e407ac76121150266844872520150166016874500b200a401f8099204244cc8a6852d02060b3418b8673121e452204cc02d0e8a016407a913f205a064c04c841922d503d607a802d0e8a0164014810102e20624098902702b6408a0c4c74501f202648114171820200b43a28059005205c40d681318a5a21d40c3890f10f6459c098867304ed05c6016874500b202640c4410181ea00b43a2901f226a21d443d81010a9e232c24e8171044503d6016874500b203d40c5902d08f602643df916a831703d4016874500b2062c0d5847b106206b60c3902683570f040c08099080a40aa0c5c0f5005a11ec41881898ec240ba07ac02d0e8a016480f88750132210c43d88f50202153c49891c11f7644f401980f5044505c62e682ad074605fa04cc7f704aa0744166809881f30f0407c40fb80ca072402d40f98d8e0b5a07ac09d0ce60df46438029155a03d4256856b06ba01940b385b9049a070a04ec3c124ed026613281a110ea) (ReplayFast.packedGroup 6 0x1b40178f77007e3eac25682111f6901d60368fb308a200bc7bb803f1f56153c2b580750a260d747da81db0c0a0c2c351802108ee3bcc020867504b901d6036802f1eee337428c81c11f1e16844178040805f00fc0368fab0d5e02147d48631067614f4481802f055e3eb428b85c30c26158409380751f69021601f806d1f560f040378fad07621f4c28e854f01763ec448787b71f650206036803f093a03340ed407d8cda01ce08c815280db0004030804080ab19cc176865700aa044a035c6730bc5010e02190fe800f046400340638782101a02fc02b05420fbc0a040538002014a02ec0e90a32146c24c818e80b7023c2048bea80af0f0408a4055847e072412087f30b0d01160ce85168087000485e8061229d00d622c81f70a76049c014c0a71565003e13680be8013003c03080cb0052003c0048011006a150c000823b00c2010c07b81870286011402a82f30ec245b444d917280ab247449e848104da243c12c86db004e1db47a54045906e217402282f30ec20b6c8174045923a24f4240826d121e1b6c911876d2059010e03080f700c22524268401180c2088a004c0610002011c04f804302da04440ae830105e203dc340813d01be01f402380450a4a059c0028009122608b400886588087011c340813d00c200d406f85430086088407b40438002027c0309083059e185c0ae403580c20442014c0350052003c030804300c203dc111802511a601368b9804b8ec245c2021c66b033e03da01ac029001e0004023809f0d0204f42288707006a05045eb85f9092e05dc1168912806b0004023809f0776244c922823311620cfc78487671e9500a6007802900c2071a019c021122500b68b6876122d500a60078001005a08ec014803322ba1aa489b4033800208ec4898235054644e2016c681027a0004023809f248a244c458823522d6409c3b3916680530b7c899400f801e0066000862c801f00041068019001e006400090c100020f043468041217e060c06e80aa80330004860806f000242ec0008041002604ea00ac06f0031004e03083c10002052c36192770d0206f4406867105de038425685d10a2615cc2b0809702de001400184bf09be014405a837e8023108c040400d803632f2003c67502a5000607380010016001c000889b01ce001c0098011001a000433984cb0ec645d43b1859f22d606bc8a64013802a004c016828901ce000400882d11e8640948b18b9911d217bc31e915d01e6451200ac0130d62004c0089136801b001c00086730a85001e00080070016039a003c00101ce003435f867305ae001c00a8c87180601a2006c00d002600a4016801105120004073803305a219cc57380a90ec645d4097914c8067039c58f82cd001a004c01680110a5e0152006c02d002200a400080e715ce0032014c00101ce19cc3d18681101a001c6438c03002a01a40e48109040e25bc10f401381ce000435f8673002200b40188013091602dc00a8a370fe20e440e481be802b0b7415882c68027039c00083bb0d7e19cc008802d05b21e8c16b800b001a15f407380010d7e300c3398031062e0b740e48c8700ca030c15982bd045a00b400882d907761e8c16b800b001a004c07c801b0085004e16c83bb0f461b4c99783370a5e0ba43c2821518b622ec92185cb1106026c05e83f903661d8c0648122801b45448129161228a45747a184a50d45002e33980a3190e300c0264001802200b400082d10016457c487913680171d8c8b8890f227d0006008802d250a039c00685d30002002c01680110172021400985b3003615f400a805d0236075441c80ad01210056073800d0ba600b4008800b0172000400985b3003615f40aa8763107242243769060802700340738085001600a433a81610a3a00441df86c705ae00042e9915d22c6457c84091610e7e02645d282cd0ede24f436b8602801700341df80e70d8e0b5c0008011005a002c16880132506003407385d30d8e00041df82d7001600b400882d10026005406b82cd0132222a00ac58b0ec645ac89f880120c1004e8ae915f1e8644dc8b082370842236c0af400b801a0efc07386c705ae0004008802d0cea00c4265800b20563c2481381af2041002e2ea800b0afa0efc00a808923c6004a00ac7630b3e20e4107916a8027162c3b1916b00be4182005d15d228a06bc7a140018026039c005800d00961b1c008802d0a8620340be814f190e300c03582c705e2016c144801505a2034400080c523d6047200ac0e700160034643806b0d8e20340a78c03058e0bc402d8013002200b414482c705d2043a009d26d001b039c019800b002200b400680b100ae0b442c280130d621d8c0979174802700d48a8400d802600540068925005a004407382d100c61ac43b1908911c245c2031cb1f0a5e0b3402ac2d10ec6167c81680ff20c1003600a801301ce00cc005866f002200b401880c1001a024c216866f00870f0c0544015802200b48a88015006b0b4405240158022039c019800b22c2454401680130cde00c40608093085a04a48a240138066039c0058011005a004c02b8744802700b4008803301ce002c00a80130b150056812801500463d0c02b9136801b19bc04e852f066e19ec01a806d00e616fc02a400b8cde06040038043001601ec00681d080ab19bc077812702e60152006c66f011a))) (q (ReplayFast.packedGroup 6 0x3d2c2378067074629fc24d402f823e005600f8481002a0f244728901005d005600a893d120a00be006802e802b003400a8905005f422428c802d8b42173c4f09158802b003400a85170a9e14642d090890b9e47dc8ac40159162106420d8415090245ac8ba8f4b00b6432413692070ca61b6411682cd0a2e1cf435c8781058d00360068013000e441c00a801f0802026a00ac015001a004c886400d802a0004037800d2196014c85f400d802a00ac240801f00c209b45de8f4d001a0c94817402b8002001c09240158026007c0038015090200ac00084e9044e30ac7999105082a020c12a866f03a20aec530402b80260054240802b2156035400684e920260c1c799402b802a12043d5813b04da2ef40068761205a0c1c7a540158096001e00a800700260a9a00ac0150002001c1b0813a802b001c016800700c6005c00380630056000400a803b003a1812015c89b0221005e8bb876122e9005601f80070195004e38582ff071200bc00b400b807e01dc0214007802a002c338807306da1b4c35f802b0782300c0228035075a029448c87b70d02004c17880970102182c02e80070ad6158409382d300ca03ac61f80c880cb19c424782730dfd01763d5803f0085011635f83310fe601fc51c4035801619c4154801518061b4c173806505920b1c3c4800b0da6146c02284b1091e1d5408340158142002e1e080150af6005435f83c119f601ac0058001006a01742d0891680bb146c02e834c806b1eac88080a70109002e00a800b078215ea005c3b9002a000401a9117007e443c33987ab222a002c0fa80af015201a2057c001007e443c79a8a190bc6097a01ac0150d7e19cc0a64015806a42ec01a804f0f5600fc00a803b008500d60578061009e02c43078085007e00d487f40b1803a440423d8263220200740d340af809e018487e40ad8ec2029a055c041015600ea054c451014e443403a80ad0fa5029e880860f2219028e023902c813704ac88040978522074a047c03f21fd023645888bb1219021e33d82f10f4e1222038c07106ee248c28d40838cde059201cc39b007101e6036834880cf021c0334013807e004a01bc001006d016e12a866f0cf20c6435a874f02c9016602080ab029501560008061007500f603080f6802f00f400b402b80b20eec369802b0d0a0bdc027803100a9016619b805919760a9403c8059054a0cdc65d804f00b6442a03cc0610319016e02780a280b32c7c9978315011a19cc07886bf05ce0c741aa8357074e0164027832d0cd6197403c86e9101a1e1c3ae8885187e102c0a58061146a016a03cc6bf00b20234339804f012e16fc3358b1f265e0c5417383a704b603c418e8355065a19742e983370e021e5c0828493096613f43d4804f016620343c383990816020c0a58061146a01e4047408d8d7e2c7c99783150ba6023404b80f10a921c0c37e84ff0f2d023664380010d7e016458f932f062a174c19b817b0166002c2f08ae700ca072412f9101012e442c51a85a10b9629f404d874b0119026e000809a811b0afc15a82c10eaa081c26a80050006031c046409b82ea11dc8f78868812f1afc19b87d70faa1fc43f981b1066e066c0cc8087016606e202cc3370ba201743ea402b8ce200ac154827d190e0162015c6d3265e0cdc35f802b00fd024e000804705cd00ae33883bb24ee0b64015800100c2052a015c337265e1b4c3c28c5b0b420b641dd87b70ce249dc3f98b1f062a174c880910b012e024c895912d094a117447f91d507e6105420f8f3905a6002c015809b05ce14fc96a40978ec6447a03fc7850f9d01a62529100805300c41508bfb0cf619d4170804900ca01a429c824f040e0aec2ac8ac9024e00a4559861d0b86171410d80ec8043144c04b401b803601d425383c1125600840818040803701d428f9012800f0abc338801b000e01fa00dc6710e0e006a03fc19f2035001e885807f220208c4003804101131c7436f407f80ea129c03f86750c86010203fc3c124ee006e01f807300ea022488082a900fe406c00d892a80ff01cc88082110552404a009c01300d900d600f82a70126440c1e0862510ae300c0328403082a106c20c8f33220a009c3db883f220e234c88080350346038c03f40a588a6056407281cd07be150a051c7632205027e0499102813b08ac00b409b946e1c9a049c763221502462e8835c80f301e45e48bc70d1e2ed203cc07919da1a4c65840798d2a01e2047cf3b2256448488a90190bbe4142046c19b06860652044c089223a12ac8914089895e129c8934081873a036a017c2e1005e077c04082ca80eb01d42ce40239f92008c09a4009807e0022017c245005d02060fc83770482138a03ac0231f721d847db40238046005c17b8c87048200be17682ff0712138c16581f9044a077a011c03f00da3eac0178f7700ea3ea401180851f5a022404685170a9e234c46580811f65023640686810d860534042803f08c2126426b80cd05de16e408b408980da00bc03a80851f5a3ddc7d48023007e3eac3028fb4810b00fc2e683b10fa62acc02e84610ab6109c14d407580da00bc7bb8fb700ea3eb44a283b1000e3e3c28e877b008101d6036802f1eee00fc1e0845100ea1edc0de8fb303b605e203ac45100da00bc7bb803f1f563ec404285610ad601d41b680810d46049c1698ef2810b) (q (ReplayFast.packedGroup 5 0x1e00181eb009e00f4002c09f0007002400a800b0006004c336910b05160a12001c005003a003400990fd00161a04003800503d6004c0018075007e442c3b0910d0d8607841ae80cf095a0244880869b0b4211942b9801b04260adc827400d800a00940078227001e004c003800d2261003e009808e800b000c0208001003e0052001c0090026442c056801322160a142288017000e005400586c3007206f401085c30d0207340078011101a074c002800300a205ba010c00b000e0d7200bc013221602541424015802600b2008c5610a6a145a007c00b000e0d7401084ac80130024005c00f00220b2c163800b0cfe0052005c011001e19ec1658017066a4cbc51c82c7001619b415485630f4e00a4173400b8016005c02a802c802f001c01186c9001e2fec0118223001604442028016804700ac013800b00a6005c000803b002228e4163800f010e024c8a08143004a008c7a640278016014c00b80010076004451c82c7001e1d840438093227e050c0128f4b0047231c00882cb00e228e4163800b001e021c38282e70a9e009c54387b1004500ae153800b001e01f40154011802200cc017800b007601840058007001a0132008c033006200bc0058011007500ce009802d0063001c005802f0076003c336803100c2015c364803300be13dc2bc40338b822aca018c013001e19b488582a9001600bc01d8013006900be007866f005e00c403d831705f600a2017c013000200b6005802b800e441c00690fc8017004c0054015813a0b74112400f807e003c8a680130ec2010a007c00f0076005400fc6750062012428e810b0002004c88590130ec2443418b8095059a026483c4015801e00ec00a8001002643f2007c01f002a004c007910b227e08d401980a2801f00b4007802b21fa01d4142802f006b404c0038088805f0cec28f910080571d840368fcb00f200ac25780d8805b4424030802e801f003c00890fc801f001c0169107001e02b2016c01d046a011c0308761205e2e94046401fa2d600b401d876122da018400f402d8002007e0099104802b004c0068007220e003400380010076253c8b3400d805a00342e885cf0b42005400982850002007c088813b11be1dc4141400d802a003401a402d802a00340168035802641e401b80f4805b146428e8853005a0054240851d000e146c134813f0442178c055826d0c2900be3b09176805b007c240851d079a23a491480150a36001c13480130ec200fc886915b205e00043b38058802b1204006801f0786001c1e080150a3a0f3447188e523aa2404844802d005e4564110808b02a2146c8ba854f150e008c1fb80d3093a) (ReplayFast.packedGroup 0 0x4003801900260012000c003000e430400080132205)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41808 : (runProg 6 (evenMask 217) (s41808,get4 s41808 0) p41808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h21 h50 h57 h70 h73 h85 h89 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s41808 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3226,Z7166,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z927,Z4812,Z927,Z927⟩,⟨Z1800,Z5501,Z1800,Z1800⟩,⟨(R u112 Z2389 112),(R (R Z6354 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z191,Z3427,(R (R Z7427 u21 21) u85 85),Z191⟩,⟨Z1155,Z5016,Z1155,Z1155⟩,⟨(R u6 Z1943 6),Z5713,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z6560 u122 122),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨(R Z484 u9 9),Z3665,(R (R Z7570 u21 21) u85 85),(R Z484 u9 9)⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5156,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R u112 Z2071 112),Z5865,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2784,Z6743,Z2784,Z2784⟩⟩,⟨⟨Z646,Z3885,Z7747,Z646⟩,⟨(R u96 Z1607 96),Z5306,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2253 48),Z6146,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u123 Z3035 123),Z7048,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u48 (R u32 Z3280 32) 48),(R (R Z7229 u21 21) u85 85),(R u1 Z43 1)⟩,⟨Z972,Z4867,Z972,Z972⟩,⟨Z1834,Z5548,Z1834,Z1834⟩,⟨(R u112 Z2432 112),Z6414,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z300,Z3456,Z7475,Z300⟩,⟨(R u32 Z1209 32),Z5057,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1980,Z5757,Z1980,Z1980⟩,⟨Z2666,Z6600,Z2666,Z2666⟩⟩,⟨⟨Z511,Z3741,Z7599,Z511⟩,⟨(R u96 Z1452 96),Z5191,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2144,Z5960,Z2144,Z2144⟩,⟨Z2823,(R Z6790 u122 122),Z2823,Z2823⟩⟩,⟨⟨(R u6 Z676 6),Z4720,Z7799,(R u6 Z676 6)⟩,⟨(R u96 Z1646 96),Z5353,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2295,(R (R Z6188 u21 21) u85 85),Z2295,Z2295⟩,⟨(R Z3077 u59 59),Z7088,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3326,(R (R Z7295 u21 21) u85 85),(R u65 Z128 65)⟩,⟨Z1017,Z4907,Z1017,Z1017⟩,⟨Z1860,Z5582,Z1860,Z1860⟩,⟨(R u112 Z2473 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z345,Z3510,(R (R Z7505 u21 21) u85 85),Z345⟩,⟨(R u96 Z1247 96),Z5075,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2014,Z5793,Z2014,Z2014⟩,⟨(R u113 Z2713 113),Z6640,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z548,Z3821,(R (R Z7651 u21 21) u85 85),Z548⟩,⟨(R u32 Z1523 32),Z5231,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2180,Z6000,Z2180,Z2180⟩,⟨Z2864,(R (R Z6821 u21 21) u85 85),Z2864,Z2864⟩⟩,⟨⟨Z741,Z4753,Z741,Z741⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5393,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2332,(R (R Z6246 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3135,(R (R Z7111 u21 21) u85 85),Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z172,Z3380,(R (R (R Z7340 u21 21) u85 85) u122 122),Z172⟩,⟨Z1040,Z4934,Z1040,Z1040⟩,⟨Z1900,Z5651,Z1900,Z1900⟩,⟨(R u113 Z2509 113),(R (R (R Z6484 u21 21) u85 85) u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z386,Z3632,Z7538,Z386⟩,⟨(R u89 Z1338 89),Z5116,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2032 48),Z5833,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2768,Z6686,Z2768,Z2768⟩⟩,⟨⟨Z593,Z3862,(R (R Z7669 u21 21) u85 85),Z593⟩,⟨(R u32 Z1574 32),Z5266,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u123 Z2218 123),Z6110,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u57 (R u49 Z2898 49) 57),Z6859,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4779,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1759,Z5453,Z1759,Z1759⟩,⟨(R u48 Z2351 48),Z6314,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3166,Z7139,Z3166,Z3166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3235,Z7180,(R u65 Z24 65)⟩,⟨(R Z933 u81 81),Z4818,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1810,Z5507,Z1810,Z1810⟩,⟨(R u48 Z2404 48),Z6366,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3433,(R (R (R Z7431 u21 21) u85 85) u122 122),(R u65 Z233 65)⟩,⟨Z1168,Z5031,Z1168,Z1168⟩,⟨Z1955,Z5731,Z1955,Z1955⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6572,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z499,Z3672,(R (R Z7574 u21 21) u85 85),Z499⟩,⟨(R u32 Z1420 32),Z5161,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2083,Z5869,Z2083,Z2083⟩,⟨Z2795,(R (R Z6752 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z653,Z4148,Z7758,Z653⟩,⟨(R u32 Z1629 32),Z5312,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2260 48),Z6154,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u123 Z3045 123),Z7062,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u112 (R u96 Z3306 96) 112),(R (R Z7233 u21 21) u85 85),(R u65 Z64 65)⟩,⟨(R Z986 u81 81),Z4873,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1845,Z5556,Z1845,Z1845⟩,⟨(R u112 Z2437 112),Z6426,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z320,Z3465,(R Z7487 u122 122),Z320⟩,⟨(R u32 Z1216 32),Z5061,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1991,Z5764,Z1991,Z1991⟩,⟨Z2671,Z6608,Z2671,Z2671⟩⟩,⟨⟨Z522,Z3760,Z7611,Z522⟩,⟨Z1466,Z5198,Z1466,Z1466⟩,⟨Z2154,Z5970,Z2154,Z2154⟩,⟨Z2830,Z6797,Z2830,Z2830⟩⟩,⟨⟨(R Z718 u70 70),Z4734,(R Z7805 u122 122),(R Z718 u70 70)⟩,⟨(R u96 Z1650 96),Z5363,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2310,Z6202,Z2310,Z2310⟩,⟨(R Z3104 u122 122),Z7097,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨Z141,Z3333,Z7316,Z141⟩,⟨Z1024,Z4916,Z1024,Z1024⟩,⟨Z1867,Z5597,Z1867,Z1867⟩,⟨(R u112 Z2477 112),(R (R Z6467 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z350,Z3564,(R (R (R Z7509 u21 21) u85 85) u122 122),Z350⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5091,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2018,Z5807,Z2018,Z2018⟩,⟨(R Z2731 u85 85),Z6652,(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨(R Z559 u73 73),Z3826,(R (R Z7655 u21 21) u85 85),(R Z559 u73 73)⟩,⟨(R u32 Z1534 32),Z5242,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2186 u122 122),Z6008,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2869,(R (R Z6825 u21 21) u85 85),Z2869,Z2869⟩⟩,⟨⟨Z748,Z4758,Z748,Z748⟩,⟨(R (R Z1735 u33 33) u50 50),Z5400,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2336,Z6274,Z2336,Z2336⟩,⟨Z3147,(R (R (R Z7115 u21 21) u85 85) u122 122),Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z176,Z3392,(R Z7374 u122 122),Z176⟩,⟨(R u6 Z1112 6),Z4939,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z1911,Z5669,Z1911,Z1911⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6534,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z404,Z3641,(R Z7543 u122 122),Z404⟩,⟨Z1360,Z5138,Z1360,Z1360⟩,⟨(R u48 Z2041 48),Z5842,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2772,Z6700,Z2772,Z2772⟩⟩,⟨⟨Z616,Z3868,(R (R Z7674 u21 21) u85 85),Z616⟩,⟨(R u32 Z1578 32),Z5272,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2226,Z6120,Z2226,Z2226⟩,⟨(R u57 Z2949 57),Z6865,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4789,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1763,Z5473,Z1763,Z1763⟩,⟨(R u48 Z2361 48),Z6322,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3180,Z7146,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u123 Z3250 123),Z7207,Z35⟩,⟨(R (R Z957 u3 3) u17 17),Z4825,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1815,Z5523,Z1815,Z1815⟩,⟨(R u48 Z2408 48),Z6380,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u6 Z262 6),Z3439,(R Z7450 u122 122),(R u6 Z262 6)⟩,⟨Z1193,Z5044,Z1193,Z1193⟩,⟨Z1971,Z5745,Z1971,Z1971⟩,⟨Z2646,Z6580,Z2646,Z2646⟩⟩,⟨⟨Z503,Z3706,Z7589,Z503⟩,⟨(R u32 Z1431 32),Z5173,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5875,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6767 u21 21) u85 85),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z660,Z4216,Z7772,Z660⟩,⟨(R u32 Z1634 32),Z5332,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2274 112),Z6166,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u123 (R Z3049 u121 121) 123),(R (R Z7070 u21 21) u85 85),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3318,Z7256,(R u65 Z71 65)⟩,⟨Z991,Z4888,Z991,Z991⟩,⟨Z1850,Z5562,Z1850,Z1850⟩,⟨(R u48 Z2461 48),(R Z6440 u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z330,Z3495,Z7493,Z330⟩,⟨(R u96 Z1229 96),Z5065,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1999,Z5771,Z1999,Z1999⟩,⟨Z2675,Z6616,Z2675,Z2675⟩⟩,⟨⟨(R Z535 u9 9),Z3764,Z7618,(R Z535 u9 9)⟩,⟨(R u89 Z1499 89),Z5213,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2159,Z5980,Z2159,Z2159⟩,⟨Z2834,Z6805,Z2834,Z2834⟩⟩,⟨⟨(R Z723 u70 70),Z4742,(R Z7827 u122 122),(R Z723 u70 70)⟩,⟨(R u96 Z1654 96),Z5373,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2314,Z6212,Z2314,Z2314⟩,⟨Z3109,Z7101,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z157,Z3341,Z7326,Z157⟩,⟨Z1029,Z4920,Z1029,Z1029⟩,⟨Z1871,Z5624,Z1871,Z1871⟩,⟨(R u112 Z2481 112),(R (R Z6473 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u6 Z354 6),Z3613,(R Z7528 u122 122),(R u6 Z354 6)⟩,⟨Z1324,Z5097,Z1324,Z1324⟩,⟨Z2022,Z5813,Z2022,Z2022⟩,⟨Z2750,(R Z6662 u122 122),Z2750,Z2750⟩⟩,⟨⟨(R Z564 u73 73),Z3830,(R (R Z7660 u21 21) u85 85),(R Z564 u73 73)⟩,⟨(R u96 Z1548 96),Z5258,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2198,Z6016,Z2198,Z2198⟩,⟨Z2876,Z6841,Z2876,Z2876⟩⟩,⟨⟨Z772,Z4762,Z772,Z772⟩,⟨Z1750,Z5413,Z1750,Z1750⟩,⟨Z2340,Z6290,Z2340,Z2340⟩,⟨(R Z3154 u121 121),Z7130,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨Z183,Z3397,Z7402,Z183⟩,⟨Z1139,Z4960,Z1139,Z1139⟩,⟨Z1920,Z5697,Z1920,Z1920⟩,⟨(R u113 Z2554 113),Z6542,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z471,Z3647,Z7553,Z471⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5142,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R u48 Z2048 48),Z5849,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2776,Z6734,Z2776,Z2776⟩⟩,⟨⟨Z622,Z3876,(R (R (R Z7679 u21 21) u85 85) u122 122),Z622⟩,⟨(R u96 Z1599 96),Z5288,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2230,Z6130,Z2230,Z2230⟩,⟨(R u57 Z2956 57),(R Z6871 u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4801,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5478,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2375 112),Z6330,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3192,Z7152,Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u123 Z3255 123),Z7221,(R u1 Z39 1)⟩,⟨Z967,Z4848,Z967,Z967⟩,⟨Z1821,Z5537,Z1821,Z1821⟩,⟨(R u112 Z2428 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z3446,(R Z7458 u122 122),(R u6 (R Z268 u5 5) 6)⟩,⟨(R Z1198 u85 85),Z5050,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z1975 u70 70),Z5749,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6588,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z507 u73 73),Z3716,(R Z7594 u122 122),(R Z507 u73 73)⟩,⟨(R u96 Z1445 96),Z5184,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5930,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2816,(R (R Z6781 u21 21) u85 85),Z2816,Z2816⟩⟩,⟨⟨(R Z667 u73 73),Z4564,Z7787,(R Z667 u73 73)⟩,⟨(R u32 Z1642 32),Z5337,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2281 112),Z6182,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3067,(R (R Z7083 u21 21) u85 85),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3322,Z7267,(R u65 Z118 65)⟩,⟨Z1005,Z4903,Z1005,Z1005⟩,⟨Z1856,Z5573,Z1856,Z1856⟩,⟨(R u48 Z2468 48),(R (R Z6456 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z340,Z3501,Z7500,Z340⟩,⟨(R u96 Z1241 96),Z5069,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,Z5785,Z2007,Z2007⟩,⟨Z2679,Z6628,Z2679,Z2679⟩⟩,⟨⟨Z544,Z3810,(R (R Z7646 u21 21) u85 85),Z544⟩,⟨(R Z1516 u85 85),Z5225,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2167,Z5992,Z2167,Z2167⟩,⟨Z2838,Z6811,Z2838,Z2838⟩⟩,⟨⟨Z737,Z4749,Z737,Z737⟩,⟨(R u96 Z1658 96),Z5381,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2327,Z6230,Z2327,Z2327⟩,⟨(R u57 Z3117 57),Z7106,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨Z161,Z3359,(R (R Z7336 u21 21) u85 85),Z161⟩,⟨Z1036,Z4929,Z1036,Z1036⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5646,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2485 112),(R (R Z6480 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u6 Z366 6),Z3617,Z7533,(R u6 Z366 6)⟩,⟨(R Z1330 u25 25),Z5104,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2026,Z5828,Z2026,Z2026⟩,⟨(R (R Z2757 u50 50) u53 53),Z6674,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z586,Z3858,(R (R (R Z7664 u21 21) u85 85) u122 122),Z586⟩,⟨(R u96 Z1558 96),Z5262,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2211,Z6028,Z2211,Z2211⟩,⟨Z2888,Z6850,Z2888,Z2888⟩⟩,⟨⟨Z777,Z4769,Z777,Z777⟩,⟨Z1754,Z5417,Z1754,Z1754⟩,⟨Z2344,(R (R Z6301 u21 21) u85 85),Z2344,Z2344⟩,⟨Z3158,(R Z7134 u122 122),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z187,Z3415,(R (R Z7411 u21 21) u85 85),Z187⟩,⟨(R (R Z1145 u70 70) u85 85),Z4974,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1930,Z5706,Z1930,Z1930⟩,⟨(R u113 Z2602 113),Z6550,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z480 u9 9),Z3656,(R Z7561 u122 122),(R Z480 u9 9)⟩,⟨(R u89 Z1398 89),Z5146,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2064 112),Z5859,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2780,Z6739,Z2780,Z2780⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3880,(R (R (R Z7686 u21 21) u85 85) u122 122),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z5298,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2237,Z6138,Z2237,Z2237⟩,⟨Z2965,(R (R Z7041 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z922,Z4806,Z922,Z922⟩,⟨Z1796,Z5486,Z1796,Z1796⟩,⟨(R u112 Z2385 112),Z6346,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3207 u122 122),Z7159,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3232 u59 59),(R Z7167 u122 122),(R u65 Z19 65)⟩,⟨(R Z930 u81 81),Z4814,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1801,Z5503,Z1801,Z1801⟩,⟨(R u112 Z2390 112),(R (R Z6356 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z192,Z3428,(R (R Z7428 u21 21) u85 85),Z192⟩,⟨Z1165,Z5020,Z1165,Z1165⟩,⟨Z1945,Z5720,Z1945,Z1945⟩,⟨(R u113 Z2613 113),Z6566,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z496,Z3666,(R (R Z7571 u21 21) u85 85),Z496⟩,⟨(R u123 Z1404 123),Z5157,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u112 Z2073 112),Z5866,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2785,Z6744,Z2785,Z2785⟩⟩,⟨⟨Z647,Z3886,Z7748,Z647⟩,⟨(R u96 Z1608 96),Z5308,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2254 48),Z6148,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u123 Z3042 123),Z7049,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u48 (R u32 Z3283 32) 48),(R (R Z7230 u21 21) u85 85),(R u1 Z44 1)⟩,⟨Z979,Z4868,Z979,Z979⟩,⟨Z1839,Z5550,Z1839,Z1839⟩,⟨(R u112 Z2433 112),Z6416,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z308,Z3458,(R Z7476 u122 122),Z308⟩,⟨(R u32 Z1210 32),Z5058,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1988,Z5758,Z1988,Z1988⟩,⟨Z2668,Z6602,Z2668,Z2668⟩⟩,⟨⟨Z512,Z3756,Z7601,Z512⟩,⟨(R u96 Z1456 96),Z5192,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2145,Z5962,Z2145,Z2145⟩,⟨Z2827,Z6793,Z2827,Z2827⟩⟩,⟨⟨(R u6 Z679 6),Z4728,(R Z7800 u122 122),(R u6 Z679 6)⟩,⟨(R u96 Z1647 96),Z5359,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2305,Z6196,Z2305,Z2305⟩,⟨Z3078,Z7090,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3327,Z7297,(R u65 Z129 65)⟩,⟨Z1018,Z4910,Z1018,Z1018⟩,⟨Z1863,Z5583,Z1863,Z1863⟩,⟨(R u112 Z2474 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z347,Z3512,(R (R Z7506 u21 21) u85 85),Z347⟩,⟨(R u89 Z1281 89),Z5077,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2015,Z5794,Z2015,Z2015⟩,⟨(R u113 Z2718 113),(R Z6642 u122 122),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z555,Z3823,(R (R Z7652 u21 21) u85 85),Z555⟩,⟨(R u32 Z1530 32),Z5233,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2183 u122 122),Z6002,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2865,(R (R Z6822 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨Z742,Z4754,Z742,Z742⟩,⟨Z1712,Z5394,Z1712,Z1712⟩,⟨Z2333,(R (R Z6248 u21 21) u85 85),Z2333,Z2333⟩,⟨Z3141,(R (R Z7112 u21 21) u85 85),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z173,Z3384,(R (R Z7342 u21 21) u85 85),Z173⟩,⟨Z1041,Z4935,Z1041,Z1041⟩,⟨Z1901,Z5652,Z1901,Z1901⟩,⟨(R u113 Z2511 113),(R (R Z6489 u21 21) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z398,Z3633,Z7540,Z398⟩,⟨(R u89 Z1339 89),Z5127,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u48 Z2035 48),Z5834,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2769,Z6688,Z2769,Z2769⟩⟩,⟨⟨Z605,Z3863,(R (R (R Z7670 u21 21) u85 85) u122 122),Z605⟩,⟨(R u32 Z1575 32),Z5267,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2219,Z6112,Z2219,Z2219⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z6860 u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4782,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1760,Z5455,Z1760,Z1760⟩,⟨(R u48 Z2352 48),Z6316,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3167,Z7140,Z3167,Z3167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3236 u59 59),(R (R Z7190 u21 21) u85 85),(R u65 Z27 65)⟩,⟨(R Z934 u81 81),Z4820,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1812,Z5508,Z1812,Z1812⟩,⟨(R u48 Z2405 48),Z6370,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u65 Z238 65),Z3434,(R (R Z7433 u21 21) u85 85),(R u65 Z238 65)⟩,⟨Z1180,Z5035,Z1180,Z1180⟩,⟨Z1956,Z5738,Z1956,Z1956⟩,⟨(R u113 Z2617 113),Z6574,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z500,Z3680,(R (R (R Z7575 u21 21) u85 85) u122 122),Z500⟩,⟨(R u32 Z1425 32),Z5164,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2084,Z5870,Z2084,Z2084⟩,⟨Z2796,Z6754,Z2796,Z2796⟩⟩,⟨⟨Z654,Z4152,Z7759,Z654⟩,⟨(R u32 Z1631 32),Z5318,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2261 48),Z6156,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7067,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u112 (R u96 Z3309 96) 112),(R (R Z7234 u21 21) u85 85),(R u65 Z65 65)⟩,⟨(R Z988 u81 81),Z4875,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1846,Z5558,Z1846,Z1846⟩,⟨(R u48 Z2456 48),Z6428,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3488,(R (R Z7489 u21 21) u85 85),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),Z5062,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1993,Z5765,Z1993,Z1993⟩,⟨Z2672,Z6610,Z2672,Z2672⟩⟩,⟨⟨Z531,Z3761,Z7612,Z531⟩,⟨Z1476,Z5203,Z1476,Z1476⟩,⟨Z2155,Z5972,Z2155,Z2155⟩,⟨Z2831,Z6798,Z2831,Z2831⟩⟩,⟨⟨(R Z719 u70 70),Z4735,(R Z7809 u122 122),(R Z719 u70 70)⟩,⟨(R u96 Z1651 96),Z5368,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2311,Z6206,Z2311,Z2311⟩,⟨Z3105,Z7098,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z152,Z3335,(R Z7317 u122 122),Z152⟩,⟨Z1025,Z4917,Z1025,Z1025⟩,⟨Z1868,Z5608,Z1868,Z1868⟩,⟨(R u112 Z2478 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z351,Z3566,(R (R Z7511 u21 21) u85 85),Z351⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5092,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2019,Z5809,Z2019,Z2019⟩,⟨Z2734,Z6656,Z2734,Z2734⟩⟩,⟨⟨(R Z560 u73 73),Z3827,(R (R Z7656 u21 21) u85 85),(R Z560 u73 73)⟩,⟨(R u32 Z1535 32),Z5247,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2187 u122 122),Z6010,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2870,(R (R (R Z6826 u21 21) u85 85) u122 122),Z2870,Z2870⟩⟩,⟨⟨Z749,Z4759,Z749,Z749⟩,⟨(R (R Z1736 u33 33) u50 50),Z5404,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2337,Z6280,Z2337,Z2337⟩,⟨Z3151,(R (R Z7117 u21 21) u85 85),Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z177,Z3393,Z7384,Z177⟩,⟨Z1113,Z4947,Z1113,Z1113⟩,⟨Z1912,Z5671,Z1912,Z1912⟩,⟨(R u113 Z2549 113),Z6536,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z405 u70 70),Z3642,Z7545,(R Z405 u70 70)⟩,⟨(R (R Z1383 u25 25) u59 59),Z5139,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u48 Z2044 48),Z5846,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2773,(R Z6706 u122 122),Z2773,Z2773⟩⟩,⟨⟨Z617,Z3873,(R (R (R Z7675 u21 21) u85 85) u122 122),Z617⟩,⟨(R u32 Z1580 32),Z5277,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u123 Z2227 123),(R (R Z6121 u21 21) u85 85),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u57 Z2950 57),(R Z6866 u122 122),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z883,Z4790,Z883,Z883⟩,⟨Z1765,Z5474,Z1765,Z1765⟩,⟨(R u48 Z2362 48),Z6324,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3181,Z7147,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3251,(R (R Z7215 u21 21) u85 85),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4837,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1817,Z5524,Z1817,Z1817⟩,⟨(R u48 Z2409 48),Z6384,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u6 Z263 6),Z3441,Z7452,(R u6 Z263 6)⟩,⟨(R Z1195 u85 85),Z5045,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1972 u70 70),Z5746,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2647,Z6582,Z2647,Z2647⟩⟩,⟨⟨Z504,Z3708,Z7590,Z504⟩,⟨(R u32 Z1432 32),Z5177,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2110,Z5883,Z2110,Z2110⟩,⟨(R (R Z2810 u51 51) u53 53),Z6771,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z664,Z4392,(R Z7773 u122 122),Z664⟩,⟨(R u32 Z1636 32),Z5334,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2275 112),Z6172,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7072,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3319,Z7257,(R u65 Z115 65)⟩,⟨Z992,Z4889,Z992,Z992⟩,⟨Z1852,Z5563,Z1852,Z1852⟩,⟨(R u48 Z2462 48),Z6446,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z333,Z3496,Z7494,Z333⟩,⟨(R u96 Z1232 96),Z5066,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2002,Z5773,Z2002,Z2002⟩,⟨Z2676,(R Z6618 u122 122),Z2676,Z2676⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3793,(R (R Z7643 u21 21) u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1504 89),Z5217,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2162,(R (R Z5982 u21 21) u85 85),Z2162,Z2162⟩,⟨Z2835,(R (R Z6806 u21 21) u85 85),Z2835,Z2835⟩⟩,⟨⟨Z724,Z4745,(R Z7834 u122 122),Z724⟩,⟨(R u96 Z1655 96),Z5374,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2315,Z6214,Z2315,Z2315⟩,⟨(R u57 Z3111 57),Z7102,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨Z158,Z3351,(R (R Z7333 u21 21) u85 85),Z158⟩,⟨Z1030,Z4922,Z1030,Z1030⟩,⟨Z1873,Z5628,Z1873,Z1873⟩,⟨(R u112 Z2482 112),(R (R Z6474 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u6 Z356 6),Z3614,Z7530,(R u6 Z356 6)⟩,⟨Z1325,Z5100,Z1325,Z1325⟩,⟨Z2023,Z5814,Z2023,Z2023⟩,⟨Z2754,(R Z6664 u122 122),Z2754,Z2754⟩⟩,⟨⟨Z565,Z3831,(R (R Z7661 u21 21) u85 85),Z565⟩,⟨(R u96 Z1549 96),Z5259,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2200,(R Z6018 u122 122),Z2200,Z2200⟩,⟨Z2879,Z6847,Z2879,Z2879⟩⟩,⟨⟨Z773,Z4763,Z773,Z773⟩,⟨Z1751,Z5414,Z1751,Z1751⟩,⟨Z2341,Z6294,Z2341,Z2341⟩,⟨Z3155,Z7131,Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z184,Z3399,Z7404,Z184⟩,⟨(R (R Z1142 u70 70) u85 85),Z4961,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1922,Z5701,Z1922,Z1922⟩,⟨(R u113 Z2555 113),Z6544,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z472,Z3649,(R Z7554 u122 122),Z472⟩,⟨(R u123 Z1395 123),Z5143,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u48 Z2050 48),Z5851,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2777,Z6735,Z2777,Z2777⟩⟩,⟨⟨Z628,Z3877,(R (R Z7681 u21 21) u85 85),Z628⟩,⟨(R u96 Z1600 96),Z5290,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u123 Z2231 123),Z6132,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z2958,Z6873,Z2958,Z2958⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4803,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5479,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2376 112),Z6336,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3193,Z7153,Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3261,Z7223,(R u6 (R u1 Z40 1) 6)⟩,⟨Z968,Z4854,Z968,Z968⟩,⟨Z1822,Z5543,Z1822,Z1822⟩,⟨(R u112 Z2429 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z3451,(R Z7471 u122 122),(R u6 (R Z269 u5 5) 6)⟩,⟨Z1199,Z5053,Z1199,Z1199⟩,⟨(R Z1976 u70 70),Z5751,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6590 u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z508 u73 73),Z3719,Z7596,(R Z508 u73 73)⟩,⟨(R u96 Z1446 96),Z5185,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z5942 u122 122),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2817,Z6783,Z2817,Z2817⟩⟩,⟨⟨(R Z669 u73 73),Z4568,(R Z7791 u122 122),(R Z669 u73 73)⟩,⟨(R u96 Z1643 96),Z5338,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2285 112),Z6184,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3068,Z7085,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3323,(R Z7269 u122 122),(R u65 Z125 65)⟩,⟨Z1014,Z4904,Z1014,Z1014⟩,⟨Z1857,Z5574,Z1857,Z1857⟩,⟨(R u48 Z2469 48),(R (R Z6458 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z341,Z3505,(R (R Z7502 u21 21) u85 85),Z341⟩,⟨(R u96 Z1242 96),Z5070,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2009,Z5787,Z2009,Z2009⟩,⟨Z2680,Z6630,Z2680,Z2680⟩⟩,⟨⟨Z545,Z3813,(R (R Z7647 u21 21) u85 85),Z545⟩,⟨(R u32 Z1520 32),Z5227,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2169,Z5994,Z2169,Z2169⟩,⟨Z2839,Z6812,Z2839,Z2839⟩⟩,⟨⟨Z738,Z4750,Z738,Z738⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5386,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2328,Z6240,Z2328,Z2328⟩,⟨(R u57 Z3118 57),(R (R Z7108 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3372,(R (R Z7337 u21 21) u85 85),(R Z163 u3 3)⟩,⟨Z1037,Z4930,Z1037,Z1037⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5647,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R (R (R Z6481 u21 21) u85 85) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z372,Z3618,Z7534,Z372⟩,⟨Z1333,Z5106,Z1333,Z1333⟩,⟨Z2027,Z5829,Z2027,Z2027⟩,⟨(R (R Z2759 u50 50) u53 53),Z6676,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z588,Z3859,(R (R Z7666 u21 21) u85 85),Z588⟩,⟨(R u96 Z1560 96),Z5263,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2212 u59 59),Z6102,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z2890,(R Z6853 u122 122),Z2890,Z2890⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4773,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1755,Z5419,Z1755,Z1755⟩,⟨Z2345,(R (R Z6302 u21 21) u85 85),Z2345,Z2345⟩,⟨Z3163,Z7136,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z188,Z3417,(R (R Z7424 u21 21) u85 85),Z188⟩,⟨(R (R Z1146 u70 70) u85 85),Z4985,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u6 Z1931 6),Z5707,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6552,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨(R Z481 u9 9),Z3658,Z7563,(R Z481 u9 9)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5147,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R u112 Z2065 112),Z5861,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2781,Z6740,Z2781,Z2781⟩⟩,⟨⟨(R Z642 u5 5),Z3881,Z7737,(R Z642 u5 5)⟩,⟨(R u96 Z1604 96),Z5303,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2243 48),Z6140,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u123 Z3030 123),Z7043,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z923,Z4807,Z923,Z923⟩,⟨Z1797,Z5490,Z1797,Z1797⟩,⟨(R u112 Z2386 112),Z6348,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3208,(R Z7160 u122 122),Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z3233 u59 59),Z7169,(R u65 Z20 65)⟩,⟨(R Z931 u81 81),Z4816,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1808,Z5505,Z1808,Z1808⟩,⟨(R u48 Z2402 48),Z6362,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z193,Z3430,(R (R Z7429 u21 21) u85 85),Z193⟩,⟨Z1166,Z5027,Z1166,Z1166⟩,⟨Z1951,Z5727,Z1951,Z1951⟩,⟨(R u113 Z2614 113),Z6568,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z497,Z3668,(R (R Z7572 u21 21) u85 85),Z497⟩,⟨(R u123 Z1406 123),Z5158,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u112 Z2074 112),Z5867,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2786,(R Z6745 u122 122),Z2786,Z2786⟩⟩,⟨⟨Z648,Z4012,(R Z7751 u122 122),Z648⟩,⟨(R u32 Z1627 32),Z5309,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2255 48),Z6150,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u123 Z3043 123),Z7053,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u48 (R u32 Z3284 32) 48),(R (R Z7231 u21 21) u85 85),(R u1 Z45 1)⟩,⟨(R Z984 u81 81),Z4869,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1843,Z5551,Z1843,Z1843⟩,⟨(R u112 Z2434 112),Z6420,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z309,Z3460,Z7479,Z309⟩,⟨(R u32 Z1212 32),Z5059,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1989,Z5759,Z1989,Z1989⟩,⟨Z2669,Z6604,Z2669,Z2669⟩⟩,⟨⟨Z518,Z3758,Z7606,Z518⟩,⟨(R u96 Z1457 96),Z5193,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2146,Z5964,Z2146,Z2146⟩,⟨Z2828,(R (R Z6794 u21 21) u85 85),Z2828,Z2828⟩⟩,⟨⟨(R u6 Z680 6),Z4732,Z7803,(R u6 Z680 6)⟩,⟨(R u96 Z1648 96),Z5360,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2307,Z6198,Z2307,Z2307⟩,⟨(R u123 Z3086 123),(R Z7092 u122 122),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,(R (R Z7308 u21 21) u85 85),(R u65 Z130 65)⟩,⟨Z1019,Z4912,Z1019,Z1019⟩,⟨Z1865,Z5585,Z1865,Z1865⟩,⟨(R u112 Z2475 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z348,Z3514,(R (R Z7507 u21 21) u85 85),Z348⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5078,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2016,Z5798,Z2016,Z2016⟩,⟨(R u113 Z2719 113),(R Z6644 u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z556,Z3824,(R (R Z7653 u21 21) u85 85),Z556⟩,⟨(R u32 Z1532 32),Z5234,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2184,Z6004,Z2184,Z2184⟩,⟨Z2866,(R (R Z6823 u21 21) u85 85),Z2866,Z2866⟩⟩,⟨⟨Z745,Z4756,Z745,Z745⟩,⟨Z1723,Z5396,Z1723,Z1723⟩,⟨Z2334,Z6260,Z2334,Z2334⟩,⟨Z3145,(R (R Z7113 u21 21) u85 85),Z3145,Z3145⟩⟩⟩,⟨⟨⟨Z174,Z3385,Z7354,Z174⟩,⟨Z1095,Z4937,Z1095,Z1095⟩,⟨Z1905,Z5658,Z1905,Z1905⟩,⟨(R u113 Z2513 113),(R (R Z6490 u21 21) u85 85),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3635,Z7541,(R Z401 u70 70)⟩,⟨(R u89 Z1341 89),Z5133,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u48 Z2038 48),Z5836,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2770,(R Z6692 u122 122),Z2770,Z2770⟩⟩,⟨⟨Z612,Z3864,(R (R Z7672 u21 21) u85 85),Z612⟩,⟨(R u32 Z1576 32),Z5268,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u123 Z2223 123),Z6114,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6862,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4784,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1761,Z5459,Z1761,Z1761⟩,⟨(R u48 Z2359 48),Z6318,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3175,(R Z7142 u122 122),Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u123 Z3248 123),(R (R Z7203 u21 21) u85 85),(R u65 Z30 65)⟩,⟨Z936,Z4821,Z936,Z936⟩,⟨Z1813,Z5513,Z1813,Z1813⟩,⟨(R u48 Z2406 48),Z6374,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3436,Z7444,(R (R Z244 u70 70) u85 85)⟩,⟨Z1181,Z5041,Z1181,Z1181⟩,⟨Z1958,Z5743,Z1958,Z1958⟩,⟨Z2628,Z6576,Z2628,Z2628⟩⟩,⟨⟨Z501,Z3684,(R (R Z7577 u21 21) u85 85),Z501⟩,⟨(R u32 Z1426 32),Z5167,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u57 Z2089 57),Z5871,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2797,Z6757,Z2797,Z2797⟩⟩,⟨⟨Z658,Z4172,(R Z7767 u122 122),Z658⟩,⟨(R u32 Z1632 32),Z5323,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2269 112),(R Z6158 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7068,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u112 (R u96 Z3310 96) 112),(R (R (R Z7235 u21 21) u85 85) u122 122),(R u65 Z69 65)⟩,⟨Z989,Z4878,Z989,Z989⟩,⟨Z1847,Z5560,Z1847,Z1847⟩,⟨(R u48 Z2457 48),Z6432,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3489,Z7491,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),Z5063,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1994,Z5767,Z1994,Z1994⟩,⟨Z2673,Z6612,Z2673,Z2673⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3762,Z7614,(R (R Z533 u3 3) u9 9)⟩,⟨Z1482,Z5210,Z1482,Z1482⟩,⟨Z2156,Z5974,Z2156,Z2156⟩,⟨Z2832,Z6802,Z2832,Z2832⟩⟩,⟨⟨Z720,Z4736,Z7814,Z720⟩,⟨(R u96 Z1652 96),Z5369,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2312,Z6208,Z2312,Z2312⟩,⟨(R u57 Z3106 57),Z7099,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z154,Z3337,Z7319,Z154⟩,⟨Z1027,Z4918,Z1027,Z1027⟩,⟨Z1869,Z5616,Z1869,Z1869⟩,⟨(R u112 Z2479 112),(R (R Z6470 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z352,Z3568,Z7523,Z352⟩,⟨Z1307,Z5094,Z1307,Z1307⟩,⟨Z2020,Z5811,Z2020,Z2020⟩,⟨Z2748,Z6658,Z2748,Z2748⟩⟩,⟨⟨(R Z561 u73 73),Z3828,(R (R (R Z7657 u21 21) u85 85) u122 122),(R Z561 u73 73)⟩,⟨(R u96 Z1546 96),Z5248,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2188 u122 122),Z6012,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2872,(R (R Z6828 u21 21) u85 85),Z2872,Z2872⟩⟩,⟨⟨Z761,Z4760,Z761,Z761⟩,⟨(R (R Z1737 u33 33) u50 50),Z5408,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2338,(R Z6282 u122 122),Z2338,Z2338⟩,⟨(R Z3152 u121 121),Z7128,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨Z178,Z3394,(R (R Z7399 u21 21) u85 85),Z178⟩,⟨(R u6 Z1114 6),Z4952,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1918,Z5679,Z1918,Z1918⟩,⟨(R u113 Z2551 113),Z6538,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z459,Z3644,(R Z7549 u122 122),Z459⟩,⟨(R u89 Z1388 89),Z5140,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2045 48),Z5847,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2774,(R Z6708 u122 122),Z2774,Z2774⟩⟩,⟨⟨Z618,Z3874,(R (R Z7677 u21 21) u85 85),Z618⟩,⟨(R u32 Z1581 32),Z5280,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2228,(R (R Z6122 u21 21) u85 85),Z2228,Z2228⟩,⟨(R u57 Z2952 57),Z6868,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z894,Z4794,Z894,Z894⟩,⟨Z1770,Z5476,Z1770,Z1770⟩,⟨(R u48 Z2363 48),Z6326,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3182,(R Z7149 u122 122),Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3252,Z7217,(R u1 Z37 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4839,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨(R u48 Z2410 48),(R Z6390 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u6 Z265 6),Z3443,Z7455,(R u6 Z265 6)⟩,⟨(R Z1196 u85 85),Z5046,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z1973 u70 70),Z5747,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2648,Z6584,Z2648,Z2648⟩⟩,⟨⟨Z505,Z3710,Z7591,Z505⟩,⟨(R u96 Z1440 96),Z5178,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2130 u121 121),Z5895,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6776 u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z665 u73 73),Z4512,(R Z7784 u122 122),(R Z665 u73 73)⟩,⟨(R u32 Z1639 32),Z5335,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2279 112),Z6174,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3052,Z7075,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3320,Z7261,(R u65 Z116 65)⟩,⟨Z993,Z4900,Z993,Z993⟩,⟨Z1853,Z5564,Z1853,Z1853⟩,⟨(R u48 Z2465 48),(R (R Z6453 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z334,Z3498,Z7495,Z334⟩,⟨(R u96 Z1236 96),Z5067,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,Z5775,Z2004,Z2004⟩,⟨Z2677,(R Z6620 u122 122),Z2677,Z2677⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3799,(R (R Z7644 u21 21) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1505 89),Z5223,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2164,(R (R Z5984 u21 21) u85 85),Z2164,Z2164⟩,⟨Z2836,Z6808,Z2836,Z2836⟩⟩,⟨⟨Z735,Z4746,Z735,Z735⟩,⟨(R u96 Z1656 96),Z5375,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2317,(R Z6222 u122 122),Z2317,Z2317⟩,⟨(R u57 Z3112 57),Z7103,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨Z159,Z3352,(R (R Z7334 u21 21) u85 85),Z159⟩,⟨Z1031,Z4924,Z1031,Z1031⟩,⟨(R (R Z1892 u33 33) u53 53),Z5631,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2483 112),(R (R Z6476 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u6 Z357 6),Z3615,Z7531,(R u6 Z357 6)⟩,⟨Z1327,Z5101,Z1327,Z1327⟩,⟨Z2024,Z5815,Z2024,Z2024⟩,⟨(R (R Z2755 u50 50) u53 53),Z6670,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z567,Z3832,(R (R Z7662 u21 21) u85 85),Z567⟩,⟨(R u96 Z1556 96),Z5260,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2204,(R Z6020 u122 122),Z2204,Z2204⟩,⟨Z2882,Z6848,Z2882,Z2882⟩⟩,⟨⟨Z774,Z4767,Z774,Z774⟩,⟨Z1752,Z5415,Z1752,Z1752⟩,⟨Z2342,Z6298,Z2342,Z2342⟩,⟨(R Z3156 u121 121),Z7132,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨Z185,Z3412,(R Z7408 u122 122),Z185⟩,⟨(R Z1143 u85 85),Z4969,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1923,Z5702,Z1923,Z1923⟩,⟨(R u113 Z2558 113),Z6546,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z475,Z3651,Z7556,Z475⟩,⟨(R u123 Z1396 123),Z5144,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u112 Z2058 112),Z5852,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2778,(R (R Z6736 u21 21) u85 85),Z2778,Z2778⟩⟩,⟨⟨Z634,Z3878,(R (R (R Z7682 u21 21) u85 85) u122 122),Z634⟩,⟨(R u96 Z1601 96),Z5291,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u123 Z2232 123),Z6134,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z2959,(R Z6882 u122 122),Z2959,Z2959⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4804,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5480,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2377 112),(R Z6338 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3205 u122 122),Z7154,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3264,(R Z7224 u122 122),(R u6 (R u1 Z41 1) 6)⟩,⟨Z969,Z4859,Z969,Z969⟩,⟨Z1827,Z5545,Z1827,Z1827⟩,⟨(R u112 Z2430 112),Z6410,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z3452,Z7473,(R u6 (R Z270 u5 5) 6)⟩,⟨(R Z1200 u85 85),Z5055,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1977,Z5753,Z1977,Z1977⟩,⟨Z2661,(R Z6592 u122 122),Z2661,Z2661⟩⟩,⟨⟨(R Z509 u73 73),Z3724,Z7597,(R Z509 u73 73)⟩,⟨(R u96 Z1450 96),Z5186,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2136,Z5951,Z2136,Z2136⟩,⟨Z2821,Z6784,Z2821,Z2821⟩⟩,⟨⟨(R Z670 u73 73),Z4588,Z7797,(R Z670 u73 73)⟩,⟨(R u96 Z1644 96),Z5339,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2286 112),(R (R Z6185 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3074 u59 59),Z7086,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3324,Z7274,(R u65 Z126 65)⟩,⟨Z1015,Z4905,Z1015,Z1015⟩,⟨Z1858,Z5576,Z1858,Z1858⟩,⟨(R u48 Z2471 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z342,Z3506,(R (R Z7503 u21 21) u85 85),Z342⟩,⟨(R u96 Z1244 96),Z5071,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2010,Z5788,Z2010,Z2010⟩,⟨(R u113 Z2708 113),Z6632,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z546,Z3816,(R (R Z7648 u21 21) u85 85),Z546⟩,⟨(R u32 Z1521 32),Z5229,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2171,Z5996,Z2171,Z2171⟩,⟨Z2840,(R (R Z6819 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z739,Z4751,Z739,Z739⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5388,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2329,Z6244,Z2329,Z2329⟩,⟨Z3121,(R (R Z7109 u21 21) u85 85),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3375,(R (R Z7338 u21 21) u85 85),(R Z164 u3 3)⟩,⟨Z1038,Z4931,Z1038,Z1038⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5648,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2506 113),(R (R (R Z6482 u21 21) u85 85) u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z378,Z3619,Z7535,Z378⟩,⟨(R u89 Z1335 89),Z5107,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2028,Z5831,Z2028,Z2028⟩,⟨Z2763,(R Z6678 u122 122),Z2763,Z2763⟩⟩,⟨⟨Z590,Z3860,(R (R Z7667 u21 21) u85 85),Z590⟩,⟨(R u96 Z1561 96),Z5264,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2214 u59 59),Z6104,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z2891,Z6855,Z2891,Z2891⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4774,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1756,Z5422,Z1756,Z1756⟩,⟨(R u48 Z2349 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3164,Z7137,Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z189,Z3420,(R (R Z7425 u21 21) u85 85),Z189⟩,⟨(R Z1147 u70 70),Z5001,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u6 Z1934 6),Z5708,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u113 Z2604 113),Z6556,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z482 u9 9),Z3661,(R (R Z7568 u21 21) u85 85),(R Z482 u9 9)⟩,⟨(R u89 Z1400 89),Z5149,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2067 112),Z5862,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2782,Z6741,Z2782,Z2782⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3883,Z7741,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),Z5304,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2248 48),Z6142,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u123 Z3031 123),Z7044,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z924,Z4810,Z924,Z924⟩,⟨Z1798,Z5494,Z1798,Z1798⟩,⟨(R u112 Z2387 112),Z6350,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3210 u122 122),Z7163,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z3234 u59 59),(R (R Z7176 u21 21) u85 85),(R u65 Z23 65)⟩,⟨(R Z932 u81 81),Z4817,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1809,Z5506,Z1809,Z1809⟩,⟨(R u48 Z2403 48),Z6364,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u65 Z231 65),Z3432,(R (R Z7430 u21 21) u85 85),(R u65 Z231 65)⟩,⟨Z1167,Z5028,Z1167,Z1167⟩,⟨Z1953,Z5728,Z1953,Z1953⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6570,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z498,Z3670,(R (R Z7573 u21 21) u85 85),Z498⟩,⟨(R u32 Z1419 32),Z5160,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2076 112),Z5868,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2787,Z6750,Z2787,Z2787⟩⟩,⟨⟨Z652,Z4124,Z7753,Z652⟩,⟨(R u32 Z1628 32),Z5311,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2259 48),Z6152,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u123 Z3044 123),Z7054,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u112 (R u96 Z3300 96) 112),(R (R Z7232 u21 21) u85 85),(R u65 Z63 65)⟩,⟨(R Z985 u81 81),Z4870,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1844,Z5555,Z1844,Z1844⟩,⟨(R u112 Z2435 112),Z6424,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z310,Z3462,(R Z7480 u122 122),Z310⟩,⟨(R u32 Z1215 32),Z5060,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,Z5760,Z1990,Z1990⟩,⟨Z2670,Z6606,Z2670,Z2670⟩⟩,⟨⟨Z519,Z3759,Z7608,Z519⟩,⟨(R u96 Z1458 96),Z5197,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2153,Z5966,Z2153,Z2153⟩,⟨Z2829,Z6796,Z2829,Z2829⟩⟩,⟨⟨Z694,Z4733,Z7804,Z694⟩,⟨(R u96 Z1649 96),Z5362,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2308,Z6200,Z2308,Z2308⟩,⟨(R u123 Z3087 123),Z7094,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨Z139,Z3331,Z7312,Z139⟩,⟨Z1022,Z4915,Z1022,Z1022⟩,⟨Z1866,Z5586,Z1866,Z1866⟩,⟨(R u112 Z2476 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z349,Z3515,(R (R Z7508 u21 21) u85 85),Z349⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5083,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2017,Z5801,Z2017,Z2017⟩,⟨(R u113 Z2724 113),Z6650,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z557,Z3825,(R (R Z7654 u21 21) u85 85),Z557⟩,⟨(R u32 Z1533 32),Z5236,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2185 u122 122),Z6006,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2867,(R (R Z6824 u21 21) u85 85),Z2867,Z2867⟩⟩,⟨⟨Z747,Z4757,Z747,Z747⟩,⟨(R (R Z1733 u33 33) u50 50),Z5399,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2335,Z6272,Z2335,Z2335⟩,⟨Z3146,(R (R Z7114 u21 21) u85 85),Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z175,Z3388,Z7361,Z175⟩,⟨(R u6 Z1107 6),Z4938,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨Z1906,Z5668,Z1906,Z1906⟩,⟨(R u113 Z2516 113),(R (R Z6492 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z403 u70 70),Z3639,Z7542,(R Z403 u70 70)⟩,⟨(R Z1359 u122 122),Z5137,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u48 Z2039 48),Z5837,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2771,Z6698,Z2771,Z2771⟩⟩,⟨⟨Z614,Z3866,(R (R Z7673 u21 21) u85 85),Z614⟩,⟨(R u32 Z1577 32),Z5269,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2224,Z6116,Z2224,Z2224⟩,⟨(R u57 Z2947 57),Z6864,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4785,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1762,Z5464,Z1762,Z1762⟩,⟨(R u48 Z2360 48),Z6320,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3176,Z7145,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R u123 Z3249 123),Z7205,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z941,Z4822,Z941,Z941⟩,⟨Z1814,Z5522,Z1814,Z1814⟩,⟨(R u48 Z2407 48),Z6378,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u6 Z261 6),Z3437,Z7449,(R u6 Z261 6)⟩,⟨Z1192,Z5043,Z1192,Z1192⟩,⟨Z1962,Z5744,Z1962,Z1962⟩,⟨Z2645,Z6578,Z2645,Z2645⟩⟩,⟨⟨Z502,Z3703,Z7588,Z502⟩,⟨(R u32 Z1430 32),Z5171,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u57 Z2095 57),Z5872,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2807,Z6765,Z2807,Z2807⟩⟩,⟨⟨Z659,Z4212,Z7769,Z659⟩,⟨(R u32 Z1633 32),Z5330,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2273 112),(R Z6160 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7069,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3317,(R (R Z7237 u21 21) u85 85),(R u65 Z70 65)⟩,⟨Z990,Z4882,Z990,Z990⟩,⟨Z1848,Z5561,Z1848,Z1848⟩,⟨(R u48 Z2458 48),Z6436,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3491,Z7492,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z5064,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1996,Z5770,Z1996,Z1996⟩,⟨Z2674,Z6614,Z2674,Z2674⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3763,(R Z7615 u122 122),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1498 89),Z5211,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2158,Z5978,Z2158,Z2158⟩,⟨Z2833,(R Z6803 u122 122),Z2833,Z2833⟩⟩,⟨⟨(R Z721 u70 70),Z4737,(R Z7820 u122 122),(R Z721 u70 70)⟩,⟨(R u96 Z1653 96),Z5370,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2313,Z6210,Z2313,Z2313⟩,⟨Z3108,Z7100,Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z155,Z3339,Z7323,Z155⟩,⟨Z1028,Z4919,Z1028,Z1028⟩,⟨Z1870,Z5621,Z1870,Z1870⟩,⟨(R u112 Z2480 112),(R (R Z6472 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z353,Z3572,Z7527,Z353⟩,⟨Z1321,Z5095,Z1321,Z1321⟩,⟨Z2021,Z5812,Z2021,Z2021⟩,⟨Z2749,Z6660,Z2749,Z2749⟩⟩,⟨⟨(R Z562 u73 73),Z3829,(R (R Z7659 u21 21) u85 85),(R Z562 u73 73)⟩,⟨(R u96 Z1547 96),Z5253,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2189,Z6014,Z2189,Z2189⟩,⟨Z2873,Z6840,Z2873,Z2873⟩⟩,⟨⟨Z771,Z4761,Z771,Z771⟩,⟨Z1749,Z5412,Z1749,Z1749⟩,⟨Z2339,(R Z6284 u122 122),Z2339,Z2339⟩,⟨(R Z3153 u121 121),Z7129,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨Z181,Z3395,Z7401,Z181⟩,⟨Z1134,Z4957,Z1134,Z1134⟩,⟨Z1919,Z5692,Z1919,Z1919⟩,⟨(R u113 Z2552 113),Z6540,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z470,Z3645,Z7551,Z470⟩,⟨(R u89 Z1389 89),Z5141,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2047 48),Z5848,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2775,Z6733,Z2775,Z2775⟩⟩,⟨⟨Z621,Z3875,(R (R Z7678 u21 21) u85 85),Z621⟩,⟨(R u32 Z1582 32),Z5287,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u123 Z2229 123),(R (R Z6124 u21 21) u85 85),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u57 Z2953 57),Z6870,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4799,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5477,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2364 48),Z6328,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3184,Z7151,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u123 Z3254 123),Z7220,(R u1 Z38 1)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4840,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1819,Z5534,Z1819,Z1819⟩,⟨(R u48 Z2411 48),(R Z6392 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u6 Z267 6),Z3445,Z7456,(R u6 Z267 6)⟩,⟨(R Z1197 u85 85),Z5047,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z1974 u70 70),Z5748,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6586,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z506 u73 73),Z3712,Z7593,(R Z506 u73 73)⟩,⟨(R u96 Z1444 96),Z5183,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z5907 u21 21) u85 85),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2815,Z6779,Z2815,Z2815⟩⟩,⟨⟨(R Z666 u73 73),Z4560,Z7786,(R Z666 u73 73)⟩,⟨(R u32 Z1640 32),Z5336,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2280 112),Z6178,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3066,(R Z7079 u122 122),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3321,Z7265,(R u65 Z117 65)⟩,⟨Z999,Z4902,Z999,Z999⟩,⟨Z1854,Z5565,Z1854,Z1854⟩,⟨(R u48 Z2466 48),(R (R Z6454 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z336,Z3500,(R Z7498 u122 122),Z336⟩,⟨(R u96 Z1238 96),Z5068,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2006,Z5784,Z2006,Z2006⟩,⟨Z2678,Z6626,Z2678,Z2678⟩⟩,⟨⟨Z543,Z3800,(R (R Z7645 u21 21) u85 85),Z543⟩,⟨(R u89 Z1511 89),Z5224,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2166,Z5990,Z2166,Z2166⟩,⟨Z2837,Z6810,Z2837,Z2837⟩⟩,⟨⟨Z736,Z4747,Z736,Z736⟩,⟨(R u96 Z1657 96),Z5377,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2326,(R Z6224 u122 122),Z2326,Z2326⟩,⟨Z3115,(R Z7104 u122 122),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z160,Z3357,(R (R Z7335 u21 21) u85 85),Z160⟩,⟨Z1034,Z4926,Z1034,Z1034⟩,⟨(R (R Z1893 u5 5) u33 33),Z5637,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2484 112),(R (R Z6478 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u6 Z365 6),Z3616,Z7532,(R u6 Z365 6)⟩,⟨(R Z1329 u25 25),Z5103,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2025,Z5816,Z2025,Z2025⟩,⟨(R (R Z2756 u50 50) u53 53),Z6672,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z579,Z3854,(R (R Z7663 u21 21) u85 85),Z579⟩,⟨(R u96 Z1557 96),Z5261,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2207,Z6026,Z2207,Z2207⟩,⟨Z2887,Z6849,Z2887,Z2887⟩⟩,⟨⟨Z775,Z4768,Z775,Z775⟩,⟨Z1753,Z5416,Z1753,Z1753⟩,⟨Z2343,Z6300,Z2343,Z2343⟩,⟨(R Z3157 u121 121),Z7133,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨Z186,Z3413,Z7410,Z186⟩,⟨(R (R Z1144 u70 70) u85 85),Z4971,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1924,Z5704,Z1924,Z1924⟩,⟨(R Z2574 u122 122),Z6548,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z478,Z3654,Z7560,Z478⟩,⟨(R u89 Z1397 89),Z5145,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2061 112),Z5857,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2779,Z6738,Z2779,Z2779⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3879,(R (R Z7684 u21 21) u85 85),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z5297,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u123 Z2235 123),Z6136,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z2962,Z7040,Z2962,Z2962⟩⟩,⟨⟨Z920,Z4805,Z920,Z920⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5484,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2378 112),(R Z6340 u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3206 u122 122),Z7158,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u48 (R u32 Z3274 32) 48),(R (R Z7228 u21 21) u85 85),(R u6 (R u1 Z42 1) 6)⟩,⟨Z971,Z4860,Z971,Z971⟩,⟨Z1828,Z5547,Z1828,Z1828⟩,⟨(R u112 Z2431 112),Z6412,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z3454,Z7474,(R u6 (R Z272 u5 5) 6)⟩,⟨(R u32 Z1203 32),Z5056,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1978,Z5756,Z1978,Z1978⟩,⟨Z2664,Z6598,Z2664,Z2664⟩⟩,⟨⟨(R Z510 u73 73),Z3733,Z7598,(R Z510 u73 73)⟩,⟨(R u96 Z1451 96),Z5189,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2138,Z5958,Z2138,Z2138⟩,⟨Z2822,Z6787,Z2822,Z2822⟩⟩,⟨⟨Z671,Z4596,Z7798,Z671⟩,⟨(R u96 Z1645 96),Z5345,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2287 112),(R (R Z6186 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3075 u59 59),Z7087,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,Z7279,(R u65 Z127 65)⟩,⟨Z1016,Z4906,Z1016,Z1016⟩,⟨Z1859,Z5581,Z1859,Z1859⟩,⟨(R u112 Z2472 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z344,Z3509,(R (R Z7504 u21 21) u85 85),Z344⟩,⟨(R u96 Z1245 96),Z5072,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2013,Z5792,Z2013,Z2013⟩,⟨(R u113 Z2712 113),Z6636,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z547,Z3820,(R (R (R Z7649 u21 21) u85 85) u122 122),Z547⟩,⟨(R u32 Z1522 32),Z5230,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2177,Z5998,Z2177,Z2177⟩,⟨Z2841,(R (R Z6820 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z740,Z4752,Z740,Z740⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5389,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2331,(R (R Z6245 u21 21) u85 85),Z2331,Z2331⟩,⟨Z3134,(R (R Z7110 u21 21) u85 85),Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3378,(R (R Z7339 u21 21) u85 85),(R Z165 u3 3)⟩,⟨Z1039,Z4932,Z1039,Z1039⟩,⟨Z1899,Z5649,Z1899,Z1899⟩,⟨(R u113 Z2507 113),(R (R (R Z6483 u21 21) u85 85) u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z385,Z3620,(R Z7536 u122 122),Z385⟩,⟨(R u89 Z1336 89),Z5110,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2029,Z5832,Z2029,Z2029⟩,⟨Z2764,(R Z6680 u122 122),Z2764,Z2764⟩⟩,⟨⟨Z591,Z3861,(R (R Z7668 u21 21) u85 85),Z591⟩,⟨(R u32 Z1573 32),Z5265,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2217,Z6108,Z2217,Z2217⟩,⟨Z2892,Z6856,Z2892,Z2892⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4775,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1758,Z5423,Z1758,Z1758⟩,⟨(R u48 Z2350 48),Z6312,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3165,Z7138,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z190,Z3424,(R (R Z7426 u21 21) u85 85),Z190⟩,⟨Z1148,Z5007,Z1148,Z1148⟩,⟨(R u6 Z1937 6),Z5712,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R u113 Z2605 113),(R Z6558 u122 122),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z483 u9 9),Z3663,(R (R Z7569 u21 21) u85 85),(R Z483 u9 9)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5152,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R u112 Z2070 112),Z5864,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2783,Z6742,Z2783,Z2783⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3884,Z7744,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),Z5305,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2249 48),Z6144,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u123 Z3032 123),Z7047,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z925,Z4811,Z925,Z925⟩,⟨Z1799,Z5499,Z1799,Z1799⟩,⟨(R u112 Z2388 112),(R (R Z6353 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3211,(R Z7164 u122 122),Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41808 ok41808)
