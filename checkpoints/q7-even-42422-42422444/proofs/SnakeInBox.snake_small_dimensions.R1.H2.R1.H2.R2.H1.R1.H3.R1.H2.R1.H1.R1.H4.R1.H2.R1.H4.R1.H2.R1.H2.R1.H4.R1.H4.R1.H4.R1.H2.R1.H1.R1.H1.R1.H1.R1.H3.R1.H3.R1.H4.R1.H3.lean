import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s28034 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9298077826646756917264) (lf 945866977925742642) (lf 1138823)) (node (lf 3288702993) (lf 8855364996966898057270) (lf 3288702993) (lf 3288702993)) (node (lf 120410953375891) (lf 107762944606258) (lf 120410953375891) (lf 120410953375891)) (node (lf 1144052860663316666) (lf 84667093172244) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1216014782356914191) (lf 7895981168451274506268) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 67624059232307) (lf 7896161339924160348238) (lf 67624059232307) (lf 67624059232307)) (node (lf 1794139) (lf 134151224082548) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 1126029657402867732) (lf 3195163) (lf 3195163))) (node (node (lf 7969822190145161576584) (lf 7527109338470707314718) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564861) (lf 88520215805966) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 74771488718856) (lf 778333) (lf 778333)) (node (lf 3162443) (lf 909811792090644506) (lf 3162443) (lf 3162443))) (node (node (lf 1409192) (lf 9298239969427482083368) (lf 1409192) (lf 1409192)) (node (lf 59928551710789) (lf 88520753332246) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 78072305205262) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 115455700910118) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852274697) (lf 8043492068447412797464) (lf 9002920942854914785348) (lf 40133852274697)) (node (lf 168228903354419) (lf 7527172404258653405242) (lf 168228903354419) (lf 168228903354419)) (node (lf 121510330785989) (lf 107762944622660) (lf 121510330785989) (lf 121510330785989)) (node (lf 2089087) (lf 134148203528212) (lf 2089087) (lf 2089087))) (node (node (lf 10035389090458612408328) (lf 7527109337371195686940) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 138001260044443) (lf 9372081014206750490710) (lf 138001260044443) (lf 138001260044443)) (node (lf 122610245066955) (lf 765686706262409224) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 7231889371298733047830) (lf 3309863) (lf 3309863))) (node (node (lf 120409073901723) (lf 7896161313535881281566) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 1157540562485264398) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 74774710108168) (lf 1777825) (lf 1777825)) (node (lf 3342675) (lf 7748542322750639390746) (lf 3342675) (lf 3342675))) (node (node (lf 32438747504683) (lf 7896161321232462676012) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906513101) (lf 945844442769276954) (lf 15906513101) (lf 15906513101)) (node (lf 139104933028021) (lf 78072305303566) (lf 139104933028021) (lf 139104933028021)) (node (lf 3383707) (lf 909820588183666730) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812294115631238) (lf 8043618169236979400728) (lf 9224317903835385970762) (lf 900812294115631238)) (node (lf 65425170161715) (lf 9298122885732774887482) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426781003847) (lf 141300800766022) (lf 65426781003847) (lf 65426781003847)) (node (lf 3187075) (lf 115454224252948) (lf 3187075) (lf 3187075))) (node (node (lf 5704491029) (lf 7896161312436369653788) (lf 5704491029) (lf 5704491029)) (node (lf 12685107381) (lf 17247944737) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 9224047651573859532808) (lf 8389369941) (lf 8389369941)) (node (lf 3162419) (lf 882787998256103446) (lf 3162419) (lf 3162419))) (node (node (lf 990895282853224602) (lf 9150368779262130241576) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 179226167328839) (lf 107762944606228) (lf 179226167328839) (lf 179226167328839)) (node (lf 8255266891) (lf 1098956382188765198) (lf 8255266891) (lf 8255266891)) (node (lf 3539297) (lf 93466407551014) (lf 3539297) (lf 3539297))) (node (node (lf 1351112876781576234) (lf 7822347324439237607470) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 114912858300559) (lf 10805100582) (lf 114912858300559) (lf 114912858300559)) (node (lf 1684415537855774774) (lf 1098956382189174798) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 6420169578360718196752) (lf 1062942977796128810) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 13758603403) (lf 6862900449926877265948) (lf 13758603403) (lf 13758603403)) (node (lf 8120639541) (lf 9298086864632337252424) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 141300801126474) (lf 8120901719) (lf 8120901719)) (node (lf 3375377) (lf 129749620408340) (lf 3375377) (lf 3375377))) (node (node (lf 100615985488019) (lf 7895990176750040891422) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 909815644542287880) (lf 4228243487) (lf 4228243487)) (node (lf 6376087631) (lf 945830694041731080) (lf 6376087631) (lf 6376087631)) (node (lf 3473729) (lf 84667093270554) (lf 3473729) (lf 3473729))) (node (node (lf 105014031999119) (lf 7896107275837910876200) (lf 105014031999119) (lf 105014031999119)) (node (lf 972891882211803272) (lf 88520752676886) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 138554573168844) (lf 693632410490978318) (lf 138554573168844) (lf 138554573168844)) (node (lf 3408241) (lf 1098986069003108390) (lf 3408241) (lf 3408241))) (node (node (lf 26941189349391) (lf 7896044233139708969014) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965201) (lf 141298653085738) (lf 7583965201) (lf 7583965201)) (node (lf 69827377979483) (lf 82465922400276) (lf 69827377979483) (lf 69827377979483)) (node (lf 6715371526736136437776) (lf 9224434979833511772202) (lf 6715371526736136437776) (lf 6715371526736136437776))))) (node (node (node (node (lf 172041) (lf 5829873772398985314328) (lf 111058593857586) (lf 172041)) (node (lf 7583703057) (lf 9371900852629469298742) (lf 7583703057) (lf 7583703057)) (node (lf 119861130453138) (lf 111061479538738) (lf 119861130453138) (lf 119861130453138)) (node (lf 68727732084845) (lf 1062934181702746132) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 113809185431687) (lf 7600842270470639566876) (lf 113809185431687) (lf 113809185431687)) (node (lf 34638576050203) (lf 9372026966613175435342) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 639585915219591176) (lf 52232909905995) (lf 52232909905995)) (node (lf 3375389) (lf 7453178242589612261398) (lf 3375389) (lf 3375389))) (node (node (lf 50029859676187) (lf 8855274911780210950174) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105535) (lf 1157518572252381198) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 1062924286098292744) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293515) (lf 7748515301152875118618) (lf 3293515) (lf 3293515))) (node (node (lf 161631296618535) (lf 9372080988917983051816) (lf 161631296618535) (lf 161631296618535)) (node (lf 12249124504285802504260) (lf 84671052693530) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 111225898279994892218925104) (lf 1125977980355788814) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3187075) (lf 1126015363751493670) (lf 3187075) (lf 3187075)))) (node (node (node (lf 84122371432583) (lf 7379454317788934766616) (lf 8707809066472044118084) (lf 84122371432583)) (node (lf 64324987412501) (lf 9150485882748046737466) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 1157536168062566468) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816735) (lf 882798990016725012) (lf 17114816735) (lf 17114816735))) (node (node (lf 7674638256168252850312) (lf 8855274910680699322396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9224227824150619963546) (lf 9372063002007264231514) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407855819) (lf 945830694041583624) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162411) (lf 765694407944257558) (lf 3162411) (lf 3162411))) (node (node (lf 8043618172539944263826) (lf 9298122870339612098590) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 5704884293) (lf 1098966829294845966) (lf 5704884293) (lf 5704884293)) (node (lf 2900074) (lf 9224281838754483224584) (lf 2900074) (lf 2900074)) (node (lf 3490133) (lf 909811795043631130) (lf 3490133) (lf 3490133))) (node (node (lf 10994736881380318609451) (lf 9372080991117006307372) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 15906611405) (lf 1062938033081122842) (lf 15906611405) (lf 15906611405)) (node (lf 138555110105268) (lf 1125977980355887118) (lf 138555110105268) (lf 138555110105268)) (node (lf 3506559) (lf 93466407616554) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1269899) (lf 9298086838244058185752) (lf 9224434997425697816650) (lf 1269899)) (node (lf 65425170161703) (lf 9298140900131284402234) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427317907479) (lf 141303082745926) (lf 65427317907479) (lf 65427317907479)) (node (lf 3318163) (lf 7919255572) (lf 3318163) (lf 3318163))) (node (node (lf 30238650343447) (lf 8855419025868775440412) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058205) (lf 141296371138568) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 7231817306008113594376) (lf 8389369885) (lf 8389369885)) (node (lf 3309875) (lf 82470351978518) (lf 3309875) (lf 3309875))) (node (node (lf 34636696870927) (lf 7379517376979811090472) (lf 34636696870927) (lf 34636696870927)) (node (lf 40136939708425) (lf 115459526115348) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 675618011981463566) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260771) (lf 111055640870950) (lf 3260771) (lf 3260771))) (node (node (lf 11879686315) (lf 9371909855430677545006) (lf 11879686315) (lf 11879686315)) (node (lf 13893197967) (lf 141300800765990) (lf 13893197967) (lf 13893197967)) (node (lf 66528440295513) (lf 8707773007988211138574) (lf 66528440295513) (lf 66528440295513)) (node (lf 7600761199080276983824) (lf 7748542331546732412970) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 13758734481) (lf 7822131141761518780444) (lf 13758734481) (lf 13758734481)) (node (lf 12416639157) (lf 9298122893429356281928) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 1157554860700041298) (lf 8120901705) (lf 8120901705)) (node (lf 3490065) (lf 945866977925742612) (lf 3490065) (lf 3490065))) (node (node (lf 7895918115861830975622) (lf 7600869293167915466782) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325103) (lf 141296371826696) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 74774709846024) (lf 8523604055) (lf 8523604055)) (node (lf 3178821) (lf 1062934181702844442) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140627843104910) (lf 9371864816135868874792) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12175328519692063703115) (lf 1157518572789252118) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1135039063399170220) (lf 693632412638461966) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3506545) (lf 115454224416806) (lf 3506545) (lf 3506545))) (node (node (lf 11142112670088899641358) (lf 9297996782744185028662) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16174948557) (lf 909820594022334506) (lf 16174948557) (lf 16174948557)) (node (lf 68727731871803) (lf 82468069883924) (lf 68727731871803) (lf 68727731871803)) (node (lf 9297933711458680799248) (lf 945863679390810162) (lf 9297933711458680799248) (lf 9297933711458680799248))))) (node (node (node (node (lf 10134560903) (lf 7822122132363240767512) (lf 134148204068914) (lf 10134560903)) (node (lf 16174686383) (lf 9298122883533751631926) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 17247830066) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672121417788) (lf 93461307244564) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7600842271574581174410) (lf 8043591149838238384156) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 67623924949019) (lf 9371909876321398472788) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694811) (lf 639585918575034376) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490077) (lf 882787994900414486) (lf 3490077) (lf 3490077))) (node (node (lf 1270064576834289691) (lf 8043681222930297585694) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 2105533) (lf 1157532865903755278) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 882780298453483528) (lf 2105567) (lf 2105567)) (node (lf 3490125) (lf 882790197279359002) (lf 3490125) (lf 3490125))) (node (node (lf 57727649128487) (lf 7379535393577343860780) (lf 57727649128487) (lf 57727649128487)) (node (lf 121509793849541) (lf 88521021210650) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727597867093) (lf 7748398200965493506062) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375485) (lf 137447141605414) (lf 3375485) (lf 3375485)))) (node (node (node (lf 110511187370119) (lf 6715425574329711493144) (lf 9224434994127162933316) (lf 110511187370119)) (node (lf 16443187381) (lf 9371864826031473524794) (lf 16443187381) (lf 16443187381)) (node (lf 1098999269653364932) (lf 141300398358596) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056895) (lf 93465468026900) (lf 1056895) (lf 1056895))) (node (node (lf 115459056910483) (lf 7896107269240841109532) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094124077) (lf 9372081028500401651824) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 675614713446580232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309867) (lf 82470351814678) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 9371927861033094037534) (lf 1286173) (lf 1286173)) (node (lf 13691846853) (lf 1157562552718147598) (lf 13691846853) (lf 13691846853)) (node (lf 66527500509225) (lf 78067875872782) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539291) (lf 93461844148262) (lf 3539291) (lf 3539291))) (node (node (lf 102816082665643) (lf 9371765740242601426990) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523139599) (lf 1125988427864424474) (lf 44535523139599) (lf 44535523139599)) (node (lf 69827109511255) (lf 882783599270068238) (lf 69827109511255) (lf 69827109511255)) (node (lf 6420151563962208682000) (lf 7748515309948968140842) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 11476787339) (lf 9298122867041077215256) (lf 11476787339) (lf 11476787339)) (node (lf 12752191671) (lf 9372026955618059157562) (lf 12752191671) (lf 12752191671)) (node (lf 122609976631447) (lf 141304022384710) (lf 122609976631447) (lf 122609976631447)) (node (lf 3482023) (lf 945863679390810132) (lf 3482023) (lf 3482023))) (node (node (lf 1252047977422454807) (lf 9372026939125384740892) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091037) (lf 88519813152776) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 693629116385280008) (lf 14832853149) (lf 14832853149)) (node (lf 3522871) (lf 7748542320551616135190) (lf 3522871) (lf 3522871))) (node (node (lf 52231030431767) (lf 9371765736944066543656) (lf 52231030431767) (lf 52231030431767)) (node (lf 57729259970569) (lf 141303082745876) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314408012) (lf 675618014128947214) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3211625) (lf 134148203626534) (lf 3211625) (lf 3211625))) (node (node (lf 15906218155) (lf 7896026217641687826484) (lf 15906218155) (lf 15906218155)) (node (lf 5436465225) (lf 8657895462) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445950812216) (lf 945833994053369870) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 8855139796094808195088) (lf 909820591136653354) (lf 8855139796094808195088) (lf 8855139796094808195088)))) (node (node (node (lf 112161729937546) (lf 9150296715071022415900) (lf 112161729937546) (lf 112161729937546)) (node (lf 12416622761) (lf 9372026963314640552008) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 141303082745960) (lf 16711885015) (lf 16711885015)) (node (lf 3293463) (lf 111058593857556) (lf 3293463) (lf 3293463))) (node (node (lf 1253401) (lf 7379517371482252951582) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 88520215658510) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 765686708141637640) (lf 8523603999) (lf 8523603999)) (node (lf 3227975) (lf 765696602404110362) (lf 3227975) (lf 3227975))) (node (node (lf 270365) (lf 7896161319033439420456) (lf 270365) (lf 270365)) (node (lf 1486246157188972619) (lf 88520752939030) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 17114734799) (lf 9002704740385986658318) (lf 17114734799) (lf 17114734799)) (node (lf 3309941) (lf 7919419430) (lf 3309941) (lf 3309941))) (node (node (lf 11745452175) (lf 8855337975369133785142) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 141298653528106) (lf 1728595) (lf 1728595)) (node (lf 67627146502203) (lf 1062931982679457812) (lf 67627146502203) (lf 67627146502203)) (node (lf 9150404794865009737744) (lf 107760058925106) (lf 9150404794865009737744) (lf 9150404794865009737744))))) (node (node (node (node (lf 2751602697) (lf 6641539518842936737816) (lf 107759119417412) (lf 2751602697)) (node (lf 16174686377) (lf 9372026953419035902006) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632852) (lf 17247944754) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664527037) (lf 111055640772628) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10035244966473436872712) (lf 7896026204447548293148) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 138001394393243) (lf 9371927891819419615318) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439179) (lf 9224011622776840503304) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522847) (lf 82470351716374) (lf 3522847) (lf 3522847))) (node (node (lf 102814874558603) (lf 9371864810638310735902) (lf 102814874558603) (lf 102814874558603)) (node (lf 1450145) (lf 1157536164438687758) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 9224254817156718952456) (lf 2105565) (lf 2105565)) (node (lf 3195219) (lf 84669375234074) (lf 3195219) (lf 3195219))) (node (node (lf 11879653513) (lf 8043699245025388494892) (lf 11879653513) (lf 11879653513)) (node (lf 14832738507) (lf 88521021374490) (lf 14832738507) (lf 14832738507)) (node (lf 1675407239156768820) (lf 882783596854001678) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3473789) (lf 1126034055449444390) (lf 3473789) (lf 3473789)))) (node (node (node (lf 110512261177481) (lf 7600878297068635340824) (lf 1062964968028782662) (lf 110512261177481)) (node (lf 31339772796967) (lf 9371873833230728282170) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587159) (lf 141300398473284) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105599) (lf 1125993373518610452) (lf 2105599) (lf 2105599))) (node (node (lf 3556974613) (lf 7896134290838605381660) (lf 3556974613) (lf 3556974613)) (node (lf 8389107765) (lf 88521021857818) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 675614715594063880) (lf 6241869909) (lf 6241869909)) (node (lf 3457325) (lf 7453367393773962166294) (lf 3457325) (lf 3457325))) (node (node (lf 10478164998020239958042) (lf 9372080983420424912926) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1468220762757857351) (lf 17247289364) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621361843598065704) (lf 78070023356430) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440993) (lf 945849385739436070) (lf 3440993) (lf 3440993))) (node (node (lf 102266259726474) (lf 9297996778346138517550) (lf 102266259726474) (lf 102266259726474)) (node (lf 52232104501263) (lf 10804936742) (lf 52232104501263) (lf 52232104501263)) (node (lf 1684415537923154006) (lf 909805195021041678) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 7600743184681767469072) (lf 882798993372381226) (lf 7600743184681767469072) (lf 7600743184681767469072)))) (node (node (node (lf 13624500363) (lf 6346391615862070296604) (lf 13624500363) (lf 13624500363)) (node (lf 12752183446) (lf 7600977402648716738632) (lf 12752183446) (lf 12752183446)) (node (lf 118761685926038) (lf 141300801011786) (lf 118761685926038) (lf 118761685926038)) (node (lf 3326217) (lf 1126007667169984532) (lf 3326217) (lf 3326217))) (node (node (lf 100615582834835) (lf 6862963501421172195358) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341791) (lf 141296371384328) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 74770146443272) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 82471291781142) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614550765582) (lf 8855274917277769089064) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 119310502109321) (lf 137449758998548) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091597) (lf 8707538820807587446798) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309933) (lf 909834881834975270) (lf 3309933) (lf 3309933))) (node (node (lf 15906349229) (lf 9372026952319524274228) (lf 15906349229) (lf 15906349229)) (node (lf 7583965261) (lf 10805493798) (lf 7583965261) (lf 7583965261)) (node (lf 1153058410180837560) (lf 1062927585304739854) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 7600770206279531741200) (lf 9224317886243199926314) (lf 7600770206279531741200) (lf 7600770206279531741200)))) (node (node (node (lf 25840603766799) (lf 7895963154052764991516) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622825) (lf 9150566957436944203852) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 1157559260491448428) (lf 14564368537) (lf 14564368537)) (node (lf 3424537) (lf 129749620686868) (lf 3424537) (lf 3424537))) (node (node (lf 84628054252200188107210760) (lf 9150404802561591132190) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499761) (lf 725164211931660302) (lf 499761) (lf 499761)) (node (lf 14967038159) (lf 9002776794681489833992) (lf 14967038159) (lf 14967038159)) (node (lf 3424585) (lf 8707628899397204787226) (lf 3424585) (lf 3424585))) (node (node (lf 1319069) (lf 8855419032465845207080) (lf 1319069) (lf 1319069)) (node (lf 119860459298954) (lf 141297311350806) (lf 119860459298954) (lf 119860459298954)) (node (lf 2089135) (lf 78068681326606) (lf 2089135) (lf 2089135)) (node (lf 3309943) (lf 1062960569982205990) (lf 3309943) (lf 3309943))) (node (node (lf 3288719405) (lf 9150503894947532996662) (lf 3288719405) (lf 3288719405)) (node (lf 185823505596499) (lf 93469293854762) (lf 185823505596499) (lf 185823505596499)) (node (lf 139105067032763) (lf 84664945688596) (lf 139105067032763) (lf 139105067032763)) (node (lf 9297996761853464100880) (lf 129749620408370) (lf 9297996761853464100880) (lf 9297996761853464100880)))))) (node (node (node (node (node (lf 1204359) (lf 9371864802941729341456) (lf 111057654333490) (lf 1204359)) (node (lf 7583703085) (lf 9150512902146787754038) (lf 7583703085) (lf 7583703085)) (node (lf 119861130461395) (lf 141300398063666) (lf 119861130461395) (lf 119861130461395)) (node (lf 138555311210682) (lf 909811792090447892) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1216014783430656015) (lf 8043555121041219354652) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 67624059232283) (lf 9298113889528636407886) (lf 67624059232283) (lf 67624059232283)) (node (lf 51133398278219) (lf 141303619698804) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244315) (lf 134148338384916) (lf 3244315) (lf 3244315))) (node (node (lf 972878685320454280) (lf 7600896314765679738910) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564857) (lf 78073982926862) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 909801896485994504) (lf 778321) (lf 778321)) (node (lf 3195211) (lf 84670314594330) (lf 3195211) (lf 3195211))) (node (node (lf 1474728) (lf 9372026945722454507560) (lf 1474728) (lf 1474728)) (node (lf 59929625469003) (lf 141297311465494) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722695729) (lf 1062927584633077774) (lf 62129722695729) (lf 62129722695729)) (node (lf 3473785) (lf 1062964968028782630) (lf 3473785) (lf 3473785)))) (node (node (node (lf 40134926016521) (lf 9297870665461944008728) (lf 909834884787814468) (lf 40134926016521)) (node (lf 168229171789875) (lf 7896107285733515526202) (lf 168229171789875) (lf 168229171789875)) (node (lf 134704470319301) (lf 107760797139012) (lf 134704470319301) (lf 134704470319301)) (node (lf 115457138711704186634616894) (lf 7919157268) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 9731956873) (lf 7600896313666168111132) (lf 9731956873) (lf 9731956873)) (node (lf 855787295844155546) (lf 9150666044325327929434) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 138003676356819) (lf 74770146295816) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326247) (lf 765694404723032086) (lf 3326247) (lf 3326247))) (node (node (lf 120409073868947) (lf 8043735266125826129950) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 88520216346638) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 1125974681821167624) (lf 2105553) (lf 2105553)) (node (lf 3375445) (lf 909811794104107034) (lf 3375445) (lf 3375445))) (node (node (lf 58827831877675) (lf 9150548925446248644652) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306960629957) (lf 1157540563290570778) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905641074869) (lf 1062927584633176078) (lf 136905641074869) (lf 136905641074869)) (node (lf 3408255) (lf 945849385739501610) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7379454317793767399558) (lf 7896107267041817853976) (lf 1062960569982451786) (lf 7379454317793767399558)) (node (lf 30239992635415) (lf 9371909862027747311674) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 115459526115398) (lf 47834326425623) (lf 47834326425623)) (node (lf 3219847) (lf 6979731476) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 8043735265026314502172) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 137449759055994) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 693629111956094984) (lf 6241820701) (lf 6241820701)) (node (lf 3195187) (lf 9224254824853300346902) (lf 3195187) (lf 3195187))) (node (node (lf 1302559) (lf 9297942731852075089960) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 10805100564) (lf 1646665) (lf 1646665)) (node (lf 8255266859) (lf 78073244581902) (lf 8255266859) (lf 8255266859)) (node (lf 3162467) (lf 1125993373518610470) (lf 3162467) (lf 3162467))) (node (node (lf 11068532865974057410602) (lf 7896161322331974303790) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14027448463) (lf 8657616934) (lf 14027448463) (lf 14027448463)) (node (lf 2039929) (lf 78073244991502) (lf 2039929) (lf 2039929)) (node (lf 6715317483540607893520) (lf 1098971775351963690) (lf 6715317483540607893520) (lf 6715317483540607893520)))) (node (node (node (lf 13758734475) (lf 7379409283991684235292) (lf 13758734475) (lf 13758734475)) (node (lf 3825541145) (lf 7896161336625625464904) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 1126010968322555978) (lf 5973401625) (lf 5973401625)) (node (lf 3408145) (lf 134148203790356) (lf 3408145) (lf 3408145))) (node (node (lf 118208171532435) (lf 8043564129339985739806) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 1157536164036034568) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 74773770321928) (lf 8523604059) (lf 8523604059)) (node (lf 3506497) (lf 909811792090546202) (lf 3506497) (lf 3506497))) (node (node (lf 122606218043535) (lf 8043681228427855724584) (lf 122606218043535) (lf 122606218043535)) (node (lf 1663051) (lf 82472029437974) (lf 1663051) (lf 1663051)) (node (lf 138554573168812) (lf 6272586617472006963214) (lf 138554573168812) (lf 138554573168812)) (node (lf 3441009) (lf 107760058925094) (lf 3441009) (lf 3441009))) (node (node (lf 34637770743847) (lf 8043618185729653817398) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027448525) (lf 882798996258062378) (lf 14027448525) (lf 14027448525)) (node (lf 69827377979451) (lf 765694402843820052) (lf 69827377979451) (lf 69827377979451)) (node (lf 6862963493724590800912) (lf 1125993373519233066) (lf 6862963493724590800912) (lf 6862963493724590800912))))) (node (node (node (node (lf 565257) (lf 6715317487938654404632) (lf 1126010965704917042) (lf 565257)) (node (lf 11879702701) (lf 8043744286519220420662) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 141300800766002) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672658419804) (lf 1098962979258581012) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6420178585566483398790) (lf 7895990175650529263644) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 67624193450011) (lf 9372062995410194464846) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232909905947) (lf 6272532570977943535624) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391773) (lf 693636813906198550) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 9150422816960100646942) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548473) (lf 88520215904270) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 1098953083654127624) (lf 1827037) (lf 1827037)) (node (lf 3342667) (lf 882790196339834906) (lf 3342667) (lf 3342667))) (node (node (lf 161631833489447) (lf 7822203208151649861676) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912724082885) (lf 141297579245594) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177905) (lf 765690005334343694) (lf 16175177905) (lf 16175177905)) (node (lf 3219847) (lf 129749620686886) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92918464454791) (lf 7895963151853741735960) (lf 9224317900536851087428) (lf 92918464454791)) (node (lf 11363716799950966136882) (lf 9298059835337991585850) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 990910679573217476) (lf 945863679390810145) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 17114816703) (lf 93463186325524) (lf 17114816703) (lf 17114816703))) (node (node (lf 10403111059) (lf 9150422815860589019164) (lf 10403111059) (lf 10403111059)) (node (lf 1126003273486385306) (lf 9372081016405773746266) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 120410684874907) (lf 1062924286098046984) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 882787994900512790) (lf 3195179) (lf 3195179))) (node (node (lf 8043618172539944263818) (lf 8855419026968287068190) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1459212463857270853) (lf 1157559254183215118) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 66528037642313) (lf 945830695518486536) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359063) (lf 945840591123136538) (lf 3359063) (lf 3359063))) (node (node (lf 1342130966160048171) (lf 6863008546213539004462) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8707854109071898132676) (lf 1157554856941944858) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136355885252788) (lf 882783596988366862) (lf 136355885252788) (lf 136355885252788)) (node (lf 3539327) (lf 1125993373518676010) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1400971) (lf 9371873814539030609944) (lf 1126010965705277514) (lf 1400971)) (node (lf 65424633159703) (lf 9371927876426256826426) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 10805493830) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 137447141163028) (lf 3350935) (lf 3350935))) (node (node (lf 47830836387863) (lf 9150566931048665137180) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091061) (lf 725162012505718792) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 693629114103578632) (lf 14832853205) (lf 14832853205)) (node (lf 3326259) (lf 1062931982679851030) (lf 3326259) (lf 3326259))) (node (node (lf 52228882915343) (lf 7896026211044618059816) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729796874311) (lf 141301337702420) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930605) (lf 6272568603073497448462) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309923) (lf 115454224252966) (lf 3309923) (lf 3309923))) (node (node (lf 12684992683) (lf 9150666020136072118318) (lf 12684992683) (lf 12684992683)) (node (lf 14966972559) (lf 115459526115366) (lf 14966972559) (lf 14966972559)) (node (lf 66528440295481) (lf 9002920913168100835342) (lf 66528440295481) (lf 66528440295481)) (node (lf 7822122127965194256400) (lf 909820590197129258) (lf 7822122127965194256400) (lf 7822122127965194256400)))) (node (node (node (lf 13758734493) (lf 7895918118056491204636) (lf 13758734493) (lf 13758734493)) (node (lf 12416639145) (lf 8855419050058031251528) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 1157559258746617938) (lf 8120901657) (lf 8120901657)) (node (lf 3522833) (lf 111057654333460) (lf 3522833) (lf 3522833))) (node (node (lf 7896026205551489900690) (lf 7896017198347805163550) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12819325087) (lf 1157554855733985288) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 1125974681820905480) (lf 6376054815) (lf 6376054815)) (node (lf 3293509) (lf 1098962979258679322) (lf 3293509) (lf 3293509))) (node (node (lf 8191210140627843072142) (lf 8855364989270316662824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1486237360290627659) (lf 88520752775190) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2089201) (lf 7453178238191565750286) (lf 2089201) (lf 2089201)) (node (lf 3539313) (lf 6979895334) (lf 3539313) (lf 3539313))) (node (node (lf 11879702699) (lf 9371783759039157452854) (lf 11879702699) (lf 11879702699)) (node (lf 16174948553) (lf 1157536166317735978) (lf 16174948553) (lf 16174948553)) (node (lf 69827243630683) (lf 909809593067159572) (lf 69827243630683) (lf 69827243630683)) (node (lf 7600842263873569800208) (lf 107759119401010) (lf 7600842263873569800208) (lf 7600842263873569800208))))) (node (node (node (node (lf 10134610055) (lf 7895909108658213191704) (lf 134148338384946) (lf 10134610055)) (node (lf 11879686313) (lf 9371909859828724056118) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158293) (lf 141303082745906) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792886373586534460) (lf 3355754516) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7600842271574581174406) (lf 9371756723147742019612) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 67623924883483) (lf 9372026969911710318676) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072629275) (lf 7453124191697502322696) (lf 67626072629275) (lf 67626072629275)) (node (lf 3359007) (lf 82468070014998) (lf 3359007) (lf 3359007))) (node (node (lf 87421711769747) (lf 9150485867354883948574) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515697) (lf 88520216068110) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 7453367386077380771848) (lf 1826977) (lf 1826977)) (node (lf 3359055) (lf 9224254827052323602458) (lf 3359055) (lf 3359055))) (node (node (lf 57727112241161) (lf 7527109346167288709164) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 141297579343898) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727597867061) (lf 8707628892800135020558) (lf 68727597867061) (lf 68727597867061)) (node (lf 3391869) (lf 1099008059235991590) (lf 3391869) (lf 3391869)))) (node (node (node (lf 110512261111943) (lf 7896017195049270280216) (lf 1062960569982206022) (lf 110512261111943)) (node (lf 16443220149) (lf 8043708259921224646714) (lf 16443220149) (lf 16443220149)) (node (lf 1098999269854716100) (lf 1062957275004371012) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1056893) (lf 1062942977795899412) (lf 1056893) (lf 1056893))) (node (node (lf 1946361877) (lf 8043681221830785957916) (lf 1946361877) (lf 1946361877)) (node (lf 4094124061) (lf 9372081032898448162936) (lf 4094124061) (lf 4094124061)) (node (lf 8191345281055680184474) (lf 6272568599774962565128) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326251) (lf 1098960780235522070) (lf 3326251) (lf 3326251))) (node (node (lf 33537051025429) (lf 9298239963929923944478) (lf 33537051025429) (lf 33537051025429)) (node (lf 14228717765) (lf 88520752545812) (lf 14228717765) (lf 14228717765)) (node (lf 1621361844068098120) (lf 765690004797292558) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3318163) (lf 882798990016725030) (lf 3318163) (lf 3318163))) (node (node (lf 837765199746654346) (lf 7527109347266800336942) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 52232104534087) (lf 1157562553523453978) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827109511223) (lf 8707745986390446866446) (lf 69827109511223) (lf 69827109511223)) (node (lf 6715299469142098378768) (lf 882798992432857130) (lf 6715299469142098378768) (lf 6715299469142098378768)))) (node (node (node (lf 13624270987) (lf 9371909843336049639448) (lf 13624270987) (lf 13624270987)) (node (lf 104465954168982) (lf 9298276008120105762874) (lf 104465954168982) (lf 104465954168982)) (node (lf 122060287959250) (lf 945866983227408458) (lf 122060287959250) (lf 122060287959250)) (node (lf 3514795) (lf 107759119400980) (lf 3514795) (lf 3514795))) (node (node (lf 1252047979033067543) (lf 9372080982320913285148) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564735) (lf 141296371286024) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 693629117324804104) (lf 14832804045) (lf 14832804045)) (node (lf 3359035) (lf 909809596020375574) (lf 3359035) (lf 3359035))) (node (node (lf 86441664234464075638292494) (lf 7379535391378320605224) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 99135754527527676485877768) (lf 141303619682324) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429788193594314407980) (lf 7453160223793056235534) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309929) (lf 7919255590) (lf 3309929) (lf 3309929))) (node (node (lf 1450157) (lf 9371765743541136310324) (lf 1450157) (lf 1450157)) (node (lf 7583965263) (lf 17247830054) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445145505848) (lf 8707809036785230168078) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 9150287701274697891856) (lf 9224281857446180896810) (lf 9150287701274697891856) (lf 9150287701274697891856)))) (node (node (node (lf 112161730035850) (lf 9297870667660967264284) (lf 112161730035850) (lf 112161730035850)) (node (lf 12416622745) (lf 9298276015816687157320) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 141303619682408) (lf 14564384921) (lf 14564384921)) (node (lf 3326231) (lf 1126010965704917012) (lf 3326231) (lf 3326231))) (node (node (lf 13745439023113) (lf 7600878300367170224158) (lf 13745439023113) (lf 13745439023113)) (node (lf 516153) (lf 725162012908371982) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 7453250292487068925960) (lf 14967070935) (lf 14967070935)) (node (lf 3260743) (lf 7231889373497756303386) (lf 3260743) (lf 3260743))) (node (node (lf 270361) (lf 8855401018067335692328) (lf 270361) (lf 270361)) (node (lf 120410416455883) (lf 141297311072278) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114734767) (lf 693632415859687438) (lf 17114734767) (lf 17114734767)) (node (lf 3211639) (lf 137447141326886) (lf 3211639) (lf 3211639))) (node (node (lf 12819226767) (lf 9150485880549023481910) (lf 12819226767) (lf 12819226767)) (node (lf 50033618231379) (lf 1062942981353209898) (lf 50033618231379) (lf 50033618231379)) (node (lf 13946297033705294348346) (lf 1098960780235292692) (lf 13946297033705294348346) (lf 13946297033705294348346)) (node (lf 9371765723749927010320) (lf 1126007667169984562) (lf 9371765723749927010320) (lf 9371765723749927010320))))) (node (node (node (node (lf 2751668233) (lf 6862900447727854010392) (lf 1062957271447289924) (lf 2751668233)) (node (lf 16174686353) (lf 9298276005921082507318) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400518164) (lf 137449758998578) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445872513900345000124) (lf 115454224154644) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10035389081661512728584) (lf 8043600157037493141532) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 105015911211163) (lf 9150666042126304673878) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003542139091) (lf 675614712372822024) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211559) (lf 1062931982679588886) (lf 3211559) (lf 3211559))) (node (node (lf 120409073885339) (lf 7822347315643144585246) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105521) (lf 945833992576573454) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 945830694041993224) (lf 1810593) (lf 1810593)) (node (lf 3227987) (lf 1062934181703106586) (lf 3227987) (lf 3227987))) (node (node (lf 12416524425) (lf 9371864818334892130348) (lf 12416524425) (lf 12416524425)) (node (lf 15906480331) (lf 141297579507738) (lf 15906480331) (lf 15906480331)) (node (lf 1675405039931916340) (lf 78070023602190) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3506557) (lf 137447141720102) (lf 3506557) (lf 3506557)))) (node (node (node (lf 110512261243017) (lf 7896026202248525037592) (lf 1126029657402867782) (lf 110512261243017)) (node (lf 65424767508531) (lf 8043735281518988918842) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254343) (lf 1126007669787672644) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105597) (lf 107756703334420) (lf 2105597) (lf 2105597))) (node (node (lf 5704458261) (lf 8043708243428550230044) (lf 5704458261) (lf 5704458261)) (node (lf 4094009373) (lf 10805583910) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 7453160220494521352200) (lf 6241869901) (lf 6241869901)) (node (lf 3506477) (lf 7748515298953851863062) (lf 3506477) (lf 3506477))) (node (node (lf 10478164998020239958036) (lf 7379481348182792060968) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1468220762757857351) (lf 93469293232148) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8255283307) (lf 909805195020632078) (lf 8255283307) (lf 8255283307)) (node (lf 3473761) (lf 93465468026918) (lf 3473761) (lf 3473761))) (node (node (lf 1417261) (lf 9371783754641110941742) (lf 1417261) (lf 1417261)) (node (lf 12322848423588720623686) (lf 17247387686) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1684415537923153974) (lf 945833992576876558) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 7895891089861657165840) (lf 9224254835848416624682) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 11611021451) (lf 6420178592157042720796) (lf 11611021451) (lf 11611021451)) (node (lf 3825655833) (lf 9371864833728054919240) (lf 3825655833) (lf 3825655833)) (node (lf 122060287959190) (lf 1062960573539254346) (lf 122060287959190) (lf 122060287959190)) (node (lf 3211535) (lf 111055641034772) (lf 3211535) (lf 3211535))) (node (node (lf 118207768879251) (lf 8043555122140730982430) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341883) (lf 882794046778015752) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 882780298319020040) (lf 14832738461) (lf 14832738461)) (node (lf 3375425) (lf 765696601867206682) (lf 3375425) (lf 3375425))) (node (node (lf 87421577519247) (lf 9150422822457658785832) (lf 87421577519247) (lf 87421577519247)) (node (lf 118761216090308) (lf 725164212468531222) (lf 118761216090308) (lf 118761216090308)) (node (lf 139104396091565) (lf 9002686725987477143566) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342701) (lf 945863679390810150) (lf 3342701) (lf 3342701))) (node (node (lf 1941677) (lf 9372080995515052818484) (lf 1941677) (lf 1941677)) (node (lf 5436448785) (lf 17247944742) (lf 5436448785) (lf 5436448785)) (node (lf 140754200232120) (lf 9224434964440348983310) (lf 140754200232120) (lf 140754200232120)) (node (lf 8043492064049366286352) (lf 1062942977796407338) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 43432789811215) (lf 8043537106642709839900) (lf 43432789811215) (lf 43432789811215)) (node (lf 1531963) (lf 9372026965513663807564) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 129753177571436) (lf 16711885001) (lf 16711885001)) (node (lf 3473689) (lf 7919697940) (lf 3473689) (lf 3473689))) (node (node (lf 84628054252200188107194376) (lf 9297978755151535980574) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 466993) (lf 693632416597884942) (lf 466993) (lf 466993)) (node (lf 17114587351) (lf 765686711362863112) (lf 17114587351) (lf 17114587351)) (node (lf 3457353) (lf 9224137733462011756570) (lf 3457353) (lf 3457353))) (node (node (lf 1319065) (lf 9150566937645734903848) (lf 1319065) (lf 1319065)) (node (lf 119860593516682) (lf 1062938032812687382) (lf 119860593516682) (lf 119860593516682)) (node (lf 1695919) (lf 882783596853903374) (lf 1695919) (lf 1695919)) (node (lf 3342711) (lf 1098989367538040870) (lf 3342711) (lf 3342711))) (node (node (lf 3288719377) (lf 9371864823832450269238) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 141298653642794) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204578660539) (lf 765696601867108372) (lf 140204578660539) (lf 140204578660539)) (node (lf 9371783738148436525072) (lf 134148203790386) (lf 9371783738148436525072) (lf 9371783738148436525072)))))) (node (node (node (node (node (lf 1204363) (lf 9372026932528314974224) (lf 1062960569982206002) (lf 1204363)) (node (lf 3288670225) (lf 9298086854736732602422) (lf 3288670225) (lf 3288670225)) (node (lf 117661972979858) (lf 10805100594) (lf 117661972979858) (lf 117661972979858)) (node (lf 139654822838458) (lf 945840589646282772) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1216014783430770703) (lf 9297933718055750565916) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 34638576115755) (lf 9371900865823608832078) (lf 34638576115755) (lf 34638576115755)) (node (lf 51133398278171) (lf 1157562559563251828) (lf 51133398278171) (lf 51133398278171)) (node (lf 3277083) (lf 693636808537489430) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 7822257243650597011486) (lf 1269787) (lf 1269787)) (node (lf 1564849) (lf 141296773939214) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 945830694041829384) (lf 761937) (lf 761937)) (node (lf 3244363) (lf 882790194058133530) (lf 3244363) (lf 3244363))) (node (node (lf 1474732) (lf 9298275998224501112872) (lf 1474732) (lf 1474732)) (node (lf 12249052440094493458500) (lf 84664945745946) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13577380161132188794928) (lf 1098956382188912654) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3506553) (lf 1098993765584617510) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40134926082057) (lf 9371657641756916432920) (lf 9224281871739832057924) (lf 40134926082057)) (node (lf 168229171806259) (lf 8043681238323460374586) (lf 168229171806259) (lf 168229171806259)) (node (lf 134704738771141) (lf 141300398080068) (lf 134704738771141) (lf 134704738771141)) (node (lf 14093889002893577273406) (lf 137447141064724) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 11879456911) (lf 7822257242551085383708) (lf 11879456911) (lf 11879456911)) (node (lf 1126004373065261226) (lf 9372026973210245202010) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 122610245066907) (lf 74771488473096) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424553) (lf 7453250300183650320406) (lf 3424553) (lf 3424553))) (node (node (lf 6862900449933387776138) (lf 9298113863140357341214) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5167980613) (lf 141296774479886) (lf 5167980613) (lf 5167980613)) (node (lf 1712289) (lf 8707773004689676255240) (lf 1712289) (lf 1712289)) (node (lf 3391829) (lf 8707773014585280905242) (lf 3391829) (lf 3391829))) (node (node (lf 58827831894059) (lf 9298122878036193493036) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832738501) (lf 88521021653018) (lf 14832738501) (lf 14832738501)) (node (lf 139104664330421) (lf 1098956382189010958) (lf 139104664330421) (lf 139104664330421)) (node (lf 3441023) (lf 1062942977795964970) (lf 3441023) (lf 3441023)))) (node (node (node (lf 900812294652559497) (lf 9371864807339775852568) (lf 9003074068540780544074) (lf 900812294652559497)) (node (lf 65424633258023) (lf 8855419042361449857082) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 141301337702470) (lf 65426781003799) (lf 65426781003799)) (node (lf 3252619) (lf 129749620244500) (lf 3252619) (lf 3252619))) (node (node (lf 5704687637) (lf 9298122869240100470812) (lf 5704687637) (lf 5704687637)) (node (lf 16980091067) (lf 725157614459142152) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 6272586614173472079880) (lf 8389369933) (lf 8389369933)) (node (lf 3227955) (lf 909809593067552790) (lf 3227955) (lf 3227955))) (node (node (lf 17044242358287) (lf 9371729708147047514152) (lf 17044242358287) (lf 17044242358287)) (node (lf 48933166964805) (lf 17247551508) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 1125977980355641358) (lf 7181262891) (lf 7181262891)) (node (lf 3195235) (lf 107756703334438) (lf 3195235) (lf 3195235))) (node (node (lf 1351139265865949226) (lf 8855401021365870575662) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 14966972619) (lf 17247551526) (lf 14966972619) (lf 14966972619)) (node (lf 66528440393833) (lf 1125977980356050958) (lf 66528440393833) (lf 66528440393833)) (node (lf 6862891436130552741904) (lf 93466407780394) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 11611119761) (lf 7526983236581629083676) (lf 11611119761) (lf 11611119761)) (node (lf 8120639529) (lf 8855401035659521736776) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 1157562556744679498) (lf 8120901717) (lf 8120901717)) (node (lf 3440913) (lf 7919419412) (lf 3440913) (lf 3440913))) (node (node (lf 118208171532423) (lf 8855220868584682405918) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341855) (lf 1157540562082611208) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 1062924286098194440) (lf 6376087583) (lf 6376087583)) (node (lf 3522881) (lf 945840589646381082) (lf 3522881) (lf 3522881))) (node (node (lf 122608365592727) (lf 9298059825442386935848) (lf 122608365592727) (lf 122608365592727)) (node (lf 50033081294923) (lf 141297310810134) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957301805228) (lf 693632411296284686) (lf 131957301805228) (lf 131957301805228)) (node (lf 3457393) (lf 1126007667169984550) (lf 3457393) (lf 3457393))) (node (node (lf 25841409253391) (lf 8855274924974350483510) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448521) (lf 93469293461546) (lf 14027448521) (lf 14027448521)) (node (lf 68727732002907) (lf 82466727706644) (lf 68727732002907) (lf 68727732002907)) (node (lf 7895981161854204739600) (lf 107756837699634) (lf 7895981161854204739600) (lf 7895981161854204739600))))) (node (node (node (node (lf 565269) (lf 6862891440528599253016) (lf 115455700910130) (lf 565269)) (node (lf 11879702697) (lf 8855401025763917086774) (lf 11879702697) (lf 11879702697)) (node (lf 51132995625029) (lf 141301337702450) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672658419772) (lf 84670314397716) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7600770206283894702214) (lf 8043564128240474112028) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 32439015923739) (lf 9372081009808703979598) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694859) (lf 639585917232857096) (lf 67626072694859) (lf 67626072694859)) (node (lf 3440925) (lf 765694402843951126) (lf 3440925) (lf 3440925))) (node (node (lf 50031738740763) (lf 9297996769550045495326) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 141296774037518) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 74774709944328) (lf 1827033) (lf 1827033)) (node (lf 3391821) (lf 8707745992987516633114) (lf 3391821) (lf 3391821))) (node (node (lf 161631833538599) (lf 7896026213243641315372) (lf 161631833538599) (lf 161631833538599)) (node (lf 130306155323595) (lf 765700457674129434) (lf 130306155323595) (lf 130306155323595)) (node (lf 1153054011597390000) (lf 7231889366900686536718) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3244411) (lf 134148204068902) (lf 3244411) (lf 3244411)))) (node (node (node (lf 110510650499207) (lf 7600842268271616311320) (lf 1062957271447568452) (lf 110510650499207)) (node (lf 93091568025198314593337364) (lf 8043699252721969889338) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854716114) (lf 945863684692525124) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153061709118423230) (lf 909820588183601172) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14161207443) (lf 9297996768450533867548) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998013082) (lf 9298276037806919712880) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138003407855771) (lf 74774709698568) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244331) (lf 82468070113302) (lf 3244331) (lf 3244331))) (node (node (lf 8043618171440365453450) (lf 9150566932148176764958) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111747322053) (lf 88520216461326) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642281) (lf 675618010907705358) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539287) (lf 84670315036698) (lf 3539287) (lf 3539287))) (node (node (lf 1342130966965354539) (lf 7896026214343152943150) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1695823) (lf 88521021767706) (lf 1695823) (lf 1695823)) (node (lf 138554908508340) (lf 7453367389375915655182) (lf 138554908508340) (lf 138554908508340)) (node (lf 5756068777307456864272) (lf 882798990151155754) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 1663115) (lf 7896161310237346398232) (lf 9224435001823744327762) (lf 1663115)) (node (lf 93696104730989123407757334) (lf 9150666026733141884986) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 17247944774) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3416479) (lf 107756837699604) (lf 3416479) (lf 3416479))) (node (node (lf 47832447000599) (lf 9298140883638609985564) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 725164211529007112) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 7453178234893030866952) (lf 14832853197) (lf 14832853197)) (node (lf 3391797) (lf 82471291502614) (lf 3391797) (lf 3391797))) (node (node (lf 52231030431771) (lf 8855256902879259574312) (lf 52231030431771) (lf 52231030431771)) (node (lf 57730333745223) (lf 17247830036) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722466349) (lf 675618012786769934) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342691) (lf 6979731494) (lf 3342691) (lf 3342691))) (node (node (lf 1417387) (lf 9372026949020989390894) (lf 1417387) (lf 1417387)) (node (lf 999913480378728590) (lf 141301337702438) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 66528306077785) (lf 909805197973864462) (lf 66528306077785) (lf 66528306077785)) (node (lf 7895909104260166680592) (lf 8707773023381373927466) (lf 7895909104260166680592) (lf 7895909104260166680592)))) (node (node (node (lf 94568470151306) (lf 8043492070646436053020) (lf 94568470151306) (lf 94568470151306)) (node (lf 12416639129) (lf 9150566955237920948296) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 141301337997394) (lf 14564384981) (lf 14564384981)) (node (lf 3211543) (lf 1062960569982205972) (lf 3211543) (lf 3211543))) (node (node (lf 7896026205551489900678) (lf 8043591150937750011934) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 17114325179) (lf 1157559253780561928) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 765686706799460360) (lf 8523604047) (lf 8523604047)) (node (lf 3162439) (lf 84670314496026) (lf 3162439) (lf 3162439))) (node (node (lf 1318945) (lf 9150512894450206359592) (lf 1318945) (lf 1318945)) (node (lf 1486246156383649867) (lf 141297310908438) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1974479) (lf 7748326143371455447054) (lf 1974479) (lf 1974479)) (node (lf 3178869) (lf 129749620408358) (lf 3178869) (lf 3178869))) (node (node (lf 11879702671) (lf 7600959378354602573878) (lf 11879702671) (lf 11879702671)) (node (lf 14027399313) (lf 1157540564364312618) (lf 14027399313) (lf 14027399313)) (node (lf 69827243630651) (lf 945838390622994452) (lf 69827243630651) (lf 69827243630651)) (node (lf 7379517363785671557136) (lf 1062957271447273522) (lf 7379517363785671557136) (lf 7379517363785671557136))))) (node (node (node (node (lf 1122313) (lf 8043483061248158040088) (lf 909834881834991684) (lf 1122313)) (node (lf 16174686381) (lf 9298140897932261146678) (lf 16174686381) (lf 16174686381)) (node (lf 64327672045637) (lf 141303619682354) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067245805) (lf 107756703236116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7600842271574514024582) (lf 6863008536317934354460) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 94905178124558541550665754) (lf 9372081013107238862932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 7748272096877392019464) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3473695) (lf 909809593067290646) (lf 3473695) (lf 3473695))) (node (node (lf 102814874558611) (lf 9371846796239801221150) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515681) (lf 141296774201358) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 7748515291257270468616) (lf 1810649) (lf 1810649)) (node (lf 3457359) (lf 909811792090808346) (lf 3457359) (lf 3457359))) (node (node (lf 57727649128457) (lf 8043618180232095678508) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980293) (lf 882794047985975322) (lf 13758980293) (lf 13758980293)) (node (lf 66528305913909) (lf 765690009897746446) (lf 66528305913909) (lf 66528305913909)) (node (lf 3416479) (lf 129750291808294) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92919001391241) (lf 6863008534118911098904) (lf 111058593857606) (lf 92919001391241)) (node (lf 134153036562613) (lf 9150512904345811009594) (lf 134153036562613) (lf 134153036562613)) (node (lf 1761367) (lf 1157554859760517188) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 1098971775351734292) (lf 1056889) (lf 1056889))) (node (node (lf 29139004497941) (lf 8043699236229295472668) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107771) (lf 88520216551438) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675162) (lf 675614714251886600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375405) (lf 82471291338774) (lf 3375405) (lf 3375405))) (node (node (lf 51129237069845) (lf 9372026940224896368670) (lf 51129237069845) (lf 51129237069845)) (node (lf 14228750533) (lf 88521021014036) (lf 14228750533) (lf 14228750533)) (node (lf 1621361844068098088) (lf 78068681179150) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375457) (lf 93463186325542) (lf 3375457) (lf 3375457))) (node (node (lf 95669055742090) (lf 8043618181331607306286) (lf 95669055742090) (lf 95669055742090)) (node (lf 43435743043599) (lf 93469293232166) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440148023) (lf 882783600209592334) (lf 66528440148023) (lf 66528440148023)) (node (lf 6862873421732043227152) (lf 8707746001783609655338) (lf 6862873421732043227152) (lf 6862873421732043227152)))) (node (node (node (lf 11476885643) (lf 9372026936926361485336) (lf 11476885643) (lf 11476885643)) (node (lf 12349530262) (lf 9372062984415078187066) (lf 12349530262) (lf 12349530262)) (node (lf 999917878962176150) (lf 1157540566511796298) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3547567) (lf 1062957271447273492) (lf 3547567) (lf 3547567))) (node (node (lf 1252047979033116695) (lf 6420223629252828135454) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341815) (lf 765700456466169864) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 9224065665972369047560) (lf 16980353237) (lf 16980353237)) (node (lf 3440955) (lf 9224281846451064619030) (lf 3440955) (lf 3440955))) (node (node (lf 86441664369572614550798358) (lf 7600896320263237877800) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 99135754527527676485861384) (lf 10805493780) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13429734148749316948012) (lf 7748308128972945932302) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3178861) (lf 137447141163046) (lf 3178861) (lf 3178861))) (node (node (lf 15906250925) (lf 8043618184630142189620) (lf 15906250925) (lf 15906250925)) (node (lf 5436465169) (lf 141303082745894) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955257345633878072) (lf 9224317870850037137422) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 9297861653864642740240) (lf 8707809052178392956970) (lf 9297861653864642740240) (lf 9297861653864642740240)))) (node (node (node (lf 112161730035856) (lf 9371657643955939688476) (lf 112161730035856) (lf 112161730035856)) (node (lf 16711622837) (lf 9372062992111659581512) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 17247944808) (lf 14564368585) (lf 14564368585)) (node (lf 3375385) (lf 115455700910100) (lf 3375385) (lf 3375385))) (node (node (lf 48929945346057) (lf 7896026205547059920926) (lf 48929945346057) (lf 48929945346057)) (node (lf 516145) (lf 1157507577135939598) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 7748398197666958622728) (lf 14967070927) (lf 14967070927)) (node (lf 3293511) (lf 765696603746287642) (lf 3293511) (lf 3293511))) (node (node (lf 270353) (lf 9150548923247225389096) (lf 270353) (lf 270353)) (node (lf 119860593524939) (lf 909815645481811990) (lf 119860593524939) (lf 119860593524939)) (node (lf 16174932143) (lf 9224065669270903930894) (lf 16174932143) (lf 16174932143)) (node (lf 3252619) (lf 945866977925742630) (lf 3252619) (lf 3252619))) (node (node (lf 855780697969082510) (lf 9371846809433940754486) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 185823237144659) (lf 1157554858015686698) (lf 185823237144659) (lf 185823237144659)) (node (lf 13946306040904549089338) (lf 82471291109396) (lf 13946306040904549089338) (lf 13946306040904549089338)) (node (lf 7527109330774125920272) (lf 111055641034802) (lf 7527109330774125920272) (lf 7527109330774125920272))))) (node (node (node (node (lf 4899151881) (lf 7379409281792660979736) (lf 1126007667170000964) (lf 4899151881)) (node (lf 32439284441139) (lf 9372062982216054931510) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311307530437) (lf 141304022384690) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445872513899808129212) (lf 6979633172) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10035389090458612408334) (lf 9371765730346996776988) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 138001528610987) (lf 9372026971011221946454) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003542139083) (lf 693629111150739464) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227943) (lf 82471291240470) (lf 3227943) (lf 3227943))) (node (node (lf 102815008776339) (lf 8043708244528061857822) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105505) (lf 945844441963970574) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 1062924286098456584) (lf 1777873) (lf 1777873)) (node (lf 3277139) (lf 84670314758170) (lf 3277139) (lf 3277139))) (node (node (lf 101166882300040) (lf 7822347323339725979692) (lf 101166882300040) (lf 101166882300040)) (node (lf 130306155323589) (lf 909815645750247450) (lf 130306155323589) (lf 130306155323589)) (node (lf 1675407238955171892) (lf 909805195020877838) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3539325) (lf 882798990016790570) (lf 3539325) (lf 3539325)))) (node (node (node (lf 756688309946753158) (lf 9297978751853001097240) (lf 945866979402203210) (lf 756688309946753158)) (node (lf 65424767508519) (lf 8043744288718243676218) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907539) (lf 1157562556342026308) (lf 65427317907539) (lf 65427317907539)) (node (lf 2105593) (lf 4698030100) (lf 2105593) (lf 2105593))) (node (node (lf 46732801155093) (lf 9298086840443081441308) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 17247830049) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 7748308125674411048968) (lf 8389369947) (lf 8389369947)) (node (lf 3359023) (lf 8707745990788493377558) (lf 3359023) (lf 3359023))) (node (node (lf 14832345243) (lf 8043564134837543878696) (lf 14832345243) (lf 14832345243)) (node (lf 179225630408775) (lf 141298653020180) (lf 179225630408775) (lf 179225630408775)) (node (lf 7315742795) (lf 945833992576466958) (lf 7315742795) (lf 7315742795)) (node (lf 3490145) (lf 1062942977795899430) (lf 3490145) (lf 3490145))) (node (node (lf 59926672416811) (lf 8855337970971087274030) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322848423588720590862) (lf 107762944606246) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13798732086666477617206) (lf 78072305467406) (lf 13798732086666477617206) (lf 13798732086666477617206)) (node (lf 5829873768000938803216) (lf 909820588183830570) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 13758505099) (lf 6641539521041959993372) (lf 13758505099) (lf 13758505099)) (node (lf 8120639543) (lf 8855365006862502707272) (lf 8120639543) (lf 8120639543)) (node (lf 122060220809366) (lf 1157554860163170378) (lf 122060220809366) (lf 122060220809366)) (node (lf 3244303) (lf 115454224416788) (lf 3244303) (lf 3244303))) (node (node (lf 118208171548823) (lf 6862972508620426952734) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 1157532865501102088) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 74771488620552) (lf 16980353181) (lf 16980353181)) (node (lf 3408193) (lf 84665751093274) (lf 3408193) (lf 3408193))) (node (node (lf 105014032031887) (lf 9371783751342576058408) (lf 105014032031887) (lf 105014032031887)) (node (lf 972891882211803272) (lf 1157509776696098838) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132507057627309) (lf 675618017350172686) (lf 132507057627309) (lf 132507057627309)) (node (lf 3285391) (lf 107759119400998) (lf 3285391) (lf 3285391))) (node (node (lf 1433647) (lf 7379535399074901999670) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 141304022384678) (lf 7583965257) (lf 7583965257)) (node (lf 2056315) (lf 9224470993237368012814) (lf 2056315) (lf 2056315)) (node (lf 8855148803294062952464) (lf 9003074050948594499626) (lf 8855148803294062952464) (lf 8855148803294062952464)))) (node (node (node (lf 43433863553039) (lf 6862963500321660567580) (lf 43433863553039) (lf 43433863553039)) (node (lf 33539064487979) (lf 9372062994310682837068) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 141303082827884) (lf 14564270233) (lf 14564270233)) (node (lf 3490073) (lf 137447141605396) (lf 3490073) (lf 3490073))) (node (node (lf 828750302635278472) (lf 9371765731446508404766) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1056825) (lf 1157509776159227918) (lf 1056825) (lf 1056825)) (node (lf 14967038111) (lf 9224137723566407106568) (lf 14967038111) (lf 14967038111)) (node (lf 3490121) (lf 882790193923768346) (lf 3490121) (lf 3490121))) (node (node (lf 1319057) (lf 9371927866530652176424) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 1157554856673509398) (lf 1679437) (lf 1679437)) (node (lf 17114456239) (lf 78070023503886) (lf 17114456239) (lf 17114456239)) (node (lf 3408249) (lf 111058593857574) (lf 3408249) (lf 3408249))) (node (node (lf 7583703087) (lf 7822347328837284118582) (lf 7583703087) (lf 7583703087)) (node (lf 118211795902611) (lf 1125993376136511530) (lf 118211795902611) (lf 118211795902611)) (node (lf 139654890217690) (lf 84665750994964) (lf 139654890217690) (lf 139654890217690)) (node (lf 9150485859658302554128) (lf 7919419442) (lf 9150485859658302554128) (lf 9150485859658302554128)))))) (node (node (node (node (node (lf 9799024774) (lf 9372080975723843518480) (lf 1098989367538040882) (lf 9799024774)) (node (lf 7583703081) (lf 7896161326730020814902) (lf 7583703081) (lf 7583703081)) (node (lf 119860996235410) (lf 17247551538) (lf 119860996235410) (lf 119860996235410)) (node (lf 2072701) (lf 84669374873620) (lf 2072701) (lf 2072701))) (node (node (lf 96216999387271) (lf 6862972507520915324956) (lf 96216999387271) (lf 96216999387271)) (node (lf 67624193450035) (lf 9150666037728258162766) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626206978075) (lf 141304022384758) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293467) (lf 7231817313704694988822) (lf 3293467) (lf 3293467))) (node (node (lf 32437673631771) (lf 8043618172535514284062) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564833) (lf 765700456868823054) (lf 1564833) (lf 1564833)) (node (lf 729169) (lf 74773770420232) (lf 729169) (lf 729169)) (node (lf 3260747) (lf 7453367395972985421850) (lf 3260747) (lf 3260747))) (node (node (lf 30239724216359) (lf 9372062974519473537064) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285802504266) (lf 88521021112346) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13577380161131920359472) (lf 78073244729358) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539321) (lf 115456640434214) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740205152083657228297) (lf 6715371531134182948888) (lf 945863680867319876) (lf 9740205152083657228297)) (node (lf 1482805) (lf 8855337977568157040698) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 909834887673495620) (lf 134705007206597) (lf 134705007206597)) (node (lf 14093889002893308837950) (lf 93461844148244) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 97316511015049) (lf 8043618171436002656284) (lf 97316511015049) (lf 97316511015049)) (node (lf 1126004373065261210) (lf 9298276025712291807322) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003676356811) (lf 909801896485748744) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522857) (lf 8707628897198181531670) (lf 3522857) (lf 3522857))) (node (node (lf 8043492070650799079562) (lf 8043744273325080887326) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5704851525) (lf 1157554856136638478) (lf 5704851525) (lf 5704851525)) (node (lf 9445732885817342951584) (lf 909801899438981128) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424597) (lf 9002920919765170602010) (lf 3424597) (lf 3424597))) (node (node (lf 1342104577880981547) (lf 9372026947921477763116) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 15906480325) (lf 141297579786266) (lf 15906480325) (lf 15906480325)) (node (lf 138555110105300) (lf 78073244827662) (lf 138555110105300) (lf 138555110105300)) (node (lf 3473791) (lf 1098971775351799850) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1171595) (lf 7896134288639582126104) (lf 1062960570653573194) (lf 1171595)) (node (lf 65424633258007) (lf 9150566947541339553850) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907527) (lf 17247830086) (lf 65427317907527) (lf 65427317907527)) (node (lf 3285391) (lf 134148203626516) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 9371909845535072895004) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 88519813005320) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 693629112761401352) (lf 6241755165) (lf 6241755165)) (node (lf 3277107) (lf 945838390623387670) (lf 3277107) (lf 3277107))) (node (node (lf 34636696870935) (lf 6863008542915004121128) (lf 34636696870935) (lf 34636696870935)) (node (lf 57729259987013) (lf 111061479538708) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 5682272792713718054926) (lf 1941613) (lf 1941613)) (node (lf 3228003) (lf 4698030118) (lf 3228003) (lf 3228003))) (node (node (lf 1351139265865973805) (lf 9150548926545760272430) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 122609439694991) (lf 111061479538726) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528440393817) (lf 7748542316153569624078) (lf 66528440393817) (lf 66528440393817)) (node (lf 7526974222785304559632) (lf 1125993373518839850) (lf 7526974222785304559632) (lf 7526974222785304559632)))) (node (node (node (lf 13758603409) (lf 7600770212876601507868) (lf 13758603409) (lf 13758603409)) (node (lf 8120639513) (lf 9150548940839411433544) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 141301337882706) (lf 5973385241) (lf 5973385241)) (node (lf 3457297) (lf 137447141326868) (lf 3457297) (lf 3457297))) (node (node (lf 6715326495144419672198) (lf 6715425577628246376478) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325111) (lf 88519813693448) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 1098953083654029320) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 84669374971930) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104918) (lf 9371846801737359360040) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 58829979623499) (lf 765700457405693974) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554371571884) (lf 7231817309306648477710) (lf 138554371571884) (lf 138554371571884)) (node (lf 3482023) (lf 111055641034790) (lf 3482023) (lf 3482023))) (node (node (lf 11142112670088899674126) (lf 9150422830154240180278) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 14027432137) (lf 141298653249578) (lf 14027432137) (lf 14027432137)) (node (lf 68727732002875) (lf 882787994900283412) (lf 68727732002875) (lf 68727732002875)) (node (lf 8043555114444149587984) (lf 909834881834975282) (lf 8043555114444149587984) (lf 8043555114444149587984))))) (node (node (node (node (lf 9597689991) (lf 7600761203478323494936) (lf 1062964968028782642) (lf 9597689991)) (node (lf 11879702673) (lf 9150548930943806783542) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158341) (lf 10805379122) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672658288700) (lf 1125984577425457172) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7600842263877932630150) (lf 6862999529118679597084) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67623924949035) (lf 9298122900026426048596) (lf 67623924949035) (lf 67623924949035)) (node (lf 50033349713947) (lf 7231763262812585050120) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473693) (lf 82466727837718) (lf 3473693) (lf 3473693))) (node (node (lf 1270064576834273307) (lf 9371783745845017919518) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1548449) (lf 882794047180668942) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 1125974681821003784) (lf 1827025) (lf 1827025)) (node (lf 3457357) (lf 9002893898167406329882) (lf 3457357) (lf 3457357))) (node (node (lf 1384489) (lf 9371765739143089799212) (lf 1384489) (lf 1384489)) (node (lf 14027432139) (lf 1157518573057687578) (lf 14027432139) (lf 14027432139)) (node (lf 2007157) (lf 7453250295785603809294) (lf 2007157) (lf 2007157)) (node (lf 3277179) (lf 7919697958) (lf 3277179) (lf 3277179)))) (node (node (node (lf 92919001325703) (lf 7895990173451506008088) (lf 1062957272118689860) (lf 92919001325703)) (node (lf 11363716799950966136852) (lf 9298077849736501100602) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1098997070630109380) (lf 945863682545041476) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105473) (lf 945849385739436052) (lf 2105473) (lf 2105473))) (node (node (lf 14161240211) (lf 9371783744745506291740) (lf 14161240211) (lf 14161240211)) (node (lf 4094124085) (lf 9372063014101892137072) (lf 4094124085) (lf 4094124085)) (node (lf 138003407790235) (lf 1125974681820758024) (lf 138003407790235) (lf 138003407790235)) (node (lf 3260715) (lf 909809593067388950) (lf 3260715) (lf 3260715))) (node (node (lf 8043618172539877081226) (lf 9298140884738121613342) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 116561924391109) (lf 141296774594574) (lf 116561924391109) (lf 116561924391109)) (node (lf 62129453998121) (lf 693632409685622798) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359067) (lf 9224434971037418749978) (lf 3359067) (lf 3359067))) (node (node (lf 1342130966965370923) (lf 9150404811357684154414) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 44535523139655) (lf 141297579900954) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982617780) (lf 7748515294555805351950) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 6346364587667236257808) (lf 7453367404769078444074) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 10403045515) (lf 8043744270026546003992) (lf 1126029657402949740) (lf 10403045515)) (node (lf 104465954168982) (lf 9298239979323086733370) (lf 104465954168982) (lf 104465954168982)) (node (lf 103367511432038939215151126) (lf 137449758998598) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 909834881834975252) (lf 3449251) (lf 3449251))) (node (node (lf 47832447049751) (lf 9371927859933582409756) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 1157509775756574728) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 7748326140072920563720) (lf 16980353243) (lf 16980353243)) (node (lf 3424565) (lf 1125982378402562070) (lf 3424565) (lf 3424565))) (node (node (lf 34636696838159) (lf 9150404808059149271080) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259986953) (lf 129753177489428) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 7231799294908138962958) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178857) (lf 129749620244518) (lf 3178857) (lf 3178857))) (node (node (lf 15906218155) (lf 9372062977818008420398) (lf 15906218155) (lf 15906218155)) (node (lf 5436465229) (lf 6979633185) (lf 5436465229) (lf 5436465229)) (node (lf 113643749955258445950943288) (lf 9224281842053018107918) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 8043483056850111528976) (lf 9002920928561263624234) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 112160656195722) (lf 8855148809891132719132) (lf 112160656195722) (lf 112160656195722)) (node (lf 16711622839) (lf 9298239987019668127816) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 1157562557281550418) (lf 14564384969) (lf 14564384969)) (node (lf 3277079) (lf 1098989367538040852) (lf 3277079) (lf 3277079))) (node (node (lf 7896026205551422750854) (lf 6863008537417445982238) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 141296371941384) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 7231889363602151653384) (lf 6375989279) (lf 6375989279)) (node (lf 3211591) (lf 1125984577425555482) (lf 3211591) (lf 3211591))) (node (node (lf 270367) (lf 9298086847040151207976) (lf 270367) (lf 270367)) (node (lf 1486246157188956235) (lf 882794047717539862) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1974447) (lf 693632414920163342) (lf 1974447) (lf 1974447)) (node (lf 3277173) (lf 134148203790374) (lf 3277173) (lf 3277173))) (node (node (lf 12819226795) (lf 7896107283534492270646) (lf 12819226795) (lf 12819226795)) (node (lf 16174948497) (lf 93469293740074) (lf 16174948497) (lf 16174948497)) (node (lf 69827243499579) (lf 82470351585300) (lf 69827243499579) (lf 69827243499579)) (node (lf 7896026197850478526480) (lf 1098986069003108402) (lf 7896026197850478526480) (lf 7896026197850478526480))))) (node (node (node (node (lf 1677860873) (lf 6420178589958019465240) (lf 945863679390826564) (lf 1677860873)) (node (lf 11879653521) (lf 9150666024534118629430) (lf 11879653521) (lf 11879653521)) (node (lf 64327135043605) (lf 10805493810) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067245757) (lf 4697931796) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1187857) (lf 7600878299267658596380) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 9298140915524447191126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 639585921796259848) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490079) (lf 945838390623125526) (lf 3490079) (lf 3490079))) (node (node (lf 120407060603027) (lf 8043699237328807100446) (lf 120407060603027) (lf 120407060603027)) (node (lf 2105529) (lf 909815644944941070) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 882780301674709000) (lf 1810641) (lf 1810641)) (node (lf 3162451) (lf 945840589646643226) (lf 3162451) (lf 3162451))) (node (node (lf 10920940896786848227336) (lf 7527172396562072010796) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 130306960629963) (lf 1157532866709061658) (lf 130306960629963) (lf 130306960629963)) (node (lf 1675407239156768852) (lf 9224137726864941989902) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3441021) (lf 1126029657402867750) (lf 3441021) (lf 3441021)))) (node (node (node (lf 110511187435657) (lf 7379517368183718068248) (lf 1126010965704917062) (lf 110511187435657)) (node (lf 1499191) (lf 9298086856935755857978) (lf 1499191) (lf 1499191)) (node (lf 65426915254355) (lf 1157559257807093828) (lf 65426915254355) (lf 65426915254355)) (node (lf 1056881) (lf 93466407550996) (lf 1056881) (lf 1056881))) (node (node (lf 46731190542357) (lf 9371864809538799108124) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074909) (lf 10805583892) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029609626) (lf 7231799291609604079624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391789) (lf 882787995034877974) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663781805736280084) (lf 9298275992726942973982) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 10804838420) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621357445551554600) (lf 882783596853755918) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408225) (lf 909820588183601190) (lf 3408225) (lf 3408225))) (node (node (lf 102266125508746) (lf 8855274920576303972398) (lf 102266125508746) (lf 102266125508746)) (node (lf 52232104534031) (lf 141298653020198) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826975031351) (lf 9224254820455253835790) (lf 69826975031351) (lf 69826975031351)) (node (lf 7526956208386795044880) (lf 9002893906963499352106) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 13624369291) (lf 9372080980121890029592) (lf 13624369291) (lf 13624369291)) (node (lf 104465954168982) (lf 9372080998813587701818) (lf 104465954168982) (lf 104465954168982)) (node (lf 999917878962176150) (lf 111061479784522) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3383707) (lf 107760058925076) (lf 3383707) (lf 3383707))) (node (node (lf 87421443301523) (lf 8043537107742221467678) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228341807) (lf 88519813251080) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 765686706262556680) (lf 14832803997) (lf 14832803997)) (node (lf 3506491) (lf 9002956946363166375958) (lf 3506491) (lf 3506491))) (node (node (lf 86441664369572614550798350) (lf 8043618178033072422952) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 114912455598217) (lf 17247944724) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788191944845393964) (lf 675618016410648590) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3244397) (lf 107756837699622) (lf 3244397) (lf 3244397))) (node (node (lf 1548461) (lf 9371864822732938641460) (lf 1548461) (lf 1548461)) (node (lf 5436448841) (lf 141303619682342) (lf 5436448841) (lf 5436448841)) (node (lf 136905641107641) (lf 78073245270030) (lf 136905641107641) (lf 136905641107641)) (node (lf 6862900443329807499280) (lf 9002956957358282653738) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 1171471) (lf 6862945485923151052828) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 9372081006510169096264) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 141304022384744) (lf 16711885013) (lf 16711885013)) (node (lf 3408153) (lf 1062964968028782612) (lf 3408153) (lf 3408153))) (node (node (lf 84628054252200188107210772) (lf 8043600158137004769310) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 499769) (lf 693632410155433998) (lf 499769) (lf 499769)) (node (lf 14967070879) (lf 8707628889501600137224) (lf 14967070879) (lf 14967070879)) (node (lf 3342663) (lf 7453250302382673575962) (lf 3342663) (lf 3342663))) (node (node (lf 1319071) (lf 9298122875837170237480) (lf 1319071) (lf 1319071)) (node (lf 113263389532298) (lf 1157540563022135318) (lf 113263389532298) (lf 113263389532298)) (node (lf 2089167) (lf 765690004797440014) (lf 2089167) (lf 2089167)) (node (lf 3277175) (lf 111057654333478) (lf 3277175) (lf 3277175))) (node (node (lf 1450033) (lf 7896125297933001785398) (lf 1450033) (lf 1450033)) (node (lf 185823505580115) (lf 1157559256062263338) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204713140443) (lf 1125982378402168852) (lf 140204713140443) (lf 140204713140443)) (node (lf 8043618164838932889616) (lf 115454224416818) (lf 8043618164838932889616) (lf 8043618164838932889616))))) (node (node (node (node (lf 22541666230281) (lf 7600770210677578252312) (lf 8707773037675025088580) (lf 22541666230281)) (node (lf 1378133375436881971) (lf 9372080996614564446262) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134704738771155) (lf 107756837699617) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445872510601273245884) (lf 129749620146196) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 82209907429036952849072136) (lf 7379535384781250838556) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001528610971) (lf 9298276023513268551766) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139035) (lf 74769340989448) (lf 138003542139035) (lf 138003542139035)) (node (lf 3260711) (lf 765694403380854806) (lf 3260711) (lf 3260711))) (node (node (lf 120407194820755) (lf 8855364983772758523934) (lf 120407194820755) (lf 120407194820755)) (node (lf 9445588753034933305504) (lf 945833995731091470) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 1098953083654291464) (lf 2105561) (lf 2105561)) (node (lf 3293523) (lf 1125984577425817626) (lf 3293523) (lf 3293523))) (node (node (lf 1400875) (lf 9150512896649229615148) (lf 1400875) (lf 1400875)) (node (lf 14027432133) (lf 1157536165243994138) (lf 14027432133) (lf 14027432133)) (node (lf 139104933028053) (lf 945833992576712718) (lf 139104933028053) (lf 139104933028053)) (node (lf 3359103) (lf 93463186391082) (lf 3359103) (lf 3359103)))) (node (node (node (lf 900803498022609030) (lf 9371765728147973521432) (lf 8707809069770579001418) (lf 900803498022609030)) (node (lf 34638307680295) (lf 9150548933142830039098) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470487) (lf 111061479538758) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105585) (lf 111055640870932) (lf 2105585) (lf 2105585))) (node (node (lf 3557007381) (lf 9371873816738053865500) (lf 3557007381) (lf 3557007381)) (node (lf 8389107741) (lf 141303082745889) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 675614718815289352) (lf 6241869853) (lf 6241869853)) (node (lf 3506479) (lf 9002893895968383074326) (lf 3506479) (lf 3506479))) (node (node (lf 121508719730843) (lf 8855220874082240544808) (lf 121508719730843) (lf 121508719730843)) (node (lf 179226167279687) (lf 10804936724) (lf 179226167279687) (lf 179226167279687)) (node (lf 7315742763) (lf 1062927584632930318) (lf 7315742763) (lf 7315742763)) (node (lf 3514795) (lf 1098971775351734310) (lf 3514795) (lf 3514795))) (node (node (lf 59927477723179) (lf 9150485876150976970798) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027448523) (lf 4697931809) (lf 14027448523) (lf 14027448523)) (node (lf 1684412239320891446) (lf 1062927584633339918) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 6346382602065745772560) (lf 945849385739665450) (lf 6346382602065745772560) (lf 6346382602065745772560)))) (node (node (node (lf 11611119755) (lf 6715326497336932417564) (lf 11611119755) (lf 11611119755)) (node (lf 3825639449) (lf 9150512912042392404040) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 1157559258209747018) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 6979895316) (lf 3293455) (lf 3293455))) (node (node (lf 118209782161559) (lf 7600842271570151194654) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341879) (lf 141296371548168) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 909801896485896200) (lf 6376087639) (lf 6376087639)) (node (lf 3440961) (lf 882790193923670042) (lf 3440961) (lf 3440961))) (node (node (lf 122606218076303) (lf 7600959370658021179432) (lf 122606218076303) (lf 122606218076303)) (node (lf 118761216090248) (lf 82465922490390) (lf 118761216090248) (lf 118761216090248)) (node (lf 139104127393965) (lf 9224047654872394416142) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375473) (lf 1062957271447273510) (lf 3375473) (lf 3375473))) (node (node (lf 26941189349415) (lf 7822257256844736544822) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436416017) (lf 93469293297706) (lf 5436416017) (lf 5436416017)) (node (lf 69827377979499) (lf 693636807732150292) (lf 69827377979499) (lf 69827377979499)) (node (lf 9297870661063897497616) (lf 1062942978467528746) (lf 9297870661063897497616) (lf 9297870661063897497616)))) (node (node (node (lf 43433863667727) (lf 7600833263271384809500) (lf 43433863667727) (lf 43433863667727)) (node (lf 33539064487963) (lf 9372081008709192351820) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711884953) (lf 1157562559026380908) (lf 16711884953) (lf 16711884953)) (node (lf 3522841) (lf 129750291808276) (lf 3522841) (lf 3522841))) (node (node (lf 972878685320454294) (lf 7379535385880762466334) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 96718788214909369626001440) (lf 78067875979278) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14966972575) (lf 882780298319118344) (lf 14966972575) (lf 14966972575)) (node (lf 3539273) (lf 84667093368858) (lf 3539273) (lf 3539273))) (node (node (lf 12148121769) (lf 9150666016837537234984) (lf 12148121769) (lf 12148121769)) (node (lf 59928820162635) (lf 1157559254720086038) (lf 59928820162635) (lf 59928820162635)) (node (lf 139654084542638) (lf 945833992576614414) (lf 139654084542638) (lf 139654084542638)) (node (lf 3424633) (lf 1126010965704917030) (lf 3424633) (lf 3424633))) (node (node (lf 3288703017) (lf 7896134305132256542774) (lf 3288703017) (lf 3288703017)) (node (lf 120410819158163) (lf 1157562554597195818) (lf 120410819158163) (lf 120410819158163)) (node (lf 139654890217658) (lf 882790193923571732) (lf 139654890217658) (lf 139654890217658)) (node (lf 8043699229632225706000) (lf 137447141326898) (lf 8043699229632225706000) (lf 8043699229632225706000)))))))
set_option maxRecDepth 524288 in
private def p28034 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4176294905d035544e60f28188a26f0f941e6513583ae0c7a893d12705fd04f609e8526a2671114123883aa2630124036512f851e089285bc6550e8119b685b866ca25b193c3bf512b8f2a1ada392c7950e491cf6329873d0a1144a615e84c50a9e071c1c486bb0e231cfc38851278db644963d0879ea2471e2c33651218f2a1b3288fc22f05fe1b343ca86dca23b11ec2ed46838eea1a0a88dc2911f3944661f880b0a20705ec881851f063d445e09d822f0d1a1b3e3c086ce81fb05ec07e5115876a0cf2889cb3716720c7a5efcbe117be0c7a5dbcbb5176e0c7a872d0e50cd94446342910f8eba1aba886c5450355442e2a2853d1c652cf659d8b3d063d44262a281aca20f15141b6908ba11606b2882c53f0359440e0bd8100a203438438d50ffa0a61c0a87ec44321d20cfa32ec7750cb910fe31884e90c4d10e621f84390a111b4e3d086d2a1f718c42768626a1f31e5434550f78c6e161c17f87650ece1b82320c6410e0143d63ba878ca1e7142439787a10e69421602581cd00d91cae3d0872a8e271e8438947558f121d524acc1e5210a06aa320c6410eaa155a337d0bd031117c63a285288bdb1d74337411f8a32144418e8309023e12d405681668bcf124487645e58c7618e42f285e70bda17c455549538c7e18f44ad89530a5625622f2c63b0c7243cc52585e514ad43ce2f585df14912a7e54f833ca1df1ccc37a464b8d460fe43258720a1c707940d750b1801e0232857c5b50a620cfa856c63f0c760dc41b5853d06fa15845fa4c83800e003c0ce4c398286044252cc63f0c7a2962359c64b0d65300e2a28371211606ba5abd07d06792a6e32586a2933f1a8c1a087058c961bda340c6ef0681196e3c5865a8c870c2431f863b0c720c444cf87050afe07742fe85ff090209ec15181b103e2158c54d8b5d048a2ebc5978c7d173631842548c6d21aa062434d86430d021b0c38c810f04460fdc0618b5697370ed48714b5da15e063254dc4811536313462484a9048a310429e909a8e0b18ec31c87050bf92bbe111822703092b6686a8188959f062454fc6f50e661a82382c3ad133e0c2418b825109021c14254837315362a7c6368acf0c861bbc19e8c7506860d1c1988c38959f18f431d871907ee102c19a8c39081e169c6414a9f8c7618e41228acf0c861b0c54f8224959f1a6c377818b06820cf422089a318cd2a6e6228c4d17362a6c31d8639153f09ec2ff4a9ba14e1b1436486450c921a0c38f810f07ee03045a2470589020eb44cf8309062e094431f863b0c72148c28883110bfe09ec15183cd00a22a6c6268c41214e1b14322870506d60dc41be853d0ac2312254dc5190a2212cc54d8baf174e091454f8341067a112c1a78b5d21e62b3a54fd0ad0ddd2a6e240863f0c762a6c6308c75153e0cf437786430e060dac1b8837d0a7a158463e4a9f86860d1c1a78c3915de003c85883329537429c12286c30d8a190c322869b0dde1a0c0c58341067a10d422589a316f202b40098111028603ba4d1c63f0c7a14bc2988a16933f18ec31c85190a220c441848c190bfa17fc24082a3133e268c2598a9f1821268e1d68481095243bc606499f86220c2431d8639133e17fc15185fd090218f42d38c190c7e147c288857f03ba06c40f88c071822158c58689a309523034229844107f21c64321869b0dde062419f8a598a5e14c454d49a39826304460385230a3e146428884b31816108c1da8c0306b60eac1a3838114b1267e60c863f0c7a18ec31c8311061230544d18c0d0bfa17fc24084a90546302c6038c110b8a2a7c2bf81b103e2158c5868c13076a42844cf854d150d2a7e6038c0b0a4614441d683cd00a22a7c38186430dde0cf41a0834f08962b645b690f3801e43c60568006953f18fc31d836b06e20df429e85611825268e60a8c190c7618e44d185fd090243c24d1c3f1183218fc31e863b0c72147c2888311061215fc2ff8c0708a6304415181b1088217142b18a9b13462a7c2a58c12a1e30eb4877cc0721db1104875c34121d30fe4873c6ef21cb1e2c38c50e38a7a4232870c7750e09437e605848f172543762168a08a1b7103c86250d9872a0cd286bc317062208d285fc63f0c7642fa86ac18f0301434e12290d1888242ea867c35f219b004400350cb8b261644864c22321720fda863c7330e3d430e8618528a18b14a41fb90c38e9243063ae871ca17f073c2b150bd8a521a6c3c58744a1770fe411290b98e3e1ccc36450b78f161b0a85ac245213714a484d8224a167423c2b050b187fe001a857c69b215b190c3618224a157088436186430d36062a854c2431705429e1228224a14b1d2429450a3a13614a2850c53d210d416e82d8704a13f08a484ec5290446426e3a490998eba1b1a84bc02d0151425682f81aca127028c0079091808e023a847c37d210d273e2db89ce951716d4545508da1020dc2845c6b121131ccc3845087a1020dba842c6ab0c861a6c0c4508381460d7a840d0630e0941fe1a0907da0d21c0a83dc7890dd141e602380a3011d41de125818aa0eb004c0035073808e41c60078006a0df011c003506d8a520d04835c74520d31e2c37750678a5241740d750658eea1ab2831c64520c31d1c294505f8a524176356905b8eea1d1a82cc0a3007d415e0c690558d56414e3c5869aa0a30f74103852f0b0d) (q (ReplayFast.packedGroup 6 0xaf40e341518c7218fc50c863d143a04544fa852b085218ec50f91730c7218f450e8323107e099c0b9811513ea11a431f8a1907ba1d8c0358069113a1fcc10491710cc61994333864d0c9e194434586790dc21cec0a880f88ec718e4191883f022a27d40108c84864718e431f8a190c76287c3b1842922de31e42a489fb12a20c8c28f8519063a0c5c21680ff22ce02b48c049518c7218fc50c863d143a04544fa852b085218ec50f898f0a9631c23b1c58f0c7218fc50c863d143a04544fa852b08d210a431d8a1f18e2152c2a4898f13f601a403587f3113a25443b1459181564332191c115066618e450484290c7218ec50f863f143204544fa832313f618f450e852b18e2152c4c7806900d61fcc44e859112a309941308bf712a10c8e2a48323186923f619684328ec718ec31c8a1f057e132431f8a1907c208240ba863d143a18bc18e87628b2318ec31c8a1f057e132431f8a1907c208240ba863d143a18bc18e859108ca1d8e2ea877d0efe1934327868b0cca1ce409c809d0a1204140a5807722a223f208ac115002a16be291851f06bd045621486390c7a287431f8a190c76287c291851f0ec614b44a8811515d60d842a58549131e27ec0bf832d13a616bc2c98aec822b18e431f8a190c7a28743b1852d12a218ec50f862f22f200ec01c883f0fe605cc1f0811513f6152405086690ca61da42c241158c7218fc50c863d143a1d8c296895100721fcc01d883f006645f48bc86390c7e28641f0863d143a11ac0b984290c76287c3178519063a0c4405086630cca199c326864f0ca21a2c35b87930cf21b8439d80f902a2227403580610282263c00380af022a152c15e81c318d6304c4f5828f0c190546063863b0c72287c3178511063a0c2426482bf0a1204e417f8151020a059c47e4763885218e431e8a1d0c7e286431d8a1f0a46147c28c831d062e45ec2a58549131e27ec8b5917f22ea0eac026806900d61fcc44e81750412132415f91710cc6193434581390ec610ac230846b142620fc1fe9177219a03fa8b5c6390c7a287428f831d062e099c8be916aa303018c003517f95d218e431e8a1d1412119431d8a1f0b2218bc2ea877f0c9e199431f8a1922f615244fd854b131e45e48b8c0690fe605d48b8517d84ca099c4a8803b107d45ee2148c70a2f3081c104895100721fca8bbc51f063a0c5c0815175885218e431f8a190c76287c196917393f615246384763820a18e431e8a1d0c7e286431d8a1f0c5e147c28c831d062210cc0a0858f113a17543b1877f0a961524327898f13f6199403487f3041245c61f080a0a1bb08241f08588a17f0ae43094c6b8c7218f450e863b143e147c28c858f0b2243723b1c2bf09921754309877d0a0f1e543c94429a2de18e431f8a1918d62544103863d143a099421485470c5e147c18e8317217e1754283846b0b1220fc3b181030c9e00543528196a2df18ec31c863d143a287c18b83110b1e164c11a89d2a2d7040c41f50bf8c7218fc50c82070c7615842b184290a8e18bc3bf864f0ec616241f08c8580d21fca375c7330dd531ae31c863f0c76158c8b784290c7a287450f8c730b262fde0bf89d2885318e431e8a1d0c7e286431d852d12a210a48b7856293630cb41ad44298c7218fc50c863d143a14b44a8831b062e067431c863d143a18ec50f863f143214b44a8856302fe274c2c984290a5627d401990bf17ae26c48b48bf713d510a631f863b190a158c2b083a70c7218fc50c863d143a14b44a8817f085130de32a867e885318e431e8a1d0c76287c4e9859318d6147c28c8429186e28242088b52990b18fc31d856322d632128b7c63d0c7605fc2d44c858a3e146421586390c7a287431f8a190a5a254431d8c84a2d718fc31d85610ac618e450c863d143a14ac4fa852d12a20cb4642c17f0b5d2fde6428bf7051e3052374c5290dd21e243a151678a3e0c7418b80ff0022040a4d8cbd722b226c4057800693632f5c31c831b061201540278bf7165607d40f289b0a2b30c441848643054d29e631f863d14f215245515103809e04ba322d15718ba45648818c690c8a18ec31c8481091a17f463f4645a2b2440c634916b22ce45bc322871aa2df0fe46345167a2b22fd42a286ad035e09ec8b6916718fd45b631d86390bfd45ae63e84411891459e2a286ad22cd459685e818ca20718fc31d863906360c242b0857f18fa07d46249103008e459400380ad16f945a631d86390bfa12b4321510398922f5418d831706220c24009800f010e2df457591030a3e144418b83090896092c22d8257107606343f780210e0b1a8c382833ea2cf06bc1478c12a2cb2fd41da8b2717aa011c00380af18262eac146916384862d728b0c1ab22bb1ab4322874722b9457e057804f000d45762a28528a2b706ec82e5159a2ae18fc31c8c5d0afe07c462483b5164d455e31f863b0ac122168ab82b5056222128abc87d057a22b28aac63508c2137c284515387ce44fa8a8c3090a2205a208cc119022a001a8a7c04900e14536164914b82f205028a4c2c902f2045c0a051478f3e1e843c8514580fa01ec40b513f865a0d72095c6ef067d04a60958005025144de1f284f5227e44dc29383730b1b11d419a43eb8c7e0fac2c651438a22144c18f51418c7e163289fc4cb099a0cd289ec81f00f220b289dc6dd05fd) (ReplayFast.packedGroup 6 0x29442f48aa48137022431c863f01b22154288831d062e0c2403b816b0cae24d204cc63f0c720c6c184807703ca07d44e6408996ca18fc31c831b0612022457a809903ea194c5b440998c7218f431f8aaf01b22154133846b02e6026400a80f90cf2193c39c86770c9a1adc345851106120c74044816b126a2bd45b98b6516f2067c31c863d0c7e2abc06c885508d605cc31d8ab10c5e07344d382bd0382071410081910c8e20144c180650072019c53888d10696132409c814b0a11026606c824c81132d945b980d9011207741268077010e18e431e863f155e036442a826708d605cc00a80a301f2201401e803f0cf2063c1a1864f03121994350809b0c920f5437a833c811318e431f80d9139a093403b86390c7a18fc55780d910aa099c2358173002a028c07c88050cf207ec32786650131021e31c863f01b2215406f86cd010e02242bf46cd8c7218f431f8aaf0a46144418e831b062e0c240548011005a00ac0b58967126a195c5bc465383ca273206fc6390c7e201432986cd006629c41ef8511001e0c2418e801102d624d400a80d910aa0c6c36881f5139a01e406f8af48da318e431f80d910aa05cc31d8ab1033e07344d382bd0402070405086b70f2a198a366c65306360c5c0ce465381b2194c2d788448ca718e431f88051306081406c8855003e18f4557826708d605cc288831d062e0c240078011008a05ac49a865301421994327867901f2195e06489fa8ca718e431f85230a3e14441ed83d500ca2a241e6839506b511860b980fb0142097633c87810cc90936291851f06360c5c0ce835f1089037e31f86390a3e144418b830908b6095c54e80cd0229036e329872881b3459c52d80df018e18fc31c863b156218f4557862f01ae29ec06d80d9015a02ac49a88d1153a045423085b504ba0b745d78c6d1832042408390cb14a217448ac8787049a195436840df94b6031c31f8639063a0c4418480070096011c024804d0d9a4544468893514fa2b7408a80df153a13ac55f863b0c7218fc55882bf099205c43178311061204e434486910cae194c349879b02aa183c16c85dd0552294256ec63b0c7218fc55882bf099205c431785190a220b7456e81390d121a4432b86530d261e6c0aa860f09ca177425b8aa495bb18e431f831106122afe08382a314a129f631c863f0c762ac431e8aaf062e0c442c78593046a276253dc519063a0c4452d80ab02811b3628c831d06221b3252dc31d062e147c07f4a318e7e19f250ec2dd05fd25a615f813a916f164c85f47f3916e1fcc612834f186110a660a8bd7062e0c245bf824f0851259e31f863912ce14ac4b449678c7e18e44b38a70829f14b40a74a1993ea1cd2509c5090cf21e0439c46518ca2199a504c6550e6127d63d0869293af1bbc19e495181f6254409d49d38d861dce3c5877293370fd485c8220916f1fcc1a888b692333124634844118f9191e31f863b0c72191c48c8ab092d314c44c149678a5a259a48cc54d1351191e31f86390c8d22de1a48c46908b18fc31e8639155e21544c18a710a6200945744803983242a45ed46478a92153c4d344298486045219cc6550cd5053e00f8ae880cb01940a7818086470ce4101d06b0a51053e0a78203039a089c31e863914fa18fc53d806512d214b48ab863b14fe0c441848bf118e2304429f85a708160c8c2ff85fd0c8e0a8c2568c66864730445f8863906220c2463b82a5051e28c2101d0d7029f060c032c6390c7a29f431d8a7f0c7e29ec317806514b60f74295814f133605fc4eb859318e618f431d85a8829f080c2a5842880cb18e431d8a7f0c7e29ec03280150072200c0ba820907c20284331864d0d6e053c4eb817f1336152c191414f8c72019401d88450072200c31e8a7d0c7629fc2c9814e80cb18e431e8a7d0c7629fc18b831100ca163c2c9823513ad224e00980a88457148c18e831b00ea01cc02380a880cb18f431c8a7d0c7629fc291851f063a0c6c18b822b100602a40238065116e01cc26482bf02fe275c13086b5016a224a35ac171222d0196291831b063a02a403b91570c7218ec53f863f14f618bc28f8519062e0c44032899b0406152c15e8abf15d6071c35a86b90cae1944349879902062d440a08613108a03cc082850116fa054c0ad89188457146418e8311012e08ac0bf807500e21b360248140845718e428f831d062e275c449814f8c7a18e453e82610c7629fc15c8519063a0c5c1888309029e02d445b8141009227d432686cd0456274c08c8007146202ac10e89fb84a604524fac63d0c7229f4130863b14fe0ae431f8a7b041205d431786dd05fe274c08c80071462044c16c8918829f18f431c8a7d08d6098431d8a7f057218fc53d83e1041205d43178511063a0c2411786cd0c9a198c33b86dd013a03dc17f8077018e053c0b5891893d708bc890867693a70c6c18b803303391d2631d8639048a321c2ff87438542190a38ec7430a51191e31d86390a521d2432386c70e3a088c1fb827b0bd217fc63b498f8a52416c1b649518d161e5433b489d8ca21d92449c10310891fce56f8add068e2ba237dc5d506aa1e0c3b386fa8ec7076c2b14761817a02dc44945898056001a0a8c31b062e320a08ac6390c7e286408a89f507ba18f450e852b0c76287c0a8898f0a9618bc10184298b121d8432686b70647))) (q (q (ReplayFast.packedGroup 6 0xc8420b8668806318ec31c863d156618bc1338a7708d2005401880c702e603e433e873f0f0a174c04383dd0cfe1b9c37f83530e820c74291851106122c940a78509082a0ee42238939151a2a840718169079a015c8664415964a18ec31c85230a3e144427784eb09ca052c5468aa115562e9c1e684ab08a5053e043863b0c7229dc1ee80150c7a2acc23480c702e6099c07c867f0dce1bfc1aa83210c5e19f439f87850baa00dc28f8519082a19a2018c63b0c720c74288830902d624e452d8857029e2de2014c63b0c7218f455980870c5e0c7428f8511061200c453b83dd0a5611a4245801102d624e46238b79029e215c014802f100e262410482650b0e1d943b387830b9e174a0a7c63b0c72147c288814e8cd310cc54a45cf8896016a245c0870c7618e431e8ab3006229dc29585230a222c94623848b18b20f341da8a8c891718e431d803114ee1fcc224c395066100c6291851f06be021c31c863b05f6201c1f0820902ea18f4559862f063a147c2888309002a0044019803102d6262442b89390a5a099423585870eca1d9c33d814f01f110e639f866885f70c74291831b212d08ae10483e10139053e065805b88b62a8201bc05b0622146418e80370282012431d8639000e02bc04480ab0cf224e202dc31d0c7618e431e8ab3010e144418b830922ce215c02d8011001e05ac49c814f14ee14ac1158b78829f016c008863b0c7218f455980870a46147c288835b006606444c484550a5a1a2a02dc6390c760bea01bc4390c7618e431e8ab300b6459c42b826700060004469858f010e18bc18e851106120054008800f02d624e401b8a770a561b345a68b79164a0c8405b80cb028a053c54a8aa1174e0fec09340378a46147c01b835a887318e431d805b05f7148c28f82fb070b0d7c53b42fb8c7218ec8b3885705f60c8431e8ab304ce163c043862f063a148c18d852b0d9a2d3401080f3100e224c5bc42fb8c7618e4291851f06c21fcc53b422b8192095c50f405b80b6148c28f835b0c7218ec02d863d1566021c53b852b169a0034618414f8c7618e428f851908561a4454a405b8c7218ec35b89db11a605c42c7863d1566021c31783210322016c53b83dd0a5611a40a780150d9a0d5417d826504ce1be44c488570f0200d433280a1100d053e043863b0c7218f4559852b18ce2d3418e85230a3e1464288831b062e040c5748857004a00840798989100e2de40bf80a9045641bc1ca80ab18b212cc5d3848f1555016e0c883210c7218ec35b89db11a605c42c7863d1566021c317831d0a3e14642888317006e040c42b826708d610e453f822b07b2131c0bf89890a5a053c5a68ae918ce175440380f30efa1dfc02d8b790f2a1e04003870d0e7202ac1c28509174e0d8c24584b3155510e631e863b065a169a01bc63b0c7218f4559803704ca099c4c4803b10ad00de00a81910b1e18ec31c863d1566021c317851f0a2200dc42b846b087214b44c48039100e08241f085cf0ba2114c550844914fe0cb454a80b716961b445a2444982e2131c050866b0cce1b9c3b387410cf6142422480f88b9f021c1f0820902e21b7221cc63b0c7218f4559803710ae11ac00a819102e2163c043862f0a3e14445a68c670baa02dc3bf8785152a1e0439f832d0e7219f453f80f907b2131c063843908aa2a8201bc015032205c42c7863b0c7218f455980870c5e00dc01d8807131208241f0852d18ce311c36885cf0dbb1dfc3c0866501411b4631d86390a3e1444220845315411b361ee852b08d21bea35bc63d0c76089c2d44691969a30c42088c668d17311c6338b7908862a8233cc63b0c7218f4559851f0a220c5c184845704a62a8408a85b5019e2e0a32bc4c912d2184c3cd86558e7e1a42323c647119e22bc08688748c8f191c48781091495194e2a48c7e8c9b1934329829105262f82329cbff051a3072327c6550d3119365c78bb3051e2e4a324c0870c7a18e452a852d12b9191e0858107126110a614981ac86972f4c63a82451821093603d8b26838b003c0288006838305cc26480b512d106560b98950832318f431d84230b4d038605580df8092001a06cc2ff01f21b7c04dc7810cf1026636f82fe8113146418e831102260502043c0870c7e18e431e8aaf0112026400380ab013624d407080e3022a2a742da8baf17b630643219159190e0a44528409b8c7618e431f8ab1062202240438099000e02ac28c831d0282234415f80d910aa026c2c780c70c7a2abc133846b02e618bc18d83170612037c32686770dba1df407c85d5002a06741288983022a065450e40df8c7618e431f8ab1062202240438099000e02ac28c831d0282234415f84c901b2215404d858f015a05cc31785110d161e4c09c860f0212177425a8aa4813318fc31d8639063a0c6c184804b008e012406f81f522a2273449a8079100a017402d80650ad2191c5fa809917a9026e31d86390c7e2ac431e8aaf0a3e146418e8317062202b40558235085a05044ec8a930ec2164c5a94089810e18e431f80d910aa0c5c18880890136037c0038191046a18fc31e863b0c72147c28883170612093c2d38115019a2a741fe8454832318fc31e863b0c7227642d4863b0c7218fc558863d155e164c21440df8c7618e431f8ab10a32144418883090096011c024804d160a190c15484b71662) (ReplayFast.packedGroup 6 0x19ae33a831706120944333866b0cd119d631f863b0ac2158c1be81bb220d19ae2a2863f0c7614a43a587470e661dd438486ad06da06b42a7854d149d19a65ea8c7d048a304a333c63b022a278c2f089e88ad315142b480298bde17a401445e78a8a12042b4c56906e1174e1ee863f0c76148c28f908106da0df42b08c7f070230f4198835f001e028c003806f0226022a032c5190a220c4418482a9096e01942e98bff17d62e3c2f284930c7e18ec18d831706220c245f88bb717f62f9c2f390b317e9179e31e863b0a521d143a5878b0e661bbc34d8709031a06241b790af06fa29e455345d38a32144425b831106120aa42e98c65173e179414990668ba71514326906680cb146428884b706220c2415481dd00ca2ffc5f58b8f0bca124c31f86390afe0eb484090ac8b0f18ec31c8a331472178451b40658c7e18ec3b181dd0c7e18e42bf83ad07b20c4418482a90c7a18ec29185190ba601941d5858718ca2e7c62c8c611882317414985e718aa064462f86090b8a294a2d7c545131d161e0ee863f0c7215fc1d6831106120aa41ec85d300ca15142d740658a32144425b863b0a46147c333835b0b0e19a4032866b18b2310462e8c29068e26442a78a2a8cd71794335909480cb18ec0328a2f0bc228b2335c63f0c7a19ac2498a45148e28942a6852b18e119ae33a8baa8cd3147c291835b18ca31dc6288c7f187a0e041a38a208b0f146428884b7034219a41498b9f17562e5c1c0858700c919a628f852306b6319463b8c5118fe30f41c08347132d199e1ee85230a3e0cc484180708ba7077431f86390afe0eb428c8511096e0c4418482a90376174c1be866903ba18fc31c86670afd174e18881bb03ba18fc31c857f075a146428884b706120aa432685d30cd519d61c08b968cd731946288c7f0a8a441c1c081ad187a1aac198878b0686275a334d1070ba63192333c3ad034a14a43a587330e120db46328293173d174e2f290948b9f079482e45af86fa263a2c3c9930bde26622b4c54521010f7602583dc89df14a43a2878b0d362b62245c53b0cdd119603d807d11c5111e2498541210d10561a183fd8a5241ac19e43d98a4614441ec43dd8a461444026804707b30f341e9c63f0c720c6c18481f50afd0ee631886750f421e7c312438580420804230435d935e273c4e34101a0aa06a2017c02f02010d4e1f7821b015105061f384cd0a4d03760bd80dd02d504662d284d50c35045e31d82750b421762053c2bf0c21022623784f907ca149a03fc013011501860b783cf00fe142450c815880bf055424a8a090d3100de0b882bb027500d600780a703320102014c029008e01dc31d8639010e0c7428c8311006a005400780a3000e201c02f817504120f8404f88d30cc2050408c8089022e1e840828a5712722aac34982d909ca055a01ac037062e0c4431c863b0a3e00d428c8433152a18f455980610c7218ec18e83170a3e040c42b8037006a14642198a9500520c445768b53016e03cc4698b7f0282030e00980e080bf00d401b863b0c72147c28c8317062210cc54a83530186017a1a9c63b0c7200dc28f80350a3210cc54a863d15660c5c188806116a5065e382818a806b00a403b80370c7618e431e8ab3010e148c28f831706220d4c54a8465032e14ac2968a7713120d7c01c803b002a00d4403885702ea0f8404f82670cce1d9c33d80fb017a017a0cbc6390c760d4c54a863d156600dc0cb8c7286ab001c007835e86a70d4c1aa802900ee00dc31d86390c7a2acc04385230a3e1464295852d14ee26241af832d006600e400a803514fe001c40383d902ea027c33586e70e8210b41fe83ff15422aac25d915486ab011c0144353806e31cc31d8639062e0c445a68235182208a44ed424d96562c942e28b2e832f0c5c18880618b2a017e11a89da80b70e54018c04d00dd00a631d86390052234c291831b063a00c405488070c7a2acc043851f062e040c42b805b06420e1423583e1041205d4295802101420d5433586e70dfd016e31c863b063a0c5c28f810310ae00dc291851906ba10cc53b8a95004202dc5644029805218ec31c805b00c224e402f800680c300a418e8511061205ac070816880b718ec31c805b14ee148c18d831d006202a44038029006e18ec31c831d0a3e146428883170622040c0a0885701c202bc08b8021085a11545558ae5152a0fcc550405f8c7218ec291831b063a00c40548807010e18fc288804d00be01841e689a90ad229fc546854d0499016e2d78031805218ec31c863d1566021c18e85230a3e1464288831106120054018852b0a5a29dc4c4803506b600ec01c8857100e05cc133846b07c2028423086670ece19ec07c80c702d624e40658aa108aa016c0a0814f815e037a02dc63b0c72234c05b80b5152a276c196817f00e900c60188035010e18ec31c862f0a46147c288835b00b6161c1e983d9151a29fc1ca83cc80b700c401a80150c7618e431e8ab30eca1dac3b386e70d4e016c42b803b1312038e132819680b719ec3c18abd188e18ec31c863d156618bc28f851104ce11ac2e980f90896031c02d4035810e18ec31c82070412262401c88068063005401b863b0c7218f455980870c5e29dc1ee84690062215c6398b4d01c60d5437e873f0ed2161c8288209131200d440340e3806e18ec31c851f0a32)) (q (ReplayFast.packedGroup 6 0x417c871477b8cd21b744a0852b12751d9631f863d138a271c1a0852d159d1a06340874d92f614ac4b14739978a11045e643ff97da11045f343558c7a0ffc1aa469b97e207945e9467f8fde01e447a46678bc62612200c44118dd0ffe31e869b14b219fa1aac69b14ce14b44b04151977609ec31e863b06a9021e31e8639010e2aa4296897c8053199c014863b022a199c2f18a14823b00a4333811d048a2ebc2498c60823b437c606406580ca18ec31c811d0bfe0a84321815116090d5611182270b522f5c1148b3882a318e431d85ff0542190c1ff8309062e09441ee8bd302a20d5437c90750df90ffe31c863b0bfe0a8432185fd17b60c2418b8251178a18fc31e863b0c7214642888bd303e215fc1e484b3015a10041ff86fd16ca169c2258bd70b8a283a384c48107f11bd64b7852f14c11b3631e86cd0dba19a236fca9f03191a4631d86390d2200a452185e114811afe24790ec8bd717ac29446918c7618e43488a3c8d47418c3c6469989221bfa340c63f0c7a29ac551853112f119a631f863d0cd109361488ba683fb14b451440ef802603ba0c8cc8717b630645d7829116b90476184831704a20644032819f07ba18fc31c851f0a220c440f8857f03720eb413d82a7020a09340558123023a02bc22d86fd022a07f42efc5df0e9a31322efc7090e7107f64d68a0d11ea282c17181fd02de13940ab81e70d2e1cfc35f424d86120c5c12883dd02a20d5434c86fd0df22f4c63a8c1116f2429c361878b188e112c340419196622c3458a8b050c76147c2888317061209445978245022a1d940c884531642110450885e30bbe426a0c8c63f0c72148c2888191079a2c642bf854103ba45920c8cb250dbe02ac58a83dd0a46147c32584ab086a0de420381910316063c4d886f883231a8c36c877b0d421ccc37a8b25165e0cfc2df8347032209323b2cb31161a01941ee831106120a9c57e81b905221d8e0ee8b5c8e9b31142228b728e1311042258b768d3718fc384406580ca1d3431c863b0bfa12042ff827b07ba147c288831706220c2412882a30242048c256835502a2114c3b086f90d361bf637e8b651006091c5dd47619822311c63a834b21a2319a353c6a70d151d3631c863b00ca17f45828643095e0f6233ac6a70c7e18f433a85e312a629342988a268ceb18fc31e863b0ce91ce6636844317051ca687783408e1325cc52c8a648d4f18f431c808712ce1a9c2978a748dbb14b429789be8d9b18ec31c89451286178449e40f381e620a2334c9cb127e14c44de464b89561022077c0ab02b603ba08fc309062e094431f863b0c7226ec4dc89b7135617844da83730ac226cc2a4866880cb01943258b090d9a0f241ee837b06220c241548bfb06360c5c5db8bf117be09443268245023d192e032864b0db91c1622086ffa1860fe2095c78b02551be631f863d0df2268c4f8852d13e51a6e00980ee8c970f741e4837b09020c4418482a50dfe12ac382869b0c962d945ee8bdb178a2eec12387088c9712043828309062e094437e811f0c9631441478c068c971204382863f0c7215fc0ee864b0e13147c288845306120c5c128863b022a047c14785e3183230342208a108c97321c60e8c6f048a1104325818c8e0b31dc63a8c4706963044633828f21a11bfe184831704a20c44152863f0c7215fc0ee85190a2212d432686fb023e1bfc5ee854320cd047e1ee863f0c7a0c6c18b89e513ce14b4295894713ba05440ce8033023e00e404646ff87ba1bf400990f08dfb200c122824b16d91bee5e9834b16ba304236ecb250dba2c520c8c19116211be631f863d129a253c29589488dbf2c54597863f0c7a147c2888af508b6092c2258a0f141a14b429581968dbb2c145978b310c7e18f418b831106120a945868251048a0a3c4f289e7022a14b429585b1032d15a685e818a80cb01942b486cd16111a6600986988da328344a5852d141d1b365fd831b06120c5c1888bb717fe0a945ef8251048a1b3434dc0130d351b3608a8be717f618ec28f851116d2116c22589e10d6f178c50845698ad20192356c96b12da14ac4af46a78c7a18e44b389868d3702ac34cc3dd000d0d7631e863906ba1a642d985b113591a6631c863d06ba04542da89c88d27004c0ad80948d170c5c18482510696045233cc3ad06e1179e4f289e70a5a251a2e9c99f031915a628c851106220c241ec856903ba19e46328bc90a86179c25885d28cff14ac4ba45e7815e179c33746798ad207741ec85450cfe1a2c33c915d035d19e631d86390a3e144414780290cf2301c60c8c0d08a61104348ca970bc62a62345c3d90ad2077433f85450a32144424084b120ce19e6057835507ba05442a2863f0c760a3c5dd8c110a521d143a587470f161ccc3ba869b0e121ab40c6836f03560df433c85610cd119fe5ee8c87183a151412291648cd71d34294456987b218fc31c8311061215fc1d6856918ca310433585d38ba60a946308bc9062e0c246058251048a199a335cc6518c2150c5e485190a22120425880af0ba6179c29487450e8e1e2c3ba86ef0d361e341a0818b0beb16dc2fa45e798b20f740c9907115c5174e1478c0a8ad318fc31c857f075a0f6418883090a8a174c2f38569054a19aa33ec435068119e631f863d0c76153c2a68675955a26042988a6e86ab0f74291851f06a9) (ReplayFast.packedGroup 6 0x2fec5ed8c19010e17940f28c87051e047a021c19106120c5c128831b023a019403b81f500520f7428f851107b2021c2f281b10c9a192c255845b06f204bc096878301ca037403386a702421be428c804302a216cc5e28ad3069e061a0d8c11d00ca01dc1ec85e5010e0644184831704a20c6c0fa863d0c9206c43c181210df2254c0a885b30cea14bc51441b18c920c2418b82510c7a147c28886fd08b6279c2d8820683230c2418b8251023a00a431f863d0c7618e418880ad015e1bf415185ff0c9a179a0c3c63d0c7629cc2f08a6c82a32ffc0f28bdc823b00a403283dd06220c240a8857b030e2f145e98bbb032204741da8bc90bca19a45ee82a7171619d414889530a5e07f20c8c06502a2061c5ed8bd3178a18fc31d863905f617fc2fe85e5036212045e4856317362f520c3c065061205442bd81dd00520f74317831722d2061c63a8c4d190e094460c81910d4e047412686f9076a06c411f8c610cea43ec334879f175e1e84148875f12a641440fe4191805245a4626848b00ca0f741a187830dfa064436f86690bbf0ed4630448b805202b405786fd032109360149169190e18fc31d856321aa122c63e4187805245a4032830902a215ec0ee83dd0c7a0c5c1288187188e31dc608868b0696177c1da8c590cd2093437d45df8c4e174a0c3c06500ee0c240a8831704a200a48b4857b07ba18f431d831d06220bec353811d0df216cc1228c1d180e0ed460583770cd20a9c8a881b70cea01a40c3852f0cce256a17dc06500ee0c240a8831704a215ec1ee863d063a147c28885df0f06001c22d86fd02d60bec10381150b62280c2f5c8f900f61fc22efc51f06120544291835f062e09442bd81dd00520f7431f863d0c760c742888311000602b4057845b0dfa03fc1538207022a00f40db85b100d2280c50b8a1b06ee19142a489f88b0f17142df4187922601ec3fe411d8c7e04740c385310a5a29720c3c63f0c7a2a1c2978a5e82a305445ed818702a20f740dc802922b202bc03280770c7e18e4291851f0a2215fc63a83cd0242177c3c1845a830f05445ed815107ba06e40149159015e01948b480770c7e18e4291851f0a220c5c184857f18ea31346438251075a0f342ef84ab086a116c1a087830dde1a9c37c878b030e1d142f5868082a3194c5e285870c7e18e45e9857f02420eb41a181510679194e2c383dd037200a428f8511062e0c24128915906ba02bc21a865308b519a6255837a8ca718fc31c87830afe04841d68c470696174a313c5b11405161e1ee81b90052019403b863f0c72148c2888311061215fc1d683cd0b0e2f142f282a702a202bc33e864a82a30f740dc86ef0f161b0c0a845e5805218ec31c84a90bf9177e01483110612102432584a9054d161e184831704a209ec014851f0a2245a48ac80af0956192c21a845b0f061a9c28c8c4718220d04377878b0d86429a28cc63f0c7a18ec37c8187048a16cc4c2897f0e9a178460e43ff868216fc37983d38eba1dda1aac75d0f1d0a0618e8511061205a4055816a824318f43bd411d8c7e18f4356402986120c5c128851f0a22114c03280770c7618e418d802903ea0f641e980870bfe048408e8669050207941ae811f051e3062140c3ff17f5048631c863b0052019403b83d9010e17fc18d830903ea0c5c128851f0a22114c3b2869b02420a040ce835501561fca1aac309062e094403b863f0c7a0c7428886fd02d62834507867f0a5600e44f7428186120c5c1288355040e1bf40558782840f18fc31e86d0824318f431c85190a22193425a8a43147e278434885b3190d021e31d863906220c2415282a3095e17f2014c309062e09441ee863b0c7218bc3bf85df0ca61e4c3348121037217fc2bd811d005202ac3c187f30d4e1be433a85b709d20b7c5608c4d1832189c11c879f0f421b6c043833703fa0a042f182ff040e25920fec63d03fa254a043c6750c7a18ec37a85e312aa14b451a40298c7218ec2ff811d00ca19a43c98309062e09441ee85190a2212d41bd80290bca021c200c18f0cdd04766288401190d021e08e80870b6e313460c8baf18c20a441da85868243194c3348743024119a639c8bda8243194c3c985df018e1dfc184831704a218fc31d862f06220a9c08280ab0f061fcc35386f90b6e13a416f8ac117b6321c31387a90e7e1a5c0aa81210362158c86a848b1231048631e86690d9a1b7409088d48ca7177c28f851108a61464401916d0ca62f4c5ee8691096a02ac3c187f306a9194e28f851108a60c2418b82510efe177c401916d0c76194c05587830fe61a9c1aa876118ee0d2c35b465386120c5c128806500ee0c7428c8511096a454434886530e923072401c63b0c72200c2fe82a1090245645e683f90e3e1ccc3648150900709ec1888309054e02ac3c187610fe70f7418d8317219a06723b2c63f0c720d742bf8c4d17b631d41d687648bbf1dfc184831704a2147c288845300ca01dc18e86fd02d6177c329c11500ca0f7431f863b135a283450888f50af627fc03d87ef0fe606dc8b689e100d207442f1865313ed1fce4d6863b142218fc506827b0362158c4c6854b18262d745ea4793988e31d42208c668d0318f4340476186120c5c128851f0a22114c31d86a706aa31dc1a587610bc228423c1c3dd0a46147c867477f87ba07740e681b48efb)))) (q (q (q (ReplayFast.packedGroup 6 0x2f400e868101f509061be85f10a5241a486383f507f2102c1b28f6d06760d0c1a3832f1ebd06f62208f6c80c3165413e80610a52431c0de868b1db908ee20783f4837b14a4863908908823b84247869680c309f429490c700c21a2c1fa81bd1dd6104c6fc41bd8a52431c13e80610d1617c43b983f507f212242418ee108162e245c290a5213241843179065211241a41d8836d075e06f411d85c30b92172c2d385ab0a12181c1138557044206fc12082fa847717742df85b9048208ec18841bd8b0606f42aa43b187020d943498ede80c3418483285292112197c2208437088a10f47708bc3091e0a341b78371022206bc1c182e100c109f61d886a504fa3d1c29490c70be241a41fa840b067e0c9c1a183331e8909f629490890be241a486383f907ea102c3b990a521321b2c1b6848309121b641d790a52132418483286b50a52431c1fc848120c218bc2f8877304f609f4142831d0c061814123823b0c0e18845b18b5f0d791b6674986d1848e0894366c27b06391b2e1be838106ca0cd47ab802f1d211a6e30385810aa10ec6352906120ca14a484483b11e8e1a6c2ed836d09020eb41da8d790d8f05440d881dd04f606ba34dc529218e17c4834869a87631a94852909920c2419429490c70be241a434d86b50a5242241b690c707f21204830862f0be21dcc13d827d050a06c41fc8483091212041d883b5075e2c0c57f86c687630fe4241848909022f0c5df8d7d07621b1e3018605063a181c310823b0d7b15442dc85830b920d2a34dc3f906ca0d0434d46b987e6176a35bc5c50826166a35ac223035a1ab611386a783760612352c44508823a4c220869b81c2385c008800919b91a5e1b783f706fa0e0420583351ead14ce2e285970a9214ca2cac5951e9919b686383f48b2b19b42ca8ee70b7b430c34545959f1616f4861866d07ea0fe42448bd1179e17742f89061214a426c3b990652132090411d81ad044606f40df859505f616e43d586248b7b430c2de469386761a461b6834306fa0cc22dec66d07f212041fa827b1ed617c485290690ee642642de82471d3206c43438d808cdb11047b540bb818a02ec110866d01a516f613d82210b2a16f431086048b2b089c20585c30b2a16ac7c64679890219e2345c48f07f11a1e1da83408d0b161444e861c8d0313b41dc405f82de017a1c2c3df0709195e0b886568cff0adc35a4675a28a44f2334c0570cd1029e31980a68ce718d445b45d58c6a175209cc171027104de0b88136827705c409d46238c62188a312c6310c49174631a85d08c1b18cc30640a182ea028204ec175013903ee0b980fa81ef05cc07b40f982e603e2307c6330c1d184e31986128c1718cc30546118c6618422c2c6370b0919c636c86ca8ccf1b6433946598db2196232fc7330d0d194e39986708c9b1d9c38a464b8ece1c3a324c7670d7119163c087268c7f1e54386463d8f421cba31dc75d0edd18e63ae86848c5f1dd43ab462d8f161d42313c7890ed9187e3c4874e8a531d2c29445098e82142230ec73b0a11186e39b85088beb1cd428442ff8dc60bfa2f5c6e105fd054e0b7815282ab05bc0aa415782de055a04fc175013d05660b78158823318ec08c45e78c7a4472115c1750455179631b90dc8bbf11d48a940a982fa02a20b3c17702cd176e2a2836e820705ec08140ff82f603fa2ecc63b0c3d174e31e85da8a5f18f42ec416982ee05a2291c6390c59147e31d861c8a3318ec30d4115809604521a9c17d06a514462689148891701641bd43dd8f021a921ecc225050206b21aec6070c050d2e17f8509216e1b9218ec5c107f2188418dc4810c090c5e24783708623188424084890c0a189413d879f035a1e840df83098db60bfa17dc2ff0dce1b92140d10f0d8d09360ad808c840f06840c641fd808e028c03841b18156056c8814191814602320c3c52921361d2c3a387330eea1c7c3c685f507f105ae2a085430a763f320a8c04f0d2504be1c090a082431e8435e411f888641b208ec481211904560e881b681cb41f41b840dd80a20252043c01101c1019e83486c280cb0d1c19540438e66197a017c44b068100a601780dd00860c4418482a50052019403b851f0a22019c1ec845b010e1934057864a8087010c01480ad0fe5021e184831704a218f428f85110dfa116c08a89e10b62279a017c043005201941ee863d0a3e144418d83170612067412880e5010e00bc08e80af0cd21fcc00386fd08b600ac08a85eb023e16c42ef8c4c823f23d403d87ee823b0c241ee8311023a1794153811e823b0394043802f00ca0f7408e9159023f07340db411d978a0ed45e440878086019403b831d0a220c240b582810fe500be18d8043062e0674184825107ba18fc31e831d0a3e144404387f3000e1bf422d802f0066280c50088f3107227fc4f680cb0a562de2043c309062e0944014831d0a3e144405686fd08b603fc479883913fe032c0438b8281cb010c014806500ee0f74291851f0a220c4418483cd0af617940dc82a7015e192c3f9845a810f18f431c808715160452043c5b10b6e280a021c11d0086021a06ec0290c7618e418883090bfe17f425682a2810f0c6c184806500ee07d431f8639062e15fc0338bd30d36311c1a58251075a174c21a835c80870474021806786360c24032807703ea18fc31c857f07b2) (ReplayFast.packedGroup 6 0x3469e41618e720db40178349067a30b46d78ebb06fa028c1a1804700fe0104038803502c2066c89a43498e7234541a7833c868b409c1a48739076a374219dc10503ba1774830852921c243bc18e820703ca0d141a4833b075a05441a6833f068e0d3c83c8d14869b0eb42258ebb001641e465e433b8e720db41b88341185e30ac1c1837f09be10ec19d4349a04e0d2439c83ad20f10d1629486eb21de41848708dd11b5e2c7c58d83810e720d1c19583450bb60ecc1d784b9067743cc24a42078676081a1a4d027001634aa103cf5b1afe1ce41d6800b040d0cee1da87391eb50c760ee90170e720eb47b481e51b7641e40058d1a83c7078c06f831d20c2438429490ef0502429484c906503ba0cec34883ad06920d3485290990be2414c83c83511a0a00247204351848a1ddc0c58193199d0d3685290991ada1ddc6cf43499e560a14806433b9dca0a147a5431da14a426478b8f690eee3fda0f1c0df03c508f61da836c83c7077483085290be2429483290e10c5e43bc8299099037e078c225802f067e0eb41da834306620df42ed8481047a092c0c5818f0e1a06ec0c0423d9f0235fc1a78207a0f233820f1c52921de418487081dd03c6079434883ad040e013c0a8808f1bda028c0048cbc840f03846aa41e381c23a5a0dfc0e11d8e3fdc1238221044e060c0c7818b1ed1037e0df8547003a07940ee852921de431c0f180df040e1a2c11e833f06820eb418e8347069e41e4664431d9e1641e41a48cd0847b3c1439c83ad20f2002c6654207a0c243842208437087a1b1c103848f06de0dc41c1838106fe307c61183bc840f14a4375906121c23c1439c831d06a20eb483c8cca81bf14a432990ef009e037c11e833f0682081c1d6809502a2050c2448eb1068e3aaa11ec0df009e08f439c83ad012a05440a185290ca6081c2448eac847b081c7f240df820a41848708441088a037c19d85290dd641848708739063a0eb41a8815104790cee22284410c9a1dd47f2431d87021ae419540df81be02ac19d41e38be21dcc8298529218e43bc0df8547003a07943a386fb067e0d041d981e3068e3664103c245040e0c720f1c5dd1b620d3411d81e28e8f079422086fb9b56003469c41bf8a8e06fc00e46d984960914758434d848a36820dfc1df03ca07742a390610a5217c483290e121de194c86386fb0ee61e4c0df834d0e8e1b641a183eb0f4215fc31085c1048a3bfa3a3c44120f2332c0048e00869b013c0618095028612241a686fd88821bf419f4489888a1d1a1a6cde9001208f683c8cb8837f418483290e10c5e17c43b990530a521bec86390ef0a8e1e54199833108160df41b685db09021224241870d037606fc0c0818f0f3e35a457d8d6f15ee110419f83af069a08f40c5479586860fac2bf86210f4235a407087951aa21e9612585c08f43110419f479f87ea1e56220844501c235423c9c3ad0aee0db41b8837d09020cd430285fd04f60b1426a81ad0bb206ec2d281848f1f449c312478d84e206721f5c3eb043208540c047898f123d5a3c5c23103051e260068e168f0733740048e168f031bec3bfc6b10d920a123a2c7450e151dee661828d19b11d5e3ab8ee68e830b1426a85d88e3f18142fe82c50bb116f616585d884df09bc297446986fa1c7a140c3b50d2109960d682810445078e0c6818b03c617042df84690c4a09943a04259880610d42de425584b20c0c12a46918d220cf23bbc28d214d0d161a2843b067d1dd613d90b48edf091c84d476d88460cca3b3c19303151d9621083348ec310842e5475f880e100c05684fb066611bc22d45538aa617fa2c0c24b048a3aaa24dc49b0946149a2a9c6070afe16042a9475d8eaa1c723abc28d1e991d4612582451a991d3e21183348e530ed4394474d844e08823a5cf0f082637fa09ec12702f204f23a4c41307e90c4624783108087010c3584747849603523a2c6b303551d0e0f2824b0319081e1228206863b17c429490610ee6431c832831d04f64422103c5f12136414c10347418baa44b43d2467983ca0632124d057035508f6124823d069519367828dab1d6e06c433c8150877b0ef4326861c8e7f431c1fa8327067d165610185950666102c336431b8bb609ec18d473b84060cfa39cc381131d1cde240870c8e6b0d0c399c40b06651cbe2df853103151c9e8378dbc8e3f12041b7471583ca06aa387c347067d1c360d6855704f60d7237ec3430db31b6419946fba18e422424785db0df30fdc37ac37d08160cd2377c1bb21aa1532373c17d00d915361be854d06620d0c29b453386fa0cd4198840b068614ca372c5c50b351b8e34086a48cdb19b429446cd8ee6431c36646e1876a41fc1b646df867e1b7687383f48db7056c03f46d988160fd2365d061214a419484c82848d8f406478c83810d7b123c843468185321a02352c6050c0618ac30b831e8d2f088405e83f48d2708a41104681853e0c7a2e5c3a5066916f6199859586860cfa2c1c40b0763089c2d5433b88821114764431186e2440434541bd859e1762030c28d07b100762ca8061037a00742de8ee8850b0a3435a401d803a3d3a13ec5c5048317c43b985be803b430c1fa82412102176c240836d075a17742f89061214a41a4891877320ca42647b683b51b061b1c74d8247044a08842e085bf01a60cfc14285c90b96)) (q (ReplayFast.packedGroup 6 0x1a52374c6e906551d162a2874486ff063c1bf47458e8a0db234dc69b0b091d7e36e83408eaf0d1c1fe474d828a02123a3c40f0cd91d060e8804b03691cde283861a8e4f0a3c84d470d891a0fe237fc48d0dfd1b6685182208d8f17c431685388d4f2d5c1b6469b913a1e9a348c04d07360dda326c00f008118be02980068b7312b405784068b03336c0048e148aa700347094551801a37822a7c507227514ce22283f4877b07941de443b848a062a0dfc2eb054506868309065035a06ec852909915dd05a621a840b080903860dd8185044e0df42a783350816167200ec1a1003a06fc8309065035606bc1de827b03764184870862f0e3a189c2f887730a521bac07080290302061429982710702002c1b784810c0a180c21d86210af2181c2a88553000a02bc056877b02d216040cc869116021a922c0ceeb051a3d4221dc5c50875154e2048407086a102c2dc85358a560caa21dc6050c06188430385b90b2e10d42058402858b12b40578408837f068400e81bf20c241940d7814f001a381c1468e42837f007407081a120c241940d7814f1e160a347f541a1803a06fc21d81e520c24384832862f214a42642f8877303ba067c16283810e720dbc1d684810a6a1c340dd81a103020614138862b0c42053c2a98233054619342038403000a02b421a90a702d217041258d4c87df06ec86a42c581c241848709065029e429484c85f10ee614a487785470d36011c16280070d8e02b42e2858102d216fc21a83ef0bfa18143a08402858b011c00380ad02d20b141f7c48106e20eb484883ef0afd0b160cf85fd0c0a1a9c162827b086a0a8c85382eb1fca02541d6834082d318a4315857702d11a9e2fe8605080609ec2d286a703591b1e78787771fdd1a6e6cc87771acd10ee83090e120ca18bc0ee80e1033e10ec29983810e720dbc1d684810a6a1c3431581bb03020614138814f0aa50c4e1868313046910ee83090e120ca18bc852909903ba067c348843b07021ce41b783ad09021c3429a81bb034218a43158185044e08cc0a782a30c9a101c00280ad0446059c04a8d788d23429484c906120ca14cc39c83b51e8e053c1428ee08a67429484c906120ca10ee7a2814f050a3b7a0dfc1dd003a06fc830906521c218bc85290990be21dcc070819f0876053c1c0873906de0eb4240870d037606040c282710a6a18ac29985538aa6180c16082a28aa70b2c11a4533846614ca29ac57f0d3617f2299c6210c560a8c3268407080602b421a86d90b8110ee0a78f0b0eee3faa0dfc1dd003a03840df43ef87de02948a0431b848e08920dfcf5d1ed61ce41da83ad1b0241e40058ce281c306fc07083bc837f03840df90610be214d483290e10c5a15e40d581af0dde0c6a0dfc0e10a8e10ec830853520ca15e40d581af037609ec0df818488773dac2998747044e154c21d81ae8aa73d3435586b10d5e41a484490990502088c6c0915f0ead14ce2118333030616ac13c85e6887709ec3ab84ad0c0903860ee854720c217c483290e120a618b43c9853503ca03840dd8181030a063c1f582710afe1d1c36386ef0bb612043af84210b7a180c160823481c3077429a81e50a8e418487090650f2618bc2f8877320a600a40d6827b0aa61884314862b01c2063c36385330e9a1c9c0c582450d221d1c759843b1b491a460c2821303ae1a4458587371b491d363a682710e8e370483c9091014a06723a6c1850426075c3488dc116261cde211831f04f216aa363c18b048a368436c843b815a41ba070c62103ca429484c85f10ee60774014818103061d1c21d8533058e074c36387270d2203820b4c167012903865948d5b063e02b4070827304d205a407346c79b8241e468f80091cc510ee21d87270d8e355c8378047012a02bc0b3472788961e92363c0ad01c241bc6b787771b4110ee6de843b0e4d14d62a3906121c241943c9871d0c4e17c4316852921de1d340dd8181030a063c1f582270afe18a431587470d8e1cdc2e284890a9614d23a6c54720c2438483287930c5e14a487781ad04f6154c314862b0d8e14cc39b84230e8e16b42fb875e8e6f3dbc14086911b0914ce38e86270be218b4830862f20ca14cc39b90a08e8f108c11883330ebe179c2fb85a68d8f3dac1408d810d2341bc21dc047012a02bc056816681bf0b1c105831e803b10ec06f801d0a9b3d6c267c00d1c3506fe30285ff099e16f206fc01d01be151c34881bb030206140c7827120c214a42f890a520ca438487790530c5a42640d7827b037e0a0401487931f022f2c6bf854d008e176c24086030c0a0b2c2bc862b011e029418f41bf837e3c5c1468ff68d732e8c5d0831e8d23037c8b0464d8b4a180a321ccd900163d122cac245044112262e28598887b00347f2401d803a10ee06f83bc87d70fac10c8331086f0fa48a043bd8802456c0c043b38a3614940bc817d075601ba1d7c40f1c4100762a3801c870711e407f437f844e060a1a8c2450eee0a3436183d920a606ec86a818a869b429484c85f120a60d26122831d8316063c18e4345a0c214a487090ef05010cee2208594863b1d340c142079dbe00346fc41e39af6003469841619d6e00346f440df83ba037c0f190610a52429487090ef21320cec18e8345040e0794321816106920eb41a6800b001a41e4654434d9e121ddc7f443499b5e) (ReplayFast.packedGroup 6 0x175449583e1137e24b429680a10cca0f7407145d582fa05dc3ed816d0ae215cc48e809111c60f5423282d7156a26a22a5c9af04c605f40bb81070fb6081400f82b302da18c416d82fb05fe1eac21c80a10a0618920acc1770242041c4d7815904ce15264df892c82b30484083817702b20b5447b827f862a079e183825082b30484083817d02ee1f6c0ac820903cd0566090810704fe05dc15989ad0a4205b417d879d02b223b42a4892d04f2163c2d089b70c1e24ba2a4c121020e05dc0ac88ed135e05f43ed816d04fe0acc04c809b135624ac17d879d061e146c2a485d90b4a152c491415982da0484083827f0566026404d89af016a056407d454b816e005c07d454982420acc08389ad02ee05e44db892f014e183c2c9854b11da05fc46c430980420f7c050427f82ee18dc0f3c9ab125505660908177020e26bc0be80170fb504864d7817d02ee05b40bc830f0a3621b43e782d90a9223342ec858f024216842cf889111860abc12f80bd156e26ac4648209223d048628d830f02f2152446685d902ee21b416c89af0a4a0c644659141119226c409082b1055e09fc441889102fe21ec2968c0e824305e40be87cf07c2082423582670c6a163c0bb886d02da0bec18482ff0f0e1dac4fa8121087217542e8852b0a5a22cc2c289c502b2079c03c807b111a15f445d41e782f2079c2bc888c938b05e40be87cf02ee21b429085250296027c0f4c01506bd056629f866b02f205f43e7820902ee21b454d8159111a15f445d807b045505660ac807920ee07a24d8c1790a92233428d830f0c0a147a2a4c17702f221b416c89af056a26fc46582670c6605e40be87cf02da149418c9141119208241f082fb05fe10e487b879d135a152430685c518f515260bc83190a4a4504464852b116605f43e783e108d618cc0bb886d02da152445a89b10a12052c11549b18a4205e429284c11362230a4dfc521062a174a4d6c513060e177429189ac937b05f40bb87d704122422455c17702f2242c08488aa927f05dc0bc893e937705f40bb87d707c20f5448485711205206e0bb817902f62034084881a9373232c083892c936f041c264892e935f05dc0bc817b1042041c40a49ad8a360c3c2ee851f02fa05dc0bc85250632191c4d389a30fee26b410489b2935b05e4453851b061e177428f8a4909920afc0bb890709e20b943188525063226bc4d689b3a28229124d6c16d02f621040be87f70a420c541f0834b08d626b24d7c17b1082148418a8267135b174c52349ab8a4a0c648a049a9813e19442f549a782ee05e42f785e31125268e0bb81790bc224fe49f890c8e9311043a4499f868e1cea4ccc2750b4614ba212c425084e0c7a4cbc39306f125ce30a86028233076c22e83a70aca04642b34955899a0ccc1f3897287c7000c09240df87c6037c2048955080d264e20883f6932305f40bc806e931b114c0754989802602324c3c17d02ee42c24c2c343007d25260be817702f2000c037837301191d76304875c9227176c2a2908a826f04dc0aa89f50d111fb61d6808c8e7f05f40bd8949106e007c3f6445d83b60612049c4cb09e6244a048c0910002024a12ec26708d603e412e809e88b31174286845882b301e4170815884d709ac106819c8ba3099c2e841d9a1de1cfa0ebc1d903aa0ab20e9c1d303ae0ab24c1c3c906ed260622183f492ff0e6c0ed807092fb09cc0c1497b8a3e16b24bcc1cd12d525d623d8477066525ce279831f08de11b4199496f866a0de4198847509ea132c1f2831e858713cc1614969839a1e944b08969030925b624683f692d706dc0da8181030a259c160896a92d30b044b4496b85d225a610682ac92cf0614138818092cb066c0c049638336060a4b0c1cd0f4a09c40c2495f83020b1c0c141cb8396421416481848623110418842c388de050208dc2c30236452a4aec44321d5256e152812482330b2c2ac81190669035606a83410cce1bda4aac46d09f20c7a393c5430e4d254e254837892a3414c834833f0b6a062a166c047014607f403782cd2295253e23885d284f309e4297494d8992141c87c912b0c2204e414981c2859f14fc0d540ed859e157c28f40eb81d6000c076494789520de40028406928b0e9c19840df899a134c20340298052037a371c0290dc51a9601486a4827b00a409e449b8052126a340c0290d0105060148140811300a40444527805244da18fc0290a4d0ab6014831e85570aac18082ac9287235409c494186fa0eb41bb45998f261662449c893125d24fe08488ac83530fbc0d44771a18e1dc249ec28f2139233e1d688ce9277104c862493989e20b941a5480b90be032c4054935a24a189245ac8b5122e041c5164919815e12b409348db8a7a007246cc85911b6042c46c491387f612ca47cc07b00f21d1247ac13904562356328868e8dd30e0437448d3801a2cf2468c293035d233e0ee8744916f112c1258196849b013c12648af851e1df2449ca49020e2332351c6090d4617ca42bc53f20c121560268378808706bc0218084908b1784487482980b206da402c04d000d200e026839506ed1ff629e898e87fb0ed41fe47f3876a1a9a3f8c37d0d4d1e9e220866c8b63063c0c143238b620c8a120c24704811e960e681808f3f0b943124795801e457a3aec75d0aad1e4e313871c8eeb0a3c0d746958ca2))) (q (q (ReplayFast.packedGroup 6 0x55c02f82f1818e032412987c282af0fc403e817702f204a407182870a42144c18a830702f6055c5ad82511319055e290851302fa05e406380cb08ae1f320a9c28705b213942ee807d01c61484289831502fa0c1c25f82b302721a244fa863d02aa125406380cb01920fc422b82530fdd03d603e80e302ee05e409482870a42144c0be817b0f5e1f8c3f387bf05b2139407a84bf056604e42ee868913ea18f40aa8495018e032c1f884570fc903d60be830f0a36147c5d885e90fd101f6071817702f204a4312828700fa0df45d48b8d0a7e05f40bc8075037601bc0238af900f206ac832885680fb05dc0bc812901c62ea43128b8d0a7e0a1c0be807d037601b4023804d15f22e7403d898e80fb038c0bb8179025218945c68287175205f41ae8b9d11f22be4023807d159a003c4c388cf011501f65c688f915f214fc0be817701ea176c381870b20d2414c35981ab03ba01f403f8b5b17322e1c19e83410046033c0c540f5971a14fc0a988f9157213942ab8555097a03d20a9c7590eb64224359836d00fa06aa07ac16d02f205ec1f0822b0cc219444fa861d02a6055c07a82f105b223d4406435d82ee05e409480e302fa016c5ca835d00162b321aec17702f204a40718ba90c4a0c645c6853f050e0c1c00a8b870f0e2be40fa80790e2a1aa43aa85570aaa08241f080a106ba22344da82b50992250a1aec17702f204a40718ba90c4a2e3429f8b870f0e2be438a86a90eaa155c00a828706ba1d723c3c17902fa016c290852502f6003c1ad90588ebb2e1c5c6853f02f20c641838af903ea01e487188870d5212fc3aa85570aaa0afc10483e102722354050435d8bd205dc0bc812906ba2ec2307c17d061e146c2ee85e90a3e200217ac53b0eb90a1e17a82870aee01341bd428782ee05e409480e3050e0bd43078b8d0c4b05f40bc90848c1f2ea45ce8bad0c4a14f43c3837d0c1e26423c3cb9902fa05dc2bc8577170e024457c83b503ca1d12312c53d02fa05e40dd806d0c1f000400e4485862a0c3c11a42f58c0a0a1a15cc2b90bd2178c49842b9908a241a143c17702f204a40718bb1050e144c18382b90bd2178c2918930857305dc0bc812901c62ec41438513060e241c2f08523121d0a1e0bb81790252038c5d8851b061e147c17a82b9157224bc48684bf0566121430782871721183e0bb817d0fbe08240b682ff0caa04e2242c17b02ee208c13389bf126d01f60ee817d02ee0eb403e42f5863214940bb851b061e0bd428f80e302f204a45d89141121224ac2f4893285eb181417a8177135615dc48f42f581c605dc0bc81290c0a149418c9141075a05f40bb87dd0af2239403ec09100f90ae60bc817d02ee1ef40718129061e146c15c88730a3e18142bc857710b60244433807d80fa2be215cc17702f221b4430812901c6181c2f486031761038e290831502fa05dc0b68179061e146c0bd89ad01c60ae4086810b10121ef44d5886f0c6e0f8417a84850c8e181416d851f0c4a21cc3d19125097a0ad428385f50c1e11ac2c7852f10e112160bc80e3057204340bb810b1356121443746658c3a14b632880a0890b05e40be81770f7a0f84104817b1012148418a85790aee174c42d809110ce21c403e8b2d16262c8c580852b0a5a22dc33242f582f2038c15c810b021a05dc270886709c615dc32342b982fa05dc292831905721f5c24289ab01c6206c4df88ab08d605b40bb81790572218425f82f50f0e191c27187a88f0f0bd4071881b137e22ac235817702f20ae443084bf02da1e1c284833902fa1f5c3d58903115a15cc46e81fb00fa0272456c17705720bd4071881b137e22ac235817910c212fc0b687870f5314240be87a90fad1eae17a80e3103626fc455846b02ee05e415c8861097e05b43c3850902fa1f5c2b887a9937a005c3cfc33901411e1e0718177057213842bb890285eb05dc15c8525063218dc17a448587c20bd68a08908857305f40bc80e302121f144d588a907c205dc24286470c620bd4272881b135a148418a816d061e146c31287a90c0a147c49f84bd0e7a11ac455852f0b1e1e8c28387a902da05e425e860f0e7a0ae4233888f0b462292242c17901c604242928319090a4504454448581c6148418a8579090a174c455448582fa05e408487c5110e01e41f082090c6e139440d816d08d612142848339002e027a242c1790a4205f40bb830f0a4a146c25e84b9090a22b445285d90aee02445918b1d0a56108c1ad889e85eb05f40bc80e302121f1440d817705ea0b940a4814705c2191c4438573137e22a445583e10ccb005c12e415985ca0b8432385731369038e0718525063205644d945d5946615d44da454b89e21e7a0acc17b01c621044df8a4708d6099c0ac8179114e05f43fb8177120e05b410483e10a96053415b82bb026627544ca8461003e05fc4ab454b82f621040be87f702ee241c0a4814705c20b7412e89b513c6152600a801f04d6255a0a6c14d07c208241a582ff026a10e4518822b028a03da0a6c20902990f761048267057e0f740a6c14d02960bfc21c822a87bb0afc26483e1041211ac133834b0a12052419c822a82b3038c0bb81790c6e18c4522856b0c8d048621c830881c705dc4d78121020e038c235854881c705dc090810702fa1f6c15989af135a05e40ac88d7003e0814131854b0c8e) (ReplayFast.packedGroup 6 0x5f40bb805f006e041c3ed81fb0412238c1ae857302fa05dc02f8037020e1f6c104835d003a05e410088d90ab60bc430082b9022a2ff41468c1a816b017c01b89af070a017c01b89af016a04ce13382b681eb148408b40b582fa05dc02f8037020e1f6c15989af0a4205b40bc85250bd60bec89d82ff0c9222743ce8a310242244405a80f502660d2c2638135098622d407d8279124504ce02f8037020e05dc0be87db056600742a385010b0a0d7409982f10c220ae42b8857308ca2472099c17700be00dc08382b3003a151c0bc855b038e236207ac16d006e0acc89d80b50bd619440be817700be041c04e87da816b05f40bb805f006e041c3ed82b3003a151c0bc83db07c222d41ae85590aba0bc44a688d8806f017c00e817d02ee05b40bc817b120e21043fb8133016a26fc14a863508d603d44b981370c8e0b940a68a45006e15b4519403782da017c0bb890702fa1fdc0bd8841137e0a5431a846b016a04cc0bc801d01ea25cc09b864705ca053452284f1006e151c1ea807b029208044ca855b05e2132439e879b0c2505262f58651013903d60bd8841137e0a542358635016a04cc0be87f702ee241c02f816d01ea291410483e1029a05240a382e105ba09744da8549050d03d60bb890700be05e40ac89bf052a18d405a8037026605f400e854702da05e407a82fb03821e7403a855905e2132430940f582f621044df829508d618d401b813302fa1fdc0bb890700be00742a3816d02f208040fd8995136a03d42ae857305e228b432384c90c260f6c2788736816b00dc099817b108200742a382fd04ce097c14a89d5016a16842d182f1147602dc32b40b582f62104133829504b60a1c290826e806f05ec42085210b1e00dc12d8267050e09bc14a40378b1e05ec42080b502f6210401b838588d60ade4df8294806f05f43fb82b7132a08040bd884100be14840bb81790a4a0e1451280370a0a131c2618461116a28ec13cc015227d00de0be87f702f6210415b89950402163c0998177120e017c290816d006e06543468655003e026c4ab80f704f2051c14a863505fd0ade2c7817d0fee148418a80f505e2070410289570a5e0a542c9817f13a9070607a82f102fa1fdc0bb8907003a0adc522855d145a0f6c0e08651013a01e403d85d4838303d4178817b10820c54187868f038208d44ea42b78c6605f43fb817b108205dc483805f0a420c540b683dd027714bc14a40f5826605ec420801d0ab6157c5228a2d098e03d4347813b016b121405a89d481eb05f43fb83e1041200742a380f48267017c00e82f705f20aec15b8133057e26544ea8a490ab6291424b817d0fee0f840bd88410a421184233846b1476266414a449782fa1fdc0bd80171081125630983db0e6d120e2ac89a288af0f6c30d863f070d02f602f8457103600744b9858f0a8e05dc0bc81370c8e120c2cf85a1114a223c05e8b59092601f45a3448382ee05e443082e509ca24fc4d184bd0906182a22bc01d12e6163c02f854702ee05e4085810d026e191c2f784e305b6115c43982b50c1a120e49a879088af05dc0bd81791012167c2d0886910ba02f45ac422d82ee05e402f801d12e604dc323886d05b226bc2c7816d0506269c148859f0b42230c448825f017a44ec890822c86bb05dc0bc88c9020e24aa14ac05f052a291a178c05f02ee05e4449429582ee05e44dc428780be05dc0bc89e311de042444a41298e3a189c2ce405f82ee05e4094801d00be05f40bc83a703b601d20a9c3c906f504e6104858481eb22742c240e384120f84342407d809a0e6c1bc405f972a003459a401d82ee05e4094817d061e146c071807d050e05dc0bc812901c6017c0dd817d175218945c6806d009a2e74000801c80bf04e402f80f482730c3c03e851302fa146c18381530bba147c291813882a7038c0bb817902522ec402fc62501c605dc0bc812900be2ea41be8991009a2e740008b8d003b14fc00e8bac80bf01f4071817702f204a40be817b00be1fd43db87ff0c1e1f1c0a98bb080bf0c3c03e80e302ee05e4094817d0a36017c143c51f176203d409b8139827217a42f087fa82731fe42f78806826f144c183852281eb038c0bb817902522ec403e8625171a05f43fb828f1721017e07a80630c0a017c048c57706f5017e02f86050c4a05dc0bc812901c62ea45c6853f173a176c38586b3035607740488af90e2a2e1a048c17702fa15dc048405f8c4a01f40bb81790252038c5c6828700be05f40bc87c5175214fc0d686a90eaa04dc15f8556826f05f40bc87c5097e05ec3da84e5172206b4357909904460f6405a82dd019204da02fc28709ca177403e80e302ee05e409485210a260c540be830702f60b6402f87ad097e0acc09c868913ea1b4c31e8155052a125406383f1175a115c129913280bf0a1c27285dd01ea018c312807d01c605dc0bc8129171a05f402f8b9d00b618141bd8b950ae20bc425f82b30272125c31e868885e30b6427285dd175214fc18a817d02f20c1c3e8835d092e1cc432782f102a90d765d4817d02f20c3c28d84bd09721f542ab87cb0bb21d642cf86eb0fa614d45d2405f861e0c6403e80e302ee05e4094831502fa149428d830706c60eac0a9805f097a12e424187d50f961ae40abc4230bb1017e0a9828705b213942ee807d01c605e418a817d060e)) (q (ReplayFast.packedGroup 6 0x5dc0bc805f003a007c4b981370c8e00dc43084e502fa1f142c780991036099c23586350a8e05b404d809d1152027c17c820110fa15742ad88a1092a24fa04fc17902da206c0be87c502ee2184272809d11520b9408b83db020e120c450409d84120f8408b409b82f2017c00e801f12e600dc40d84bd0972121c49f88a50b4a223c05c8b58803f00dc02f80b50212206c04f801d00be00dc04d80b5021205e425d88a1097222940be87c5003e22a41f082090132206c133846b0a8e02740a280f90a5a19ea04fc17902fa005c3e2409d82fa05e43e283e10412148428d809f08721da42f2852b08660cb444f409b82fa05e401b805f016a04243e2801f11520f8410484e50132206c133846b0c6a05b42848339002e036404f401f82fa05e401b805f016a04243e284e50132206c133846b0c6a00742a3817702da04cc00f88770136142430e873d0672192c3cd812110fa080407a88a10ab2027449f88850bc20d2c32382e10ae6221a090c13302f2151c2ad893f0ce605fc44740f582fa05e43e285210a4a08040508389002a00841908361113d0276099854702f215742ac88850c2224fa04dc03700be02d4084817902fa1f1404c881b04ce18d400e817707b60f5445088a30aba21f42b882010c8e0b9407a8106803f007402f8037021204cc0be81790f8a139404c881b04ce11ac31a817702da04841ed83d51142228c2ac893f003e178404e401f821205e40be87c502da206c272813302420f6c4508559127e1574442801f040a151c0838611028e1e5c04d80f8826705e425e84bb127e15644504121803e081408bc0d90a120ce404f410782fa05e43e2854702da14141ed88a10aba1564442893f05f61e7430840b582ee05f43eb805f003a05e405a89bd040207ec46c88dd0aba24041ed8573020d02d601b817702f2218425f817d0fae026402f881b04ce18d400e854702da02d432380f5020e0f6c1f083d512022424481855d0ab215d446c893f11ba0aec30882e30a9d041e02f803702ee05e432380f509c6218425f8099103611ac31a801d0a8e05b4187851b0e7a1e6c053893f0c0a146207ac30f0a36177428c89a2817b00841ef8664816b00dc0bb817910c212fc04c805f103611ac31a80bd02ee05f43eb852102da14944dd850906721e7c18480b4817b05dc02f8037103600742a3850309c2240c2b8890902ee05f43eb85210a4a04e43b4876b02421e7c05ac1e911fd026604c805f006e042c0848177137e242a04cc05f006e026418a8521017a14ba04cc17702f222ac0868870806f007401b80b5013103660a2814b142603e205ac17902fa1f3c10081db110502660bb8179006e21b40bd881502fa1f3c453805f020e02d40a2809905ee0ac41578883112203d414a846b01b203e400f817f10f503660bc8037016a05dc436817d0f9e01e4446807b117615f4453805f0c8e045c0a582d9077102660bb817900be00dc08380b510da05f43e78079111a01ec45d857d0c8e18c40a288a705b205ec40a8521062a05b409a80d9052a04cc04c809b01f2119c297859f11850366235826701b104d60bc803702fa1f3c0bd80171029045e0bc817d006e1f3c0bb886d016a017c0a28107114e0b640bd881502da0c3c28d85dd0506146409b86470c6208b414a846b04ce026404d801701f102d608380b502f200dc453805f02ee21b416c817b102a05f43e7816d061e146c08b85dd0506146409b86470c6208b409a411782f200dc0bd881502fa1f3c00b8107016a05e401b88a702ee21b416c817d0f9e0074290831502da027c21c813b052a14bc099811712e6224456182af05fd04ee0bc817d006e1f3c05a817710da05ec40a8315060e097406380c904a6226a099c17b02f200dc40a825f01ea2242083c0b502f200dc0be87cf020e04ec099809e827705ec0bc881502fa005c3e74133826605e401b88a705e20ad4319817710da0b640bd8815003a151c290831502da198c21c850705fe1834133858f0275041e01b817902ee21b40be87cf00f622ec03c888d00be041c3238133016a229c00e85470aea152c34d835c820f05e40bb803710da05f43e781491176041c03c857d1119041e01b817905e2041c26088c302ee017c26288b5114e0ad431980b510da0b640bd881502fa1f3c0b689bf052a099c2f58651013e005401085df116505260bc803705e205dc45382b50c6602d443682d902f620540be87cf02da01ec4df8135852a099c0a4410785e2041c099c5dd0a260c1c0bb817900be0bc401b88a70bc6148c323410782f200dc45382b50c6605dc43682d902f6205400e854702da18443ce813305f502d60bc8037114e05f43e7805f07c20f541ae856d117502762b88646806f017c00e854702ee00dc4d78135029a02d4179828b137e0a54235809d05e226dc05387970136041c05980fa820f017c01b810702ee05f43ed89af026a053405a82d711c60b540ac88f6813b017c01b89af020e04d40a680b5137e0a54235817702f20b6c32382d711c60b5447b828902fa1f6c159801d0a8e05b42b9835d07c2070446c855f122e131c0e1876908721c4439e809d070e0edc2be891c838705f40bb87db07c204e20e0c3e103861aec21c80a102b3005400f826b11ad05360be817700be00dc083801d02f218dc319835d125e15642ad8074826b) (ReplayFast.packedGroup 6 0x156e11486d88087051414680428ab3003471742d987420b622aac4171c5d1526257807c813713f404640418136010229ad0bd0cf114be0068e328a5b12bc1bc45238922431228cc53f1f41142e29e850a8a2b123c0974511836a09ec3b1450b8a7e38b2284c5c5088a09021eac28d07a914160f28b5c8a070a447e345018a2a14741d582cc89ff104c1fb44f19c8202b46f240e5876a039434341f186fa07f206ec1f101b9139605780ab1d75138e6f180ad1c5d13866f080ad1c35136e6f180ab1bf510c62188de089a33a840568fb0898f3c240568e8686c340a40578f0c81bb000c00281b901ba09ec61c41d9820a0d820a4c3810a52421c0ec83f3029113161a380fe897f39dc0568df0897b39dc0578e08897702b475344878976121c0568dde8977041405784868973380c0558dea892f0ed40864495801a380a09eca9b0ce204f2243cded015638120b3c4ff02cd12161d6867c8907103c4c0446781fe439c4c044658a761a8a22bc2430d421b2409e442f882210ba10ac215228110c60558df8827b001409e442f881e38d220dc28f213d0ffe23a847920b10f762e2844b048e0ffa141c22905050bde00282f706f50f6e225824701a90f560f29162877f002c0068ca8877312bc1bd43999df614ec77c42f3875a0bca102c0050732081442a43b79f763c4c1468ff2871f37c429f8de28713028c01e4387814601b21c2cde5015637f21b3c28d03590d96121818a86c3031c88c435d8dee1c840e3434b9c1202ac6f8432f9bde02ac7034323a0d21e82184c359065d0bf6688800d19490be6051800320b2026604c804081fb03f401e42f78006001405182e709ee0232173c003000a0b9a179c1dd21250bc6221834085cf028c849808d05cb0bbc0b340ff88860cfa07ec0fd01fe11f402042e180da01c426d914a85bb0ab48a1852108a90b661d4831e85ab05e437341298c1214ec09442b989ea12d2102c4d100e50806100853d0409045e0b78116856f18242f942b5a1720fd2158c51100e50a564e9858685170b9c156413b871e04ea144c5c504810a1e12386d885070a3411142798a16143421942778a2e1474219426f93a2239c065883084d709ac47580c9106509ae06780cd1031099e562800915e10976247836e84a74394069422d8996134c1bc42058a8a364a100cdc90a7e363a0fdc04d077e0e3c1bb41e9815a34b20e3c34103870eb4384837a838312a44a980df81be0dea0acd12301a505362188515085d04f609e82248297110c4cf41498a7a0e0429486eb0656043419b81d8828f12342a090c4827b063413d81dd037104ee1cc831e82731dc42cd4137826e150c29f8dda826b013409a41379b2e14ec6c941358952254c03e83990e3d04ce09881bb00e504862a283bc822f18c449c410d8a7a1ce2085c049027904261748968820f25bc1bb40f9803a1a9207ac2bf0cad03b6002894881c701344bf40d98a8a0db2053c4c9014d02f626c80ec816b254429c409f8f42110436e409d890210d4204409b800e00fc055809984ee03fa02fc44b067d00de10581f4803f076c0c0401d82ee05e402f809d0c8e00dc00f810d0216026400e84e10aee219a04cc5dd026d007602f8037003e042c086817702f2007404e864705ae15e442d401d82ee05e402f8099006e007c085817b021a2024235817d0f7a18d400e8547013e1dac05a88d90562080404d8505097a12ec43988650ab21614437409b8f3a151c0bb816d02f21424308809b10e502d60bc817d02ee1ef40b680b50a120f6c1f088650aba21ba05ac17702f202f204fc09900be00dc00f810b02ee05ec0bc810d1012099c0be87bd0c6a00740b680b511b2027c05ec4bd097621cc2af8864813f017c0bc8177006e007c086816d013218d4085817d0f7a05ec4048267016a2364235801d0a8e027c439855b01c621ba05ac2b104020bea04fc09900be00dc00f810b02ee05ec0bc810d1012099c235817d0f7a18d400e854702da0ad430882fb0f360824100873d10de23641ed855d10c9027604c805f006e007c085817702f605e4086880904ce11ac0be87bd0c6a00742a3816d0bde138c16d809d10e612f415a86110f361e7439e82fb07b60f84100886510de157446c409d803e0b6c01b84e30bde026402f810b02ee05ec0bc810d1012099c0be87bd0c6a00740b6809d097621942ac855f10de236410482b10f1d027600e805f006e007c085810d01360b6c27185ef013205dc0bd81791012099c235817d0f7a18d418a816d060e17d42849125186e188c2d9885f002e03e40638252813705e40be81770f7a0f6c1f088650ab221ba00fc0990c6a00dc02f801d0a8e05f40bb816d02f2206c235801f0b1e25cc04d8109097e1f5c09b864709c6027401083df017a02d439e82f904021e6c30988d90ab624fa04ec03702ee05e402f801d003e25cc04d8109026e191c271817d0fae12fc2c78099103611ac31a854702da02741ed84570e7a124c1b283670f0a17441918c4e813b00dc02f809b021205dc47f881b0a421494480809d013e0c841ad40b582ee05f43eb816d121226f41f08664813f05dc02f801d003e25cc01b809b021212fc2c780991036099c235809f120a0cb461d849300fa309a04fc0b701f6106c3928676813b05dc0be80170fad026e02f8037103605f40bc87c5002e))))) (q (q (q (ReplayFast.packedGroup 6 0x340df8187006a1a3471f4261800a0ac20dfc00d006a00141588e44830f00d40c38664834b00d43474187806a00342f54035801a00d2088c5610ad617f201ac111006a061c0df81a503b3151470841bf806a044470c4187806a044470c85150c0100d601a81d90222061c0d28e710a8a38da0d2c0fb0cf618da0c3c1111ce214543244111806a04140c383f10c7e04442208261034a38441468e1d068e0a5c2e8840b1c3e185415c85ad0b4e08dc11982310ba6253c2f380b108fe288c0df80ea852f0d1c04f41a584c200d408884411c3a0d1c0d28e2084c300d408881d98c7e0764718822f868e1e84112c6f30dee426410eca9b069106a622081a883b3193c3bb832706461b0a088c63f030e044471b85d1043a39fa088c63f0222174471b4111806a00147418e7b1cfe103c1a381110e321c5c834907b06560cf20d2c40f0dbd00d633e8e2b006a396c2a286ca806b385c33e8e2b051a399485a8035028714fc73040358cfa38ac73287770d92431c01a81118cc60fda01ac67d1c560a347328777048a1b0c82986790d92197c3b9800b030e000c002840b081e398c30a85ad0b4e0ae411982310b860fcc5a18ca51a72179c2dd8111079200d43108143055a17fc174809481f7003407d8e3d034a38fc7248689092215143508e2703b2384a0d2c00d01f638f40028e4909221a840d28e271c860d1c87e848106f60f2469a87431c25069600680fb03490766125818b031e1e920d2c005167e25e207dc00d030e03ec0ec84430d12124435086c90ef208bc31f8225098a1bcc86081a4845f15140ac8e18844b38c42a28e6a83b303ec00681871cb639941238003056a236c73086571c2d03ee0068187070a110c07d8347098a267c87e84910de6120435086c90ef2430431f807d034a14fc0ac8e1e834b1b4471b40fb870a003434484910d421b2407d8e310a7e056471182470442089c22e8e7882b3090c0c681a5044903ee1c281d9001a12443bc86c90886061c00585dd033e115c7118247063617042df822105b60abc13082970dae1b5451886cf045e120c2e3871901f605621c2c00d000a0e1415a853f05623982206d09915360c721c2c1d91cca111412381871cca14a42f886cd08190cae4a0832a857316b42d382270b8608844e985be843b1a441cd86150ada15820c3c187070a0ae400685e4835306a41fa87190e42414c338821d0b29148e78f80ab1d9d0ae61c282b9001a0e1429184910d421b2418e8e248c3b27ac07d45238d0a0e160c3800d0a460e1471e86890a8614ec35145238a46187435cc543051e068230ec187001a081430e853b0bc2167629490ef08820cfc193866c8a4700340c385230a860a3c344840c8a47003415a852309221a843648e11063b090c18e4523801a0ad42ce853b0922115c291459d801a1a2415ac0050b3638aa10ec227043a16720d4c441056a429a080c101044e088c36186c520a641940d481888203060c0c2818f037604040c446a99d8a02ac78a46a59d9602ac78d461d8c3a0d2a351ce270bd7391459f85ea8c3b136c30e85eb01562cca34dc34301fd10361028e3d0ede3992102ce01015637a20c3c187040a0ae60068e4a840b10340c3810507e2003436585450a7e39cc740807d03b61a4410282b88c9f1104327469988820fd2342c00d1ccd198e240807c8bdf14fc81d440d830e10342bcc00d1c7110360c3800d0819124687790c701fe0c9c4c0440d800a2d644bc41878af2061c206800d0d0a1104724440d830e0414206853b001a1242206c18708191246713861d1c8910362488663000a2cfc4bc8e26830f17bc20681870a760034291c6011c21061e20682910922061c2088522830f061c711440d8d32150c20646998af2124414890d3020a103429d800d1c6e187473f45798af21a3e0068e3c8af31a3c34c800d1c56385c2a185788d1f00343478e3d0522398470b853b0af10ade29d82b68af342d47324355a1320d5411185790be51a3e2a3800d0d1d1a6614882931f3d187600285eb039e1872347cb430bd63982346c5450cf51a26221866d0be241a419380fe8d0b150c34c467f8cfe40dc2a28fc68cff150c2a08fbc8cf7123c33d90c48cfb00145a189788cf70ca484346778a2e0b32158c07d0736076c158845c8ce7085c0544665801a389a331d0c3132519860068e448caf117400f8655844e063c855464f856a1dda2f2c5e51bed141614685048c9718542d646499cfe2d542f54505848a1412323c28d0ef918fe002859a8c7b00142f581cf05a918063008e1e8c6f12e43658e2c8c6b12cc00e461d860e0c3c15381b68c270514088460f8c1a05ac7f0460d8a8615148244071800a076c00f803900e1180659b85ea8bdf150c365440d852212440069061214a426c86d90c50d06426411c840d021e19fc11145eb800a073c4b5457d848e15f22f4c003071117960558e0e8bc708dc07545e19c1a02ac6fa43b18b860ec22efc6cb1d19175600683848ba314fc36545b3801a38622d8c1cd0309121e2c384868b47124c1b745a18d5a088a2cfc00b194516762d8818a8b0f42f42c3459b92f2073416a4593846606122c3c2430db20dfc0c545858b5a169c13a894e8afb3a2c1218eec8af3181c11385ac8aeb1b0431386e48ae700347154571849639222afcd9f015e35922aec00d1c3d) (q (ReplayFast.packedGroup 6 0x1fe18a817d063205ec0c7819d130a065a03dc54500f10086000817d02ee05ec0d5882d0fd6237c3559069067a0d041a18021019600fc56540798e2a018682a8678808b05f40bb804500c201fc2bd82a880c3011403c81bb00c22ed45b08545177201ec5c3828d06ce1abc84c831b17b101ee5b08bb917822ed40be817702f218dc5e58bd9048e0f6413d801d024a120400187ed12b9018603c807b17ca2dc42a2816d17322f940dd8c05048601820b6c07b16e20c540bc830f06320c1c0bd8c05049e18dc12182dd1886312c222883b02da226203dc04500f2069c001800f00f606b4324817702f2049413d81e0835b069c03d8045001e01e42908513062a149418c8307033a0d7c2e9825708b606b40f0826705662d6c1468b6a856705ec225824b1076252c4f78a0f004a14c45734267982e0a345d641e1890206ec32a8912835b2d9c56a8bef04de2fe203dc00302ee05e4187830700f5069e022817d02ee022c2bd808c80f7007409382a280f301140be817700f20774045800f091501e60228c3f178e01ec5f480790d56414c0c4818f168e05f40bd800915c2003c01e407996ea06ec0d681a704f605f40bb8179011a0f8c03c41ad834e09ec00e84810356150c63183ad00f212b44ae8c5280f72fa40dd817d02ee01fc15481dd075a01ec355817702f2069c13d80790156049203dc17702f641a48298341031a10d42f14079973a069c1468c08808b01e458b836d178e07940dd8045059e076c62d404580f22c5c1b68bc703ca30fc18380370d5641a482986790312063c245817d02ee05ec022803d0686004419f8b75019a033c40b40798caa0c1c01b85130a4a0f341b68079160215140dd807b09020dbc48987030e0e09ec8299099035a2be41468b0a835b05dc0bc812501562bcc18e8b0a80f715140dd817702f2007413d81ad0d56414c0f0812700f602ac0c78af306ca2c2a0f0c01d061e0c1c151407b82fa05dc0bc817b024e000c01e826680f305f40bc817b00f20ed45e081e500f61f040b687b080f707941da817702f205ec33a807b10b605b60598b4280f306ec32780790caa441c3a280d911f20acc16b81e503c21c0c5e0906902ee05ec33a833d157605f40bb816d02f60d0c01083df15a20284022843902fe0bfc12f88e88cab0df44c8407982ee05e4444807910cd193e0be817902f61fac3dc87c903ca0c541878319060e02cc889436d8a2614941e68307006e0c540be817702f20c3c18c817b17d22edc5f28b07076a193c3ec87b903b601bc5f9837d0a7a1fcc370836d068610d4065870316ce414c07582370316063c012804515a9193e0bb817b0cea0ed40be817902f6076c0378bf306fa14f43f986e106da0d0c010870315aa414c01f80450022063c5b380cd03151936008803e8c932cec0048ad48917122c57043b38a260c3c28d8307076518de0bb8179061e0c1c057891912b518be31786359682002456d42a58a26146c25b82a48543144c0bb81790a36049c09282a10961122e0048b4687670a8c31a42a982fa05dc4c441d18a4a146c0e883aa8217122c2bb85fc80c70c840dd830700c6076c1d9862f0f0e00dc085863706420ecc25584a90f0e14840be852502f618fc183830f05520c5418c801111a6003418a8177061e0c641838af122262d645998b3503ca0a4c0a288dc8c6f0c841d987870c9a001c00886490c9e003431b8b3316861244358464f862a0c3c18c830711a51936190852102fa14940bd80030c7f0d6c01f410b854a18fc08580350c9300345a4463f803a05dc0bc830f060e246415142a5803a0c3c18382a48c6f0c541878319060e2d3c57891130a7e1c52317c00b001a2b1a085c5210a2605dc1878525060e007408582a28427084c0ce4621801e18ba216c4d3085918364ba85d288ef174c4a784770809180619a835a8bd705fc2d644d588da135418f45e78022039a2ecc4dd0bb106ce02581cd036517960e484d783320602145c2c909ad09be0c9834f116d09a6134828a84d71dcc82990690882091439787a083df09ac13741eb83de07aa2f0c4cd06e612da02cc05903690ebe1d78f5b1ec2104c70a43af8bc20ebc70d45e1882e10447c245d5a28215fa0b3c08b02ce023a26bc4d72295171e0018555080917062d685a708f616ee13a85d28b37108c20240df81be0de2265c4cb08da13cc18f45558aaa0cca2b0c00d1e650b0e161839101120dea2aac3350586101a272c2911e850b6e207855482b30b6c0ac800d0b0e14fc27242db84860b6c0068e2b092214b635086c90639056624886890d421b240ac45118a7e14d2272c2b51cc1131e27284c689b7255419a40f58c6603d2214c5430851131629f860c8907150c468445780ae14b21dcc057077110c6051864c870b003470e434b801a3842197c1850caa0602195c0590b350c9e2a2853f206507ae0f582ac864718542fe42db839a01642888828856b090c32b41878822386209ec04b0b3503ee208840f1cdd00d601a80fb0baa003407d8035056a061c25c832f0bc20d1c22084310f4209144cf86f7027a151426d42b5806a03ec0068204856318542b34187830e03ec01a85d4837f091433c41a59d9a02ac78e4187801a00d407d843101f600d431f84db04c20d2c29f834d0bc100d600681a5030e00d4002859b1c4e14fc2ce8e48830f) (ReplayFast.packedGroup 6 0x1ac64f866f0be207948298c8903160b740a78c9d0d96328a16ec013195a092c64d406b80160034035813d194101ae005800d00d6151429f8ca719560436348839b03b6038c1e483530ac901ae1df800d0016327c6518035021a329c0268159000e326c0098c8903ca0134005800d020209ec147828d195e32742578457025a01ac277410d80160034651810d1956076c197824519590b6e0a8848501dd0436006800b194614a4097810d0a2a12041d68c9d194a12441da8c9b191206c40a8827b03ba040216cc2a103090556877908905010286050869502a9079e0b981e682f70b040bd42d7809a05b20fac32d0599073e11485750b29019e180830d03e900be0178067063506d62e286c680c701540e78063036e06d40c28967041a0a8216ac2450ecd0b3e4b381ad03690b0e1da87fc854b13a415240a9857e18c40b882d30f1d00b61f6802d01510a9e15382ab05d206d2159c4ed07a21cf2156c17109921cdc05342a987ce01e2152c5b70c450a8616082e900ed041e1ca810684ff080c3d04269831a415488642678496112c06941a78846069a12bc3e500f1094612182451be9093e7498e9d08823a5a104c2db1f62104c71441ef885e3eda0f5c6b10cbe043a011c0230141079e231861a81d3004c0ad80e883c31b0c38c869683af1374168914a83a7108c00b41d1891a42320b5c4c502d6183c29e8fd2802f005c20241c183f6127403c4017802e15520d6c01703d506ae00b84d4834f005c2e340df802e037a0bec017099505ee00b826882f3005c1614177802e0b620b6c017038104ee00b813a82a7005c2124141802e074a095c01703ad048e00b84da8213005c0844107802e041a014c0170051042e00b86e281e7005c24d40ed802e1a02072c0170281022600b80888193005c2934079802e0c7a03bc0170559016e0298152806f075410c8180803b15141b840198c72043a00bc03702fa05e4842801d00b6005c16a8005000206040b680190a42144c18a831902f6067422d803f065a101201bc01d02f205f402d9085002e44c407240318a6e14e41f0820908d6118200ec62f0a4a0074095852102fa05ec000863e803b00c400e812305aa042c0238077161d00760be8179210a300401b8481003a09ec5f18031073630cc02682d50376441435790990a4205e4187851b060e05ec1518637168210ac11180bf01720314408403780f230b4018817d02f203245878037172a03cc0919130819300c402382d502462d04004878715b500de01b814500ef2d0403b817d02ee05e418c830702f642145f181f5177a079442d80b3102d01e6018807901da0324091810b806e05f40bc913105aa2e54023810a8247074400b40ed8a4a146c018807907560fc428984b3009203b4150801705a903b60be8179024644c408a801681930fc40bc817710da05ec41085210a362d0421580b7124501e603c801d04f60fc401b80190a42144c0bb817b18421154221884f124e032485d8c0080f301e458780ed20e618d20cbc18f12b101e60be8179210a01dc02682d5037600c41cd8c3307e200dc00c85210a2605dc18c830702f62f8c29f8bbd03ea308422a81e5088601e447080c9105d00c6018816d82fa05e403a806f0096005a018c17d02f200c20abc0531305042e0a28b0e81e702bc085403782fa05e4842817d02f2006401b804d002e01d45ba8049054a00045b38b33001a2dbc1d38b7b11b62e0201bc01902fa05e401b82d501e62dba085c17702f2042a095c17d02f2421401b410b8956015c09340f380b6005a072c17d02f2421402d83b280c7073c0c0406180c2438a01bc17d02f20b54031806e8037091434940198a4a148400c835b006e18ba00cc019062a006c056817b02ee079c2f3409382561b0a00cc5210a4a0d7c00c4045815a0086009906e8033006c056831502ee0c1c0bd802100020062010c177061e0c1c0bd8021008a09fc0758093003a1894151409381260cca03fd07d06d501ee1c98330808b008400d831502ee0c3c28d830702f609440758045003a265c15182a70666055c085404587f60cca010c01b02ee05e40568127062a0c1c0bd833307f6008201bc17d02f6193200dc31502ee0c1c0bd801b00430944075401b8a42144c22940178376011400d8017178e2ed45e08bb916c215145ec824708960f6413d828d003a2e1c240804f01ca2c0200dc045000a000418a8177060e05ec00cc25101cd005e02281bb0a261494183801716ea2d9c5b88545003200dc1e68af303ca0ed40104017862a0c1c12785210a26116c022807f000a00040dd8521062a05f40bb8525063205ec00b8183031e067401f834306b6006c0f7804f0766166c03d824303161a7483280f3116e32041148b5481e72f945cc854506cd01ee60288b7182d006e00d82430496305a00dc18b0d4243bc00d88b7067a0ed4596401b97ca01ec5894017800206ec0be817b02fe00f400d824302f600040be803d002e2b542a28079008e2b1200bc243002d006e290852506be05ec6028ad7181e2cfc1a7819301e500660238044802f05f40bd80190fc2005c413401982fa05ec00d80190f6501fe02280011812090c0b6817f00fe2d1a0b6cc57187e14840be852502f600f4570835f069e1cfa03fc243187e05dc0bc817b030601fc21a880b017e07ba092c37d1225))) (q (q (ReplayFast.packedGroup 6 0xc3417042bd801a3c4215dcf9d1b3207947a242b9832614da159c6170b510ab6199842d06610496029815700b60f242668151024a058c25a42a788821a1a11dc34704fd04e6207813904750a961d681dd02a10a8e2a1877c8543015c057816c851711041ae42738a7a1ba2092c013012900a6139802880df01b403781bb024908b600290d90892200c1168475078e01e20f0c1e101a5098e1498464849f090c10fd0bd0ecd086616885d8842314f418b420f8a861514812420b851a184a0fcc0091a2107de46d8fec83d30024647417b848605ea0f3c2a7036d070624c8078816b0d3c0c9862d01690656105820f05c101961a3806502d20cfa06dc0db018e15f20bfc47511f905f625381c081d302ac074403987da00e433940d983ca0ed40c490ff01b105ee1238f6282eb0eac0be41738a8a3dfa0b8c5430ee905be26684f506e612c405785e0815302341e580a8823710443d3411787920ee207ac24f01ea3dc42218f8681eb11142258f6881b73a141228e8a819f0d5c1ce8330819b002468040cb85d2019c15140a9878601e2053c2470571008e325802302fe007a011c64b0c2a169c13a85d30c2a169c158828b0646192c2ff80230a1a13341f8856304ea060410c80ed022d008e30a8023051617fa011c2b10c9618542d3856305ca133408d85fb058209ec011843504ea089c2a3858f0bba036c286845f08fe11ec4ba858b0ada15bc03b817b01da0bac0758181031e06740b884a9080a0b9c0658033014e02a441c8897140a27f405b80f4815302a46a7800d03d102a60c5869f2132087c75783b51d59029e1698209019a05bc27580a7015209147578ead076a3532054cecd1da60ed46ae40a785a6029c45e88bf101e21fc444863305be096c15e81f9224d029e05488491096029c8a382de815302dc12d8a83150a27044ce81f901510336066881f10ce02dc48d40cd819a21a4439887510b2202443184c10b6e0af40f340cd819a249405b8822819b139c31980a7055a1e441e89125054a2452065c0cb019e033440f881d101205cc41140cb901605d427580cb06c620dc41c883d0c620f44156417591e623c447d817389ce0f4431982ac82e3133408bc39b0965036e32586150b76169a011c6150b4e192c13a85d30c2a158c3258023058200962b585fe8047192c30a85a70ac60b9430a85a708e211ec23f845f056213342b1864b04ea151c2c785dd051617fc08d802300ee15b40bd82a105d600945478a911342270c531884d11822a045038921057e07e42648116804b0b0c06d8025118a231c45888131102222c45c889910d60af40fc811787a2096c08b402582e202dc421885310a2211c318860b05661e6a011c1f70432084410d81750586008c53489a510a225dc4628263004a0aec05b8194804718cc30587970f321e7432286510832008c409888110f2222c0b982bd04c60bec17188c6804702dc42187bb10560f7c0114175951e05d454889a112e2270c42688c10c660af413182e30a9e029a172c275064625cc17682c10b1601da161c4c30982231206dc4190e46036c892879b0c1624a42a58aa085171854130c56b0ac507ae1ac833308f200fa0e5c4a906e904561c9858d00f50176214829303d500ce08a90731a9215447488e9303963a54019800100963a341878343066201741994075928a0e9c22e81db003e0d5c1ac860100720a2c03a40338aa23a4408a800704c23a6c4a28033003d098608a90731a92072c74a8e930a7a09841be82c284c304542a88e911d2641cc6a481cb1d2a0ed420a8330839715441a98e90822b0eec08a90d91d2a072c749811506660d0c0388e9b21b23a5429e833506fa1fcc6a483590b960d5c03c82611d0a0f2c17242619d2e01c474d811521b23a5429e833506fa1af20e5c003029e01c474d853d000a04547478e8506660cd41a1837d1d261fcc6a480a30bbe07340e54115822a04f474641159d26001408a81071d2904562058545022a3a5c3d38e9c822b000c0a7811480e325141d3807080bb460402e8967070600fa08ace850d963a3a071c04d003e09842c480e28213045408487408777154474842e5809e028c0078359011a057c03c408f811a0b9404743b3800a074a1b1c83f019e209219bc3371be63afc2088ed6866f0cdc6f684171d750cde209840f1bcd079e1e8833709ce05cc31981e70bea141c389872b0c220ecc22685dd06c60fc425842df8b6e0b7a1d9c33707a20eea0bac17502e21f2a104c2511bc907be10481ef1fad0b7e16f843e8757143c28e845487430e2c03c4377868e017a1b8c05302d90db6210807886d71e4c37240bf8522124c1b887070c72426408780bf04450d9e0ed83a105610d961e0837681ff03fc1a18733130107462a081d086a70134083431f8a820ed40e84319863233cc29f8d248633151429e8cf6862b0d1c187c54507f90c1e2a1893c836707340d9827b15dd072e0e582e085ff0d1c3d042dd80ea159c8a781d680d7002c006813d194201ac16e82ff05ae329c2a28ca3193e161c36581210603326c64e80c319110bfe006800b00d6328c64f813d194202b40578c9b193a0a3465690b5056a14fc65542dd801a002c65782dd20ca04f4650854320c10b76005800d05ba076c65581bb027a3284882828f19450b760c0818f001a002c09e8ca10a86) (ReplayFast.packedGroup 6 0xeb41ed417d82fa150c29f903082fb3ed429d8fba827701340be837906f60f1409d44519c7e1514713439389de3f2429f903e85d712447d7853f203d045608a853d08a1045628c900480f701ec08a839305d618021ccc3990a7e150c797453580aa16420b6c3b507c2027484640018002000c0b6447d8192201216ec03905b9101621190d8861b11f41af427584521ada064c00510060e540648378823b0eb408e4175884605d42028403066a02bc26684b70a1a09d20bac423061a05d413a449f814a0b82096c49f01da04b21efc1f507bd14c619a81f5884e07d2293c5450a7e411a12ec25d091e1be2209c4430a5219b4877852681f7102c01180fb082504ce249810d06fa04ca0f8c1f10bb5149e205869b066502ee22180ba8267001414984290266043a292c00b19e113760058d22889b113426e8fa080db01b416482e08a430d3c39d4469846616b21b8c22d06e10966211874f08d2096218bc0ad00a505d623883728183123420c40198e0e030400c405380a641d2093c17508b613f409342818cba196c37887030501072e1c98947062e143c0e541c387261d3a08fc529218e110c0e1811e80cb14a487786eb00c9147e871905522711476390870c8a37054c2e545158cde0fbc2e744138826393a289c00d1a5d14460f281008a0f161c7614269848609a2281c28f2129051e208814689e708a470c43d984860f621d4c0050146076c22e81fd00da0ea48a641c58c7a0712277c5450a7a3f5210ec671043904fe11b80ee825b04fc09641738a8605ca276ce3f09d700347f343b1848e1b641d8824089d3337c0048e1889bb15142a1900a89b715142a1904a84d30cbc0dd826889ab002470844cb8cca3e72264c00d1f7113160068e368987002469344c18012340a25ac1bb0e2912c60358d130012393a253c50b1cd912760058d26884b1094681449b9a9e003469642638926098a24ace25001a3d92248c53d0a8a3ed2245c06b199200246ff448580d60fec677447f80d616021ecc3d903760cba1bfc56906fe1b6223ccc8d001234d223ac245065d11ae66c80091c25118e0358cff001238ea230cceb0012389222fc00d1c450bee24982fa8427060c109818488af15142a08fba88ab15047f1445386fa111a228c5451f4911362a285411f5511262a28cfc888b1b24358828f0d690ffe2da859887f7002471441cb883a072a18bc41d05d50c362118316832b0c340ca40bf8a8202fa06fc0ad01bd0e2e1c5833483d301ac0f442e789b20b9a1c8c391066905fe269817e82eb0fec0ba410d8a82168a071c0e30219097e12f861c84a7111405dc0bb13360fd405c825287bf000c1ff41e18de641a42f681e086db140417c816786da19dc1ad40fd814603f4181830b02ce0f7c170443fa0e633fa21cd0731a010f1e24783c6886f41cc6834431814603f2027c04f20e1104e2058413004640821ffc3ff05f110be7fb80ad1d590ee60c783b8885b108c2dc4425801238fa210c5450407080c15340df819e0b7c00b841d01bd06be2a281ae883314f41e343db828a0f6a064c0c908910ae61a782b885ef0f2417b41c78a52431c8778441038d0bde17b9072882f00246764415895205e2174c7210dee1bf2116c39505d208b20bcc1790435079e30280cb0afd073e008880480a3014483a4169852a05a40e740df815a037a025c04b219902f605e81e6881b112c13e43ed874e07f21f2c4430dfd0f8e1a187f087c31ca429443df8376077488643c7878e43121e8c18f0bd10f362468147078f102c8478334878735d48398cd4843f091410f43c1869e06d21dfc54108821bfa1ddc0ad04a90ee61a1843081ff431c07f400787863b8c0038f291e023c54112c22503521cd43d0400787860eec7808f291e2a0f047908ee3048a001c744844b065e3c8c1df8f2708461db43a780a706b20d5c1ba80bc800f3c047948ee3048a0f0c1dd8f21015a0044003807520e6012c79283b91ad50f0e701800d1e0d0f0621a8f2307823c041e18f27077e3ca21e1c4951e0e3b8c7808f151e42108c091801704b202b437986f7081a3a221e0cee31e02091479443bf852a380a1ddcccd0012380a1dcc5111ded0ede29e90a484af0d6412b42e385c60d8a04cc099007d0eae1228db487470ed460143a1848a090c769439d82be0232151c15b0115094614782a2841309442b88208872f091429a438d851a036a1c1c3a705990bae21081c100f20de4175800508110c2620e830886eb03cc201427586e6174c185827512f50dce2d583730b4d0936009824c85cf02f4173851e86cb0d947cf85031de90d961ba836505263ffa1baceff051e3c7a1b9c2cb0a3d086e2118402842b10dc10d821486db0f9c1ad436585220a347e3436388da0db202bc0af00ad026e27c809a86bb091c14a43178b0a13643a742a988461d3c3b082a906650c3e1cf833084af0d5c03c41cb861e10840e58257066105e61d9874f02f21db2187c39107410bee14984832222184a175c4f309f20dd2174c05306c90b9e1658184852b0a5434942e58846008a171c35706610b7e1d1876481bf01e407984510811015e02b84ab01bd07a60f48d3685a701ac65b80091bcd0b46168904d0a863f52168c53b0a7e3f620e0c4a103810b0e1cb838d00f10afe1db82bf05260a3c77e42bfa2363bca10ac437042a)) (q (ReplayFast.packedGroup 6 0xbe407e851706b502d66cc8075801a34d2016c0b508ba076c03a83a7128a0c4c8a7814f0f2a00b205ac7610a8a064c05a87610a8a08e40028003015e02b411580fd11b6100211cc545214a0f4c09080b5002a41cc00b84370c16100420e830f1b4e102446d85c5086a00443a885be845702b405780b50a8a3c0c75a817f1b4e079414083b50e9905fe05680af000600143b080a3059a07ac04c80a9061e05fc12b84fd0805086635887530dde1c52093c40908b6049c27d82190bf9064e26d80f7808a011c3ca80fc816b04642a290a50c7604843b083f101ee001405780ad01fa02d430540fd8a8a418483282cd01fa0df40c785af05e619ba05ac54520c24194852863b1b4636a405a855e81ef046400a9073086e182c69a8da31b5218241c58da6804f03dc01340b99bce37fc0618d36804f009c05c85450b0e42942f8909920a60d246fa80450c3502e601380090a8a04842c3837f048a325c0228cbe804f118c0138e3d1946183c0228de51c8609bc7244027804e00242a28d091a16340468688db0a52341c18590a50006194c646863b002e01142058cb50dca02e41334027804e03de00f845d04e2064a013c0f7004d068614780e081ef0b3c2a28587024203dc1479095037606140c0896703270c4c0ce40f79a8a01146fb40e18a8a0682013c0271c86009c0048d06816b111c0708428804f02d41f885450782161c36580f70242143c0138611008a37a2013c52921de0d3c290802709ce0cf207bc5f50c01009e38e861f069e064c29c82b90a4217343358a9b0cb2429484c858706fe0d2411c844f0e5a0ce461b822b01ee009a287cc89008a326a1e0c5451c7a328c72383c11c9102d616780b4881b002430e42cf8a8a04840048587214a4264167828f0b424252167cc99008a330205ac545019a103485285f10c7602d41678d090bde343a206c0091a1908267248209081a379227ac0f90966143c27a85d48caf41cc69e4655801a3eba31fc25300120c622bcc63f091e3312297c5790a7614ba328c00d1f59193e0068fb08c9b150c29f8e808c973aec0298dae8c930ef469d408b808e028c00781f3011505760f990928117022c0ae82e08c8b0034815463f927633e231ac635077a002469d463d8012348a31bc345078e104c2968d328c6b0ef4649463386860ab22f7c6090715135e03b812b09ad128e2a185ee893f04f424242fd80120bf21b1c0470282127c03b430f8ec2128c0798257061d0b8e171839f06c518c603b814109ad18be1a28d32865f38bc1128e3684930cbc0dd82488c5b34ec696801101be350c46d8d3e8c4b02bc0e940bb848602ea311ccbf0186334a30eccb91996030c64844458a8611122fdc5fb06bd186e0908d428c2334e41288e668c1f048469a460ba00e04846d243c183260f02300c1211a8117d66f980c31c1513fe24684fe8a5b17d46f1401b9d823afc00d8de683c3375c0618ed881ff090c22181e101fe14b22fdc50d08de12dc10d45f5818637ea2f9c5430a8a39ca0acce2f02b2378a2f4cdfd0cf638fa2f1cd4f0d96021c6b340659aae01946ac43998bce04de09b85430a7e178c1cc45e78b0e1b2c1de8d468bc7141482745698d9615a41de82451ae5083e22b820f1f5d11961f180e3209d06e67f98fed08ca3fba02ac055035a06e22f0c19d0301121e36584868a073b0c4578d4e879f038c0be43298a8a140a0efc48d051e088c86486c921120ca42534171891a0a3c11182650d921b14844906521ea129c00e81710be60f3c0ef91288bbf003c46d4437886e3682032c38100c90ff60f69092864b0ed44c7832507f90fce7dc853f205d04be1a3853d025e267a139cfad0a7e406a097c27307e604ba135cfb91f6209ac7d945d99f7e3eb40ac8ea28ba73f2c29e8fda8b970ef41d5c3ab06fd171e2c38eb88b77087414545b79b8e37346e581a91b8e103c6d6458b8b1636722dac1211b3515961d381db003e259c2b28037806e06722d6cfbf0a7e40e22d1c66b0b0e087476645998b0e1652193c3271f8214f47de45978b2e19ac1de821d1b85165e1a68fc48b2b3efc7de83c71dea030c75145718ae20e4c11285268b1b14f419d458b822a0ef47d045899bb208946e9458186a604522becfa11f463bc40678fa88af7371c1128dcc8aeb35cc1128d6c896b2a6c35984b515b115c62b7853d072608947ef456f9f9208947e8456d9b2208946ca45558d960ef46b4455199e63f2c7e8826f1d49153e2258ea48a6f14dc29e85412075146628c854b8b0e3a8a29bd0330a7640da28cc4ef1f3d1456043800689df362c1a28fa089b70ef46cd44a7891a176a200c3bd1b4507b60ee81f303da01dc200895e89233a7c2098f9e89131bd44b6447b851e0f62167cffb2022404c05a8d0a8537412c8209037044a402a0dcc2cf0372072414d80768863077456c430b83ca14fc28a4197830a060c0dd8196825b0c2c09643e9801e10c2129d10b094d08b61238252819308b40644389801e0e2207ec00f01f908561f4821488ab14ec19d4391876a42320bcc1c302f10e2e2e28489018a165a0bcc42302f20e2c1c881c106e611ec3b64169848a05a2224c54102d90f962a083e487c7136c22a8fd087b70f6c2a0844887b734a42a18cf281270d1c225809306350f16211874f07c60cca067c3b50d7d01ee067807a86f3) (ReplayFast.packedGroup 6 0xac02f801b01360c9c7e1855b048a3f1204dc0290056017c00d809b0a7a08042e98fdd076a3f7c0b483dd0975026e1a2837f048a3652046c34500cf0024645402b80be006c0158f9e80bf007c0ed83a705ba2512015c11509dd00a600d802b0052442c7138e2b0b0e18dc6f180451c5d00a601580470036017c01481270136019c00780a320e207ac156858706fe19ac2948343048a2a6c877833d075a424c0468ea903ba035c0c4818f0711026e015812700361662042ccf5078e3312033c01b0056017c014812700ce030c004857919e900a602f80290056011c3b08045010a003c051879503d60264166830f04ae0cb404d8402810b00240424067810a006c033853d0ba63a9c1378fde810b006c18c85871965017e014802b0036017c7d1811509220f1c0618ef080bf011c02f817f20e1017e00d84168053017c042811902d6006c023866b0a52161c54d90ef0b2a03dc00780a303d60ab41a1833d075a424c04681dd05de06240c78183030200a41c440f7801233f41e68cf4810b011408c816b0036019e852866b0b0e426454d83491d51017e08c801b1f4e3e947d583b7218213fc7d18761082e1e547788453059900ae0ed83ed0ac9006e00d805f010a117400f81db044e063c138823501fa019c27684b1056a00ac0a6810301ee07940c4869f2132088c14681a3000e262c043833681ef16dc6dc402b81fa076c22e801f031e09c411a82c909da089c25882cb058200ac003828d04461b0c82980a10a8603dc89c8dce81fb117400f8271046a0b240ed81f70961021602f80fd0036017c04281038c9200341de8dac810b017c00d80850206056c07e85870d96001c0f48e691cde37ac7278747086a04fc1bf41e98d96001c2f880a3001e011c0f482a3049a07741d681fd001a40520fed05320d20cf41dc818883d300342e3415b8036017c2764103810a017c00d8795000e13b436580fd84a6039e00682ea8157056c05580130be241a416d80ef01ce0774239866f0206063c4be408580be006c258405f80be020e00f81db0aca0e9c4a281fd05b9017e00d808300be021409380a1008e03f2093c571064d03f636590a50be2161c003909920a616441a48ed2810b017c041801b010a028412982010a7e411482185270a0a05a4057800681431b2c2c383bd000e021c6a94085a0e61e5400386cb02fe05aa02fc01b022a3fd402f90010676402202fc01b022a020c2c58ff5008a003c05190731d5e07ac17c83430be241a402f9008810718fc041801b0c69020e00d80830c7e1b2c00380c30b0e37ac0048cba8107006c212402d8a8a418487090650be2414c32d906903ca173c33c90e307220f841da823d222a44e4121823f051a137c041808507ae07fc05040278916191c0f4401b805a006c22e801f04e208d416581270592063c18981db033a07dc2a285f120a610ec09082f2803700b4013826101fa151409085870d96006c070827b02c20c2c19c86fa86b700346d5433981460472185ce01001a3c1200dc01b0a8a17c482990a5213204841a482f39b6a06c60068d428037028c00d41a583ba0a8a00dc01b0a8a17c482990a521321b2c070834904f604740d28e051c1205246ff41a58a8a0af408ec1b1023a093200dc545214a42642c3801b001a37b40a48df081fb0984013802d0a8a04842c386cb01c20a3c07e81a50aaa021c6a841a5801e41cc29186a511b6069207ec1210a8a17c482990a521321b2c2c3834901fa0b3e6ae80870ae90ae66ba80871abd03f600780a320e607ac31980fc850300240058e4c84c300b42a290a50be2048484c905304bb064c1a48c970012350a0c9c5450be2414c85290990d96161c1a48623001238340618df4805b00b422e801f03b609c411a82c90596049c0c981f70457048405a41f7808e0e1a0c9c45d003e09c411a845d0596118c093c1db074e159a016c0270a8a00b423181270242151405a800f214a43040c9800d03ee3fc20c9c00d1fd23fbc27f8ff2824f39047228e3d029238ea016c027005a182c3078545214a04848608d9f1b361d246d34113824211e2016c0270a8a00b40079073014607ac1568343214a430407e8ff90226236c7fe40fd8a8a418483285f120d2028c0078047067a0eb4849808d01fa0774058866f01ae0f42089cffb1fee3ffc27f8e3c81fb028c0078047212602340ee8113221a06ec898402d804e151401680fd1c820f1c6fe40fda14a418486090e10012341412e8cc6805b00b40668e3c80eb34141e68d0e805b030c0138545005a39042098de4805b002468284131969009e0138545005a01d422e801f03b6063c0cd8235059200ac11c856881ef076c1154075805a009c03a80f701fa021c09085450d96144c6b340f7804e00b403a80f681fb15140908587093503de07e802680eb03dc2a2812100ea049c13085870d96179c3168d6f015a05a46b94127815e12b402480870b72107409340f7802a1514090807501ee021c13080ad032509863658d7083271b2c1e1841b1a5d03de2a280f71bba11ec6ad40f78b0e357c20d8d2c80eb1d8407b402d804e00b40c9845d003e076c0c7819b046a0b2416082cb005608e4115807484730ea483940758a8a08e409080748473366415f851e8057053c0159130845709842ff4193805a048405a80fd808e41cc3ca8501015a)))) (q (q (q (ReplayFast.packedGroup 6 0xe7c19986670896092c1af85c104ce11bc0eb80b31131014e09e808500a601d405d800d203902ee0d08650810b014c03a80830a6e009402980830a6e021403a80bb026a03647e383cd1f7d036606c81211b89036614784452112431c06c8489094d03662888dba8177020c029801b019a02ea042c13d0109030615a82d2810b0214029867f00ea0304328858701c2058413d833906c9030632881f903421372042c01b010a0104029801b010a020c05dc63d0012346c0608d1c810b02740664053827a014a032c0af010e01946a7403983a6108c057833300720b82029c0750286014c04281470c9e003406c8fb880a7050c05d8075010a051c0068d8d0a820fc40298448810b050c05d808500ea068400685451b6e07942888269057e021c28141438176021403a8135010605ac07b808302d604840d08dd501fe1e0415c40b183ca056405841358106006c05c874f08460b9c30685a68177006c042809d017604d40a18147801a3eea0a1c5410c9e123400d80b902d2423209ac041003502ee00d8085013a01d409a81a10c8a00342a2800f0146011c00d80b9011640c40a180bb1d85022e05c845d03b608cc0458630828717440f682a31e2504d600d808500820276051804701721e5404e823901321d3c21182e708d217ac17040d98882087428e408581b201d4042800907b604d467e8c8b063e33d209ac135024232541e68c98810b036403a8009001a0f6c0c98cef19ea03fc65980c30109036603a801b019a03640228135801a115c0048c8f1a3222bc67740d9801a002422b8d19196e11ec67740cd83a61d3c2118761015e0e7c2fd833280eb04f403a8fff019a3fdc24680d9028e3f9206cc08308323fe2066c0751f3e03347ff801b01b2366c0f2813503a610f209ac3f1015e10bc17d8efe81b33e7c00a8fff008e10e43ca80a30132011403883df1dfe0d943a7876109260b9c0378469229503360668075827a01d204ec04507d101d60068074813301143ca80a3001e08e42808167013101d622680751fe63e7404e8fe908c6006c05c81d102d208aa04ec0751fe611342318009013a3bf415f8493026a08e406c41359f3a0aec1d18d9881b310fc022836c813b3e7405787950576366425a801d876a1bdc3858687013a0072058c3b501b101d62268009026a01d409a844d0036054c020815b010e058c090857c8083011c0519071001e07ac058800f014607ac023814300820d5c28d825682a7006c05c80831f464034807812102a61ff46cf8169875a0ff20b1c3c71ac9056e0ad84131d3d056e0908da907ca3532058c0b102b614c4198415b808e0e7c1d2807902c602a20a9c083201e006c1be8331066a0d5c0a981591b3e050c0fa415982aa08620a1c0490146003c1e5839c826b020c0ba801a825704ac2c984d681b303641f78744821712b4085411f8e161bdc12c801a81af078479640b983361e2a02cc5e500b220a44b282d88123396c6528e5f1cca14f410f40298a7a009200dc13d003500960e690a50cd6426454d84310365006e01280290036389c71583531c5202447178159006a073c242409186a638a471a80e31c6601340468e390a76418487a8091075a1d5c71840918cd20dec6fd848105220ada029c58709a100a6006801b0052014c1a98025011a07bc7d88fad03523ee2046c04d0121014e014800d004a006c1a98fb7079e156c1228fb88053006c01283530055009600d80e3003600a401280b9011a050c06b8587077a34e40298de88173006c012804d0052023405c853f0c9a39fc2dd80911ced02e62c386cb077a02e406bc035090d02e600583010c42073c696408d804a00a400d808d0a7e0d4c72a408d8b0e1b2c1de8353017100960148e45004a38f471d853f003601340468e41006a047c1de88051bca004c69a408d877a34d418b8e470412390a014c00d0036035c1a98273011a035c00d802906a6161c1de86cb020604d46d54103877a161c081864a81af0234014801b06a6013406b853f07e604fe2dd902881af161c1bf83bd0d96035c1228db5026b016c24090c50e96030c19b408d803601340468091826a12a404841038b0e1b2c263408d87e200a400d835302fa002404640d78b0e0dfc3658245098e36d40298ec0811b161c1bf83bd0d9609142638db50c42345a014c00d003600a40128fed1fde3fa429f893b077a120402d8d988053006c0128fed0a7e0ef46cc805b090212ac25482bf037100961a9801b8036009471680290ca90096014801b011a035c0f780251c5e38ac0d48e3681fb19ac10e8fb881af0234014801b07e200947148e2b0136076c23a8e368137094c71990610702002c8708ca1047a34cc839858709c5009601480fd08ba007c0ed8271046a0b04165809b0ac60034012820e813700a400d80d7011a00a400d809a81fb0234014801b01ae039c04d40d7801a3eda04dc55b048a1322046c0290036132a015c00d1f3900a6041801b00523e84716808d024e00ac7e7408d803600a47168fcf1f423ef47e58fd1048a05a414a80ad0a9d00ae2ad82451fa100a600d802900be00ac06b809b024e02347df8519078e3bd4004808719e10236014805f0056006c06b809b024e023407bc587068a36446a583c7010e358a046c01b0052017c01580d70136049c04640d784a618bc715409b8052) (ReplayFast.packedGroup 6 0x1144713801f031e392445b83bd1bca011469a4025827a00740128e6d1c7e142c71685870ba20ef46f584b9004234ea012c025005a00740148e551cf2398409e82531c661d5c4cf858702421b2c1d684351be234fc704815101d203bc13681ec805300b4014801d004a00b402080431c5238ac0978e30808714f42c381210ba2038413d8043061634e46f4828106723292021c53d214a42642f890530692052472b4041803a009429e801b0082394472e8e7507020d1c24b800b0d4e34f465483ad01720ff2020c01d004a00b40208e29013638aa020c01d004a00b409080410132010c69c4041803a009401685d1024214f42c383010a7a00742f890530082002c16a8e52808714f42c381210ba201946974041803a395c73284970016350c04c8cac804b00740128e61005a01041128e7e808300740128e611cf2006c73b81d3008612fc655826f1cfd00e60b886ad0651009629e802d00720184012801d00ce010429e8e2b02421e042c38d39040a41ca020c01d00ce14f400e83c7068a02440d080b1008102462c3852d01ed010600e801b00823512033c53d1c5e0484243865680c300b401c8029003a024429e801d0be242941a290532132097419740398072010e02181348073006c21183330e9e0e7c1be853d019a0d7c4ba846f0b4e16ac10d86070c2e08c42408039037619041b7403983a602bc1d9818105c206740528038805b0074722802d003a38ec71e80611c8214f40a44061803a38f471d84971a6a02642cf402d803a38f40308e450a7a00b400e8e431c7a006c1f881d302ea13c4021826f1945018600e8e48805b0cec720402b810600da00ec02b03b6018423a8083003a00b2030c02b01060182015c01d027a00ac7fa9035064e3ef41cb85870d9636e476286a9004100ae09e801d00ce00ac05080b3003604f405085710ade0ef405580a90af502ae1bf83bd0d9608dc1d0857b0156001a050c115014100ae00e8067027a05ac050802b06fe0914016c00d204500ae00d801d00ce04f40b580a1053615bc128857b008200ac061800706a2130a015c3a1225e1b0c829818b031e060c113802d0055028680190012012110419d899f1fcd019e09e801d00ce0284059c00d05d60d3481140a1803a13ac033c067003a006c0e9874f084610b402180ad07760e7c19980070aa20d7c18685c108de075c10d85f909820e8414689df112a02dc41a4067803a006c0b581750be219ac829867100c20d247e89023093a007400d809d0141018600e84ea80a702e40a085930c6100b601680ff127a3b52016d03d049e3b42015c93d1a510076016801d027a00ac32840378c2a008c22e801f03b600dc03a856709a608cc1188199085618c4286862b064617fc07684b2805700b400e802b05fa15142c380e1077a1b2c0b0827b06160ce41ad402d80a600ac00e813d01060c9c01680610b32165a030c01b00a600ac00e813d01060c9c03080a90aaa021c2d140618056007409e8083064e0ef42c386cb081900b600d81d3015a04f42a5801b03a602b421681a7010600b446d8ecb1e360a341ec402d8036074c056842d1d9a3c74121828d00c2370c05480091a410076015801d005a019c09e80b303b611d426440b3827a0034175826b0be1019e016801d0056006c029813d093e026403a806680ff00347d940758c2a008c0ed83670ac6107c2b580f30645019e033824501ce0dfa033cfb91fbe125c6ca402d80a600ac00e802d008604f40418127003604f405480668087006c05c80830e9e108c3b083b3085a0e7c199821506b2095c187837509f213ec2c286170c620c1405c813d015215fc06580f8805b020c00e802b00a604f401681270085019e1a2856c808704f41bf8009048a33ea016c083003604f43a78423076610b41be839f066608541a1835f12ea11bc2d385ab0436185c2fb8231090200b41d683b50afe065403b81f300cd00b603f833c803b00ac02980b300ea0074021800d002a151401683aa8087006c02380a3001e022c0068545008640a4817824506a208b41248f0d034a3af2021c54511b6161c36580e11d820af413d811c803b01d4059802b00a602642a2800d069a006c05c85451b6a0ed40cb81e5046618c4182810b1e220a3402190e31d821acc056801c80eb02cc015805300ea02c6041801b015202ec05881211bae08946e840bb82421622058c01b015215143358a9b0d6619c4058831d050a0d2416740b18a8a02c203ac083003615140e9874f08461d841d9811f085a02b410a839f06662a6c359835904ae0dd427c84fb00e902ce0158009024215141bf8193048a325a01bc61508ba007c0ed8563046200da03ac57f03ba06341c681ae805700ac21e802b00a604f47cf80091a0216d4054801a805701d409e802b00ea08ac2a2801b016602e403a80470132028c007808b0be241840f6906921c200348498fe91fda0eb417882111d560a8c77e40b388c601d6029813d0106160403a80b309de04f404185810176054c090833b1b4d02ee00d813d010616040d3874f08461d841d9814f042a0ccc1ac8257078a0c3c31483ad03cd02ce09e8417022601d600d805300ea02a600780a303d6011c020874f08461d84154839f010b0dd427e80a880eb006c09e80830b020024686833b1a0a01140d3874f0846457c08f8cb504aa)) (q (ReplayFast.packedGroup 6 0x3a6a023c441002a091c17486670ce2034c18d8221044e0abc0c1896307d618345068a0f0b8a1724295825f018a119a008c011008e3ba40268545027a3cf2026c4410d161c6483482a71b061c6c34190c7091e1dfc1888f3d075a037402840478a6a030c79e84211b050046008853d0e0a080c1e3848d008e36246b088db0a6a35da023c01101863bbc46d813d1db500e6013800f0f0600e402580470b1a3392025cf950a7a0d1420983c71b0e3a740618eec808f16340048e1e808716347c540398aca003a01ac03508d500de0048cea806b3d1c01a853d1e9e00d42a28f31004e018c0e28f531dba033c6bc4035801e009c19d800f004e0f1c2098eed010e3a72013c00f00363da409e8f39004e0024670835301063dd47c183931e963e1c0d083451f12177c6bf40278036386a007c01b0a9a1e240138f6308823d7401c8035006e0d3c66d8047214a1e9c860840b00963d64101870d1af63d940078042809701340e340479ec611042a2853f0a863d647af8f650046102c3af83ad0d21010e01188db1ebd00de2a680271ec61e2401c8035013e09fc205853f0a863d7c0118f64804f1e2401c854d004e150c2ce845e804f153401c8789004e00dc01a845f070a110417f899f0de614fc86083f50816104402140379f363e4411d853f1f2e198c02340278f1200e42a6802702e63e6c11d8f90804f1e2401c854d006e3df47bb80270a7e3de407d8296806f15343c48037070a04bc2ae4037806e00d201cc0390f11011e22090e905fd00e601c804706560d2a023c03906563cca01cc54d008200e42a68041006a04f47a08f3b052e0efc2058f43004604bc79e40438046387a020c13d1e6500e67be8f77030e0a5a01ac01b075e00e42678035005a3dac7b88f6f1c2e010407a80430e2e1c741fb8481008e3cd4025800b19b9011e29f85451eda01f47b340438c4e09d47a3402d801a00b470e40418b8a04e41148f468073006c7b08f631c2a3d5c7ad8f5d0e921c5c31382751e8900b614b8e228057378400480331961009e70c811b1eb10076051804709260a4c0378131021e017431c81bb0e0e07c200dc01d0656009c00d8e31008601fa00dc02d00560c84013801d0656038c020801b007216b42ec8035039e149201cc039004e0074195801b0056010411785588037009c015804100360074195804d00b612a409d837b083e15dc2018605086a11c413d85ab044e088c36190690e1e15ca02dc027003a0cac016802b01c614ba020c01d06561992016c66b0ce217c4829802d069200e6015801d0656009c262402d804e007419586650057009c00d801d06560134015802d00720d4c7dc8fad0b763ec403082d7054212a46c684d11de60de41bd403986a60f3a016c01d00560d4c013801d065603f2015c027003a0cac1a98f9c804f007407180270056019c01380650be2161c33586cb077a016a015c027003a038c020853f06a640b2013c02b00ca007402680e3004e00e4016853f00d2022c04781bf1536003473b828b1cc1023e00e80e3001a39fa045c01d01c6374c6df822f1bb101a629f801d0656038c1f882d7015a00341c784bd07aa34fa016c039003a006c013802b00ca01a404580b900a60c14315802d0d960ef42aa8d6d045e35ca045c06b007101a600e80270056019416b82a1015a179a01cc01d004e0d4c01580650656013407180410a7e0fcc1398db30b761414814836105ad009e032801d0656038c0138039012200e4045802b00ca161c36583bd05720a3c85a81b080730074195804d00d2022c0158065003a0d4c01c408b804e019400e832b01c6022c04780918a7e0b442518543045e1192047c08b005601941de837f048a002c64b408b803a0cac026804100d3041c1e740418056019400e83530b95009e00e80270082015c0158065003a0cac0718398804f00ac00e801b080a019419580e300ae04dc015802700c9019e29f800d1cf1016e82986710692035a015c01d00d2006c1a980670056045c0358065003a0cac02680e300b614fc1f9813f04e5016e032866b0d960874788402b80d60194034801d00b612041a9832b079e00ac0ee812500ca00742c381031d821c1475b4069803a006c030c04500c2015c17b406580ca0074071804300d214fc3308fec80d30ef405a4065803a006c032806780a60f240ae40658086118a030c045009a038c0fd805b0792055c02b84a9094212640e0841f06e6175c10984770466000c1b1808f060a01a42f0404386a60072020c0ad039d00e61de85870bc500b625780ed0c0900ae00e832b02020afc14780c30a0d00a619182ed12e5009605c812a803b00740148e3f004a006c084845d005638b41138e730be624f2014c02508ba089c0418109003a006c0158029005a0ad4020803900c238ac0218e6680c301942a0806080cb39f471c83151a89018603083b50eae39d40ef8e3080c334cc0ef8d3c8073115c71480391cb1010e0ef8e5c807300e47284041808e11741188233003e020c045878d060a083410b83630db6326c0058de6805b00a401281db005a11d400d80250056042400e8e3707c60ef46a1402d804a020c04c80450052009404180c08053007400d80250056007c0c78083021238f47218e2708a238ec7258347005239040a581d10cde17a411582a51bc900a600e80250212) (ReplayFast.packedGroup 6 0xdf42408061008e01bc00d80691db501be08680810e0d01a62ed90890889011e2cd80af00363b7401b80610b3602b40578423066a0df400d821b0bba133425b84f7090205bc1d981a7021a1c1c38586390d663cc474780470526077430980950069018601b85dd0766108c0bc817500d21db42cd83350b8202bc03040698846161431280370bba05e40ba83b300c21d3a031c2c7058206da030c6190179017600d8006806f006c0308e25006e006c030842300ba3d52030c01b080a001c00d8061010a00d4211806300ba3d1a031c42306660d0c3a7837d00dd0186034874f06fa018401a806300de1e0a031c405000d01861b8800705ca108c199874f07ce16e4044830522820c0c1a1837d06be17040ce846f0c0e07cc3158181080615fc0dd8481075a018c381870120d21d5419e80611ed90226199835f0b8225d430b85ab04620d8a042c3b30846069c3a783330ec2028c1cf8359010a095a034c3430ed90176199835706b21d3c1be81d3015a0ecc0d390d9055201743b080691d263dcc1ba8435013e3dc2034c343013a0dd421a808909fa06440348034813b01bc04e803e81030a4404040a980363d1a02dc04f00b5017e05784a502be440a027c05f001e00440038f6f009e020c7c9813d1e7e17447a8404f9dd602bc027803f000300041a240a7800205b2052c001050d02860008264813f00041d8409b80020daa04bc0010ead024e000823c81230004144408f80020552046c0010369022e000877e810300041aa407f80021b2a03ec00121b501ee000855a80f300048624077800219b2037c0010fe501a600086e080cf000484f406580020dba031c00106d10186000855680bf339c0048e2080b738840068f6080233884004801119cd001e2d98f5900b63dd400380831ef1016e2d98f5900be016c7bd405f9eee38640008f490e3a189c13a8f7c80b713a4028c05100ba3dd47a4805b1ecd0176003874f074e3de202dc00120c24194852909908260a1428a8e948087000433540079efa3d247b380070a8e010c7bd842303a61d3c05682e71d2a112c05340439ece001c7bf8043081613cc0944043800214a4877860906660cd41a1837d05ea06ec0c28227067e0ffc36c4007800204f479b8043015e001c3658f48808738640048cdf0ec2151c0e9801700861074187840905c613ec2fe405580020c92029c0010be100fe01a800e805300fc6be8d31000200d46bf90a521821d246c3402580520092026c0010a51012e2058229025100fe00d8d84807b00044cf40358002006c01a8d79015a35246be8d870896091c6c0827d133e36146bd8423076100d600d8d871b0200d46c281e30002006c00b8d3108160dac1148d78806b074c00d81e2800300d40004039851a1392000c13d003600040048038802b005400d847e8047102c01183ae806b038c01a403983b2386201ac13d000200d429f800b001200e472a403b86a63cca01ac039006a0fec000403986a604f4000800904a500d60058001827a0002013c407081209e40d5400180360002008c1fb072a215418481c0800300042a2801119be003c2a2853f1ef205cc7b38f77006a3d6417280df1ef63a5470c8f7d0896009a01ac5450b65009e1ae8f488023000429f8543004e004401c80351f060a8477440358a9200d477240278022000429f8543004e003c01e803f00763e640e58f60807f070c7b284a900461854191841f022218a4161403d9ebe3e5c20a803c8077163c01d803d811a3e5a01dc03b19d601ec7b2403b8b1e0232013c027099e000416b85430a7e00e60718f96806300347124027800214fc2a18005004e3db47b98f690736254a013c1050002009c6708ce9015a338c66c877b012632c2013c0270062041406382f6804f14fc2a180271b12360c6bf8035895201f2013c027006300342704027801a009c2258e22804f00340a28003000a009c1bd83ad01aa0d0437686f10de6187c32e85ed0102034404b80f104b600f401f818f068600c470e40278902009c37886830416384a013c70f1c39000666b800106963cca000c0111e72000479b853d1e7a0b7c02f8795070500060088f3900f63cf429d8f4306e2000423e401187e2003e00d80110072003c01d8027006a3df47bf845502323de2023cf551e62120c76e403b801e0d4c01d4043837a16f40c2403b808600d4008800f004e3df4220804700761a641fc8749081612047bd8333066a008c2e080b906b20d5c7bc84d900f218a409e80531e92181479b830501da1744003403b808e009c0088f7d001e3ddc0218721218219c40258f7b1e9201341138223044209ec11b82471d2a00ec0c080550392075479b8f790a7e429202ac233017201dc31585ff0c2a3de4852853f00a304f479b403b846602e40cc807701f218ac2ff85a506660cd4091835901ca00ec0b280ea809b003c0218011004e3df47bb804700963dec05c860d2182060c2d585a905660664213861500ee3de431590a50a7e3cdc0d68055053a13d2025c7170c4e09d47a4404780223862021c01109d200e61a9800e806b003c00883531ecd00460078083004e003c0088f8f00863daa008c039006a003c01380111eda14f41e38ee1010e14a48638f711d2603d412382410a1214cc36c85c30b063dba008c039004e00d4007804b0022116412a80470b1a))) (q (q (ReplayFast.packedGroup 5 0x3d5c00c805b009e3dc200ac01b004a04f400a8cd70067007401f8029805e001a012c01b000e0054015802900a641a4017803f003a009466d4015802a006c09e84d4802b017400a801b005300a40d080048063102c04d4021803a336a001c003004100be00180a6805b000c0e7402780060b5a00bc003002d00760019072800b125400184611ee600740028006803b00c41a98f648013000c4024005800241cc01f40038036003c01c8003005a38740288e2300b6112c00c803d1c29000e001800f001200e4030803b000e00bc013828d003a006402d82290506022c05086c50cbe42240dd9065030a259c11a82c9000a04cc026807319d6028c1be8093007d0076006847f1eca02fc00e805e804f0034020801900b600bc030813d004d00be006802f0082006402d802d027a3cec0238f40805f00340308007005a0a340198043013200fc1da802f1ec5010e0038043005900ce030828d001a336c00c8032807700e401d80c908fd00ee030800d00fe00ec79981cd00b100ee00c80490075018605782070032016c114802d015e012476d8353000e0c1c0218eee809b02bc002806c8007003c0018f310aa63d1400c8049800a16c44b080630469000e709800d1e8a000c064800680733d1c70b800d1eae006402d82291ee20294016403380ce016a016c02b015a003a015c01b0055009e01c8066804b33a41bb8ce28017002c66c4023803615240038027004600b4012808308fd00b6034802d0092133a016c05b081e00b2011c481095a008c02d807d099d008e25684cf010612b4011848107ee1c6c870806506fa076c158402781060184041806900de25cc01385b900463d6c23f8087009a00ca037c08305320a7c23f81db12ca135a013c14d04ee02bc013860280c312b4011848100f23d6a024c5b9058a11b425680af010601240ed845d00c2259c1898433025a08d2034c0830f11018630a832309f605dc088405f876a00fa028ce131c46011c70e404f848e01ea026c44300ed011e22580908087031c0cf801b006e00a600c801b009e010c03f800101c219c4014827b008e036c3498df8808f16e4162805f083a116a01bcf31000601347a380191c26002466c9073011e00a2001c019015e384c76e804f001233640388f4f04c63d5400188db1ea5006621180370bba018402384050e9e0df4028801b03a6048c05782ab000e384c7988edd052604342498019147501463a78405008e10d40308037084601bc0e980af06660d0c1be801b00a201a476d8ee1067e43bc222406f8e9e011c211833308de0f9c1af4069892601ba023c0370bba05e402e859b015e00dc21183350436) (ReplayFast.packedGroup 3 0x5409e80050152006c7b986b91e690016005802101c6017400280450021001601f8055003604f400a800503423cca005c01b00423d1400580e30065008600a8118803f04f401b4015802a04f400d8353000e00dc00880df0ac9005600a801b0046038c00e8007006a006c09e802f1e6a3b8403f8f46802b01ac00d8f5d1eae3d8c0718075003e001c02d818f005e023401f834f0041004600d8015004a038c00880270642003470e8e1f012e17441d68669040d009e09e834a802300540718027000a04f40158f331c223cf400c801100964362015c0150056009c002835302f61c9a00ac015003600960158e17001a)) (q (ReplayFast.packedGroup 2 0x3d7c7a280570ba23b7a003c01b0f120006001801b06a6001c01f80010036006402d8353000e007c70b8f6b0452002c7b840098006006c01f813d1e6a38440048007001a00047994009803604f41a98560800704f400e80090036000c02e8011006e190a004c01d0012004c008801b08d5002e0188016800b) (ReplayFast.packedGroup 1 0x780070006006c01f802900020014008802d00d5001600d85530003006c0008009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28034 : (runProg 6 (evenMask 217) (s28034,get4 s28034 0) p28034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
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
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h70 h74 h82 h89 h114 h115 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := (R u70 Z247 70)
  have u18 := (R u82 Z883 82)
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
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s28034 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4874,(R Z7705 u89 89),(R u65 Z24 65)⟩,⟨(R u32 Z1215 32),Z5683,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2122,(R Z6494 u89 89),Z2122,Z2122⟩,⟨(R Z3155 u117 117),(R (R Z7193 u74 74) u99 99),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5096,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1473,Z5817,Z1473,Z1473⟩,⟨Z2295,(R Z6702 u123 123),Z2295,Z2295⟩,⟨Z3443,(R Z7286 u74 74),Z3443,Z3443⟩⟩,⟨⟨Z616,Z5259,Z616,Z616⟩,⟨(R u96 Z1643 96),(R Z6118 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2456 48),(R (R Z6830 u89 89) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3661,(R Z7436 u89 89),Z3661,Z3661⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5413,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1930,(R Z6286 u123 123),Z1930,Z1930⟩,⟨Z2840,(R (R Z7101 u83 83) u116 116),Z2840,Z2840⟩,⟨Z3861,(R (R Z7612 u83 83) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z159,Z4932,Z7745,Z159⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5708,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2167,(R Z6534 u99 99),Z2167,Z2167⟩,⟨Z3211,(R (R Z7224 u74 74) u83 83),Z3211,Z3211⟩⟩,⟨⟨(R Z379 u6 6),Z5139,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1512,Z5862,Z1512,Z1512⟩,⟨Z2332,(R Z6752 u74 74),Z2332,Z2332⟩,⟨Z3505,Z7333,Z3505,Z3505⟩⟩,⟨⟨Z660,Z5292,Z660,Z660⟩,⟨Z1712,Z6144,Z1712,Z1712⟩,⟨(R u112 Z2483 112),(R (R Z6854 u99 99) u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3706,Z7461,Z3706,Z3706⟩⟩,⟨⟨Z1044,Z5488,Z1044,Z1044⟩,⟨(R u70 Z1966 70),Z6322,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2985,(R (R Z7122 u89 89) u116 116),Z2985,Z2985⟩,⟨Z3881,(R Z7635 u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5007,Z7802,(R Z190 u66 66)⟩,⟨Z1373,Z5741,Z1373,Z1373⟩,⟨Z2203,(R Z6572 u99 99),Z2203,Z2203⟩,⟨Z3318,(R (R Z7241 u74 74) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R u2 Z477 2),Z5172,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1546 96),(R Z5946 u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),Z6778,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3553,(R Z7360 u123 123),Z3553,Z3553⟩⟩,⟨⟨(R Z720 u74 74),Z5337,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6194 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2698 49),(R Z7050 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3764,(R (R Z7576 u83 83) u123 123),Z3764,Z3764⟩⟩,⟨⟨(R (R Z1116 u6 6) u18 18),Z5559,(R (R Z1116 u6 6) u18 18),(R (R Z1116 u6 6) u18 18)⟩,⟨Z2007,(R (R Z6414 u83 83) u99 99),Z2007,Z2007⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7142 u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4754,(R Z7655 u99 99),Z4754,Z4754⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z5062,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u32 Z1426 32),Z5766,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z6624 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3392,(R (R Z7260 u74 74) u99 99),Z3392,Z3392⟩⟩,⟨⟨Z550,Z5229,Z550,Z550⟩,⟨(R u32 Z1580 32),Z5998,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),(R Z6811 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3617,(R (R Z7414 u83 83) u99 99),Z3617,Z3617⟩⟩,⟨⟨Z767,Z5376,Z767,Z767⟩,⟨(R Z1870 u116 116),(R Z6242 u83 83),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7069 u83 83),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3827,(R Z7594 u83 83),Z3827,Z3827⟩⟩,⟨⟨Z1151,Z5657,Z1151,Z1151⟩,⟨(R u48 Z2050 48),(R Z6452 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3108,(R (R Z7175 u74 74) u83 83),Z3108,Z3108⟩,⟨Z4787,Z7681,Z4787,Z4787⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4904,(R (R Z7710 u89 89) u123 123),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u32 Z1221 32),Z5692,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6502 u89 89),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3163,(R Z7197 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z333,Z5107,Z333,Z333⟩,⟨Z1480,Z5834,Z1480,Z1480⟩,⟨Z2306,(R Z6731 u74 74),Z2306,Z2306⟩,⟨Z3451,Z7299,Z3451,Z3451⟩⟩,⟨⟨Z622,Z5264,Z622,Z622⟩,⟨(R u96 Z1647 96),Z6124,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),(R Z6834 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3668,Z7446,Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5417,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1950 u6 6),(R Z6299 u83 83),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2866,(R Z7106 u83 83),Z2866,Z2866⟩,⟨Z3866,(R Z7617 u83 83),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z172,Z4942,Z7749,Z172⟩,⟨Z1317,Z5714,Z1317,Z1317⟩,⟨Z2183,Z6540,Z2183,Z2183⟩,⟨(R u119 Z3251 119),(R Z7228 u74 74),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z404,Z5144,Z404,Z404⟩,⟨Z1516,Z5867,Z1516,Z1516⟩,⟨Z2338,(R Z6757 u74 74),Z2338,Z2338⟩,⟨Z3517,(R Z7341 u123 123),Z3517,Z3517⟩⟩,⟨⟨Z667,Z5301,Z667,Z667⟩,⟨(R u2 Z1730 2),Z6158,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6862,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3713,(R Z7466 u123 123),Z3713,Z3713⟩⟩,⟨⟨(R Z1064 u17 17),Z5508,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u70 Z1970 70),Z6330,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7127 u89 89),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z3885,(R (R Z7641 u89 89) u123 123),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z5034,Z7811,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1378,Z5745,Z1378,Z1378⟩,⟨Z2208,(R Z6584 u99 99),Z2208,Z2208⟩,⟨Z3326,(R (R (R Z7246 u74 74) u89 89) u123 123),Z3326,Z3326⟩⟩,⟨⟨Z518,Z5183,Z518,Z518⟩,⟨(R u96 Z1557 96),(R Z5964 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),Z6783,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3560,(R (R Z7364 u99 99) u116 116),Z3560,Z3560⟩⟩,⟨⟨Z738,Z5353,Z738,Z738⟩,⟨Z1822,(R Z6206 u74 74),Z1822,Z1822⟩,⟨Z2748,(R Z7055 u83 83),Z2748,Z2748⟩,⟨Z3771,(R (R Z7580 u83 83) u89 89),Z3771,Z3771⟩⟩,⟨⟨(R u82 Z1122 82),Z5576,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R u119 Z2019 119),(R Z6420 u83 83),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3060,Z7147,Z3060,Z3060⟩,⟨Z4760,Z7660,Z4760,Z4760⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z5066,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u96 Z1440 96),Z5777,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),Z6636,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3397,(R Z7265 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z560,Z5239,Z560,Z560⟩,⟨(R u96 Z1600 96),(R Z6008 u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),(R (R Z6816 u83 83) u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3632,(R Z7418 u83 83),Z3632,Z3632⟩⟩,⟨⟨Z774,Z5389,Z774,Z774⟩,⟨(R Z1892 u33 33),Z6248,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2786 u114 114),(R Z7073 u99 99),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3831,(R (R Z7598 u83 83) u99 99),Z3831,Z3831⟩⟩,⟨⟨(R Z1173 u55 55),Z5661,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2070 112),Z6462,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3115,(R (R Z7179 u74 74) u99 99),Z3115,Z3115⟩,⟨Z4811,(R Z7690 u89 89),Z4811,Z4811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4914,(R (R Z7720 u89 89) u116 116),(R u65 Z116 65)⟩,⟨(R u96 Z1236 96),Z5696,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2145,(R (R Z6512 u89 89) u116 116),Z2145,Z2145⟩,⟨Z3182,(R (R Z7215 u74 74) u83 83),Z3182,Z3182⟩⟩,⟨⟨Z350,Z5122,Z350,Z350⟩,⟨Z1485,Z5842,Z1485,Z1485⟩,⟨Z2314,(R Z6739 u99 99),Z2314,Z2314⟩,⟨Z3456,(R Z7322 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5272,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1651 96),Z6132,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R Z6839 u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3677,(R Z7451 u123 123),Z3677,Z3677⟩⟩,⟨⟨Z996,Z5454,Z996,Z996⟩,⟨Z1955,(R Z6306 u89 89),Z1955,Z1955⟩,⟨Z2958,Z7111,Z2958,Z2958⟩,⟨Z3873,(R (R Z7622 u83 83) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z176,Z4979,Z7762,Z176⟩,⟨(R u82 Z1348 82),Z5724,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2187 u74 74),(R Z6548 u116 116),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7232 u74 74) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5151,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1521 32),Z5871,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2342,(R Z6766 u83 83),Z2342,Z2342⟩,⟨Z3524,(R (R Z7347 u89 89) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z671,Z5306,Z671,Z671⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6168,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2648,(R (R Z7040 u74 74) u83 83),Z2648,Z2648⟩,⟨Z3741,(R (R Z7567 u83 83) u89 89),Z3741,Z3741⟩⟩,⟨⟨Z1070,Z5531,Z1070,Z1070⟩,⟨Z1981,Z6346,Z1981,Z1981⟩,⟨Z3005,(R Z7131 u116 116),Z3005,Z3005⟩,⟨Z4737,Z7645,Z4737,Z4737⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5045,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z5749,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨Z2228,(R Z6600 u99 99),Z2228,Z2228⟩,⟨Z3335,(R Z7250 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5189,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),(R Z5978 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2378 112),(R Z6787 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3579,Z7370,Z3579,Z3579⟩⟩,⟨⟨Z743,Z5362,Z743,Z743⟩,⟨Z1834,(R Z6216 u74 74),Z1834,Z1834⟩,⟨(R Z2755 u50 50),(R Z7059 u99 99),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3794,(R (R Z7585 u83 83) u89 89),Z3794,Z3794⟩⟩,⟨⟨(R u70 Z1131 70),Z5592,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u48 Z2035 48),(R (R Z6427 u83 83) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3075,(R Z7152 u116 116),Z3075,Z3075⟩,⟨Z4764,(R Z7665 u123 123),Z4764,Z4764⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z5070,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u96 Z1450 96),Z5785,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),(R Z6656 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3428,(R (R Z7270 u74 74) u123 123),Z3428,Z3428⟩⟩,⟨⟨Z565,Z5248,Z565,Z565⟩,⟨(R u32 Z1627 32),(R Z6102 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2411 48),(R Z6820 u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3645,(R Z7423 u89 89),Z3645,Z3645⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5397,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6258 u99 99),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u119 Z2821 119),Z7079,(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3848,(R (R (R Z7603 u83 83) u99 99) u123 123),Z3848,Z3848⟩⟩,⟨⟨(R u119 Z1190 119),Z5668,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2083,(R Z6472 u116 116),Z2083,Z2083⟩,⟨Z3125,(R Z7183 u74 74),Z3125,Z3125⟩,⟨Z4846,(R (R Z7695 u89 89) u123 123),Z4846,Z4846⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z4924,(R (R Z7735 u99 99) u116 116),(R u2 Z153 2)⟩,⟨(R u96 Z1245 96),Z5704,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2159,(R (R Z6528 u89 89) u123 123),Z2159,Z2159⟩,⟨Z3202,(R (R Z7219 u74 74) u83 83),Z3202,Z3202⟩⟩,⟨⟨(R Z374 u6 6),Z5132,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1502,Z5856,Z1502,Z1502⟩,⟨Z2326,Z6747,Z2326,Z2326⟩,⟨Z3467,(R (R Z7326 u83 83) u116 116),Z3467,Z3467⟩⟩,⟨⟨Z652,Z5284,Z652,Z652⟩,⟨(R u96 Z1655 96),Z6140,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z6847,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3699,(R (R Z7455 u99 99) u116 116),Z3699,Z3699⟩⟩,⟨⟨(R u82 Z1027 82),Z5476,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u70 Z1959 70),(R Z6314 u99 99),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7118 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3877,(R Z7631 u83 83),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z186,Z4994,(R Z7777 u99 99),Z186⟩,⟨Z1362,Z5731,Z1362,Z1362⟩,⟨Z2193,(R Z6564 u123 123),Z2193,Z2193⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7237 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u2 Z473 2),Z5166,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1532 32),Z5895,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),(R Z6770 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3531,Z7354,Z3531,Z3531⟩⟩,⟨⟨(R Z695 u6 6),Z5312,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6184 u74 74) u83 83),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7044 u74 74) u99 99),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3760,(R Z7571 u83 83),Z3760,Z3760⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5540,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1995,(R (R Z6406 u83 83) u89 89),Z1995,Z1995⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7137 u99 99),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z4743,(R Z7650 u123 123),Z4743,Z4743⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5058,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z5753,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z6608 u116 116),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3359,(R Z7256 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z541,Z5211,Z541,Z541⟩,⟨(R u32 Z1575 32),(R Z5988 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),(R (R Z6807 u83 83) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3613,(R (R Z7386 u116 116) u123 123),Z3613,Z3613⟩⟩,⟨⟨Z749,Z5369,Z749,Z749⟩,⟨Z1859,(R Z6230 u74 74),Z1859,Z1859⟩,⟨Z2774,Z7063,Z2774,Z2774⟩,⟨Z3816,(R Z7589 u83 83),Z3816,Z3816⟩⟩,⟨⟨(R u82 Z1139 82),Z5649,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u48 Z2044 48),(R (R Z6442 u83 83) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3101 u123 123),(R Z7165 u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩,⟨Z4776,Z7672,Z4776,Z4776⟩⟩⟩,⟨⟨⟨Z308,Z5082,Z308,Z308⟩,⟨(R u96 Z1457 96),Z5808,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z6680,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3434,(R (R Z7278 u74 74) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z590,Z5255,Z590,Z590⟩,⟨(R u32 Z1633 32),Z6110,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2432 112),Z6826,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3654,Z7429,Z3654,Z3654⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5408,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6272 u116 116),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u119 (R u115 Z2831 115) 119),(R (R Z7096 u83 83) u89 89),(R u119 (R u115 Z2831 115) 119),(R u119 (R u115 Z2831 115) 119)⟩,⟨Z3856,(R Z7607 u83 83),Z3856,Z3856⟩⟩,⟨⟨(R u32 Z1203 32),Z5677,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6486 u123 123),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3141,(R (R Z7189 u74 74) u83 83),Z3141,Z3141⟩,⟨Z4857,(R (R Z7700 u89 89) u99 99),Z4857,Z4857⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4875,(R (R Z7706 u89 89) u116 116),(R u65 Z25 65)⟩,⟨(R u32 Z1216 32),Z5684,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6496 u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7194 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5097,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1476,Z5821,Z1476,Z1476⟩,⟨Z2300,(R Z6704 u123 123),Z2300,Z2300⟩,⟨Z3445,(R (R Z7290 u74 74) u123 123),Z3445,Z3445⟩⟩,⟨⟨(R Z617 u74 74),Z5260,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1644 96),(R Z6119 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R Z6831 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3663,(R (R Z7442 u89 89) u123 123),Z3663,Z3663⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5414,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1932,(R Z6288 u123 123),Z1932,Z1932⟩,⟨Z2853,(R Z7102 u83 83),Z2853,Z2853⟩,⟨Z3862,(R Z7613 u83 83),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z160,Z4935,(R Z7746 u123 123),Z160⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5711,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2170,(R Z6535 u99 99),Z2170,Z2170⟩,⟨Z3234,(R (R (R Z7225 u74 74) u83 83) u123 123),Z3234,Z3234⟩⟩,⟨⟨(R u70 Z380 70),Z5140,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1513 u89 89),Z5863,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2333,(R (R Z6753 u74 74) u89 89),Z2333,Z2333⟩,⟨Z3506,(R Z7334 u99 99),Z3506,Z3506⟩⟩,⟨⟨Z663,Z5293,Z663,Z663⟩,⟨Z1723,(R Z6146 u116 116),Z1723,Z1723⟩,⟨(R u112 Z2484 112),(R Z6855 u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3707,(R Z7462 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z1051,Z5496,Z1051,Z1051⟩,⟨Z1967,Z6324,Z1967,Z1967⟩,⟨Z2988,(R Z7123 u89 89),Z2988,Z2988⟩,⟨Z3882,(R Z7636 u89 89),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z192,Z5015,(R Z7803 u116 116),Z192⟩,⟨Z1374,Z5742,Z1374,Z1374⟩,⟨Z2204,(R Z6574 u99 99),Z2204,Z2204⟩,⟨Z3320,(R (R (R Z7242 u74 74) u89 89) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z478,Z5173,Z478,Z478⟩,⟨(R u96 Z1548 96),Z5951,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),(R Z6780 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3555,Z7361,Z3555,Z3555⟩⟩,⟨⟨Z724,Z5338,Z724,Z724⟩,⟨Z1818,(R (R Z6198 u74 74) u99 99),Z1818,Z1818⟩,⟨(R u49 Z2699 49),(R (R Z7051 u74 74) u123 123),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3765,(R Z7577 u83 83),Z3765,Z3765⟩⟩,⟨⟨(R Z1119 u6 6),Z5566,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u119 Z2013 119),(R (R Z6415 u83 83) u99 99),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3052,(R (R Z7143 u99 99) u123 123),Z3052,Z3052⟩,⟨Z4756,(R Z7657 u99 99),Z4756,Z4756⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z5063,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u32 Z1430 32),Z5768,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z6626,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3393,(R (R Z7262 u74 74) u99 99),Z3393,Z3393⟩⟩,⟨⟨Z551,Z5230,Z551,Z551⟩,⟨(R u32 Z1581 32),Z6000,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2404 48),(R (R Z6812 u83 83) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3618,(R Z7415 u83 83),Z3618,Z3618⟩⟩,⟨⟨Z768,Z5377,Z768,Z768⟩,⟨Z1871,(R Z6243 u83 83),Z1871,Z1871⟩,⟨(R (R Z2782 u114 114) u117 117),Z7070,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3828,(R (R Z7595 u83 83) u123 123),Z3828,Z3828⟩⟩,⟨⟨Z1159,Z5658,Z1159,Z1159⟩,⟨(R u112 Z2058 112),Z6454,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3109,(R Z7176 u74 74),Z3109,Z3109⟩,⟨Z4802,(R Z7687 u123 123),Z4802,Z4802⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4909,(R Z7711 u89 89),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u96 Z1229 96),Z5693,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R Z6504 u89 89),Z2136,Z2136⟩,⟨Z3179,(R Z7199 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z347,Z5109,Z347,Z347⟩,⟨Z1482,Z5836,Z1482,Z1482⟩,⟨Z2308,Z6736,Z2308,Z2308⟩,⟨Z3452,(R Z7305 u123 123),Z3452,Z3452⟩⟩,⟨⟨Z628,Z5265,Z628,Z628⟩,⟨(R u96 Z1648 96),(R Z6126 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R Z6836 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3670,(R Z7447 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5424,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1951,(R Z6300 u83 83),Z1951,Z1951⟩,⟨(R u119 Z2870 119),(R Z7107 u89 89),(R u119 Z2870 119),(R u119 Z2870 119)⟩,⟨Z3868,(R (R Z7618 u83 83) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z173,Z4946,Z7753,Z173⟩,⟨(R Z1329 u18 18),Z5715,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2184 u74 74),Z6541,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u119 Z3252 119),(R (R Z7229 u74 74) u99 99),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u65 Z443 65),Z5145,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1517 u89 89),Z5868,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2339,(R Z6759 u74 74),Z2339,Z2339⟩,⟨Z3519,(R Z7343 u89 89),Z3519,Z3519⟩⟩,⟨⟨Z668,Z5303,Z668,Z668⟩,⟨(R (R Z1733 u33 33) u50 50),Z6160,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2645,(R Z6863 u116 116),Z2645,Z2645⟩,⟨Z3716,(R Z7468 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5521,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1971,Z6332,Z1971,Z1971⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7128 u99 99),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z3886,(R Z7642 u89 89),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5035,(R Z7817 u123 123),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1380,Z5746,Z1380,Z1380⟩,⟨Z2209,(R (R Z6594 u99 99) u123 123),Z2209,Z2209⟩,⟨Z3328,(R (R Z7247 u74 74) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z519,Z5184,Z519,Z519⟩,⟨(R u96 Z1558 96),Z5966,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),(R Z6784 u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3561,(R Z7365 u99 99),Z3561,Z3561⟩⟩,⟨⟨Z739,Z5357,Z739,Z739⟩,⟨Z1824,(R Z6208 u74 74),Z1824,Z1824⟩,⟨Z2749,Z7056,Z2749,Z2749⟩,⟨Z3773,(R (R Z7581 u83 83) u89 89),Z3773,Z3773⟩⟩,⟨⟨(R u82 Z1126 82),Z5581,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨(R u119 Z2023 119),(R Z6422 u83 83),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3061,Z7149,Z3061,Z3061⟩,⟨Z4761,(R Z7661 u116 116),Z4761,Z4761⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5067,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1444 96),Z5779,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),Z6644,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3399,(R (R Z7266 u74 74) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z561,Z5241,Z561,Z561⟩,⟨(R u96 Z1601 96),Z6012,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),(R Z6817 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3639,(R Z7420 u83 83),Z3639,Z3639⟩⟩,⟨⟨Z775,Z5393,Z775,Z775⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6250 u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u119 (R u115 Z2818 115) 119),Z7074,(R u119 (R u115 Z2818 115) 119),(R u119 (R u115 Z2818 115) 119)⟩,⟨Z3832,(R (R (R Z7599 u83 83) u99 99) u116 116),Z3832,Z3832⟩⟩,⟨⟨(R u119 Z1178 119),Z5662,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u112 Z2073 112),Z6464,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3119,(R Z7180 u74 74),Z3119,Z3119⟩,⟨Z4818,(R (R Z7691 u89 89) u116 116),Z4818,Z4818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4915,(R (R Z7730 u89 89) u123 123),(R u65 Z125 65)⟩,⟨(R u96 Z1238 96),Z5697,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2146,(R Z6516 u89 89),Z2146,Z2146⟩,⟨Z3184,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3184,Z3184⟩⟩,⟨⟨Z351,Z5126,Z351,Z351⟩,⟨Z1486,Z5849,Z1486,Z1486⟩,⟨Z2315,Z6740,Z2315,Z2315⟩,⟨Z3460,(R (R Z7323 u83 83) u99 99),Z3460,Z3460⟩⟩,⟨⟨Z645,Z5274,Z645,Z645⟩,⟨(R u96 Z1652 96),(R Z6134 u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),Z6840,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3680,Z7452,Z3680,Z3680⟩⟩,⟨⟨Z999,Z5455,Z999,Z999⟩,⟨Z1956,(R Z6308 u89 89),Z1956,Z1956⟩,⟨Z2959,Z7113,Z2959,Z2959⟩,⟨Z3874,(R Z7624 u83 83),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z177,Z4985,(R Z7771 u99 99),Z177⟩,⟨(R u82 Z1351 82),Z5727,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2188 u74 74),Z6550,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7233 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u2 Z470 2),Z5152,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1522 32),Z5872,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2343,Z6767,Z2343,Z2343⟩,⟨Z3525,(R Z7350 u89 89),Z3525,Z3525⟩⟩,⟨⟨Z677,Z5308,Z677,Z677⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z6170 u74 74),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7041 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3756,(R Z7568 u83 83),Z3756,Z3756⟩⟩,⟨⟨(R Z1089 u81 81),Z5533,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1988,Z6348,Z1988,Z1988⟩,⟨Z3006,Z7132,Z3006,Z3006⟩,⟨Z4739,(R Z7646 u116 116),Z4739,Z4739⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5046,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1409 u89 89) u123 123),Z5750,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R (R Z2236 u99 99) u123 123),Z6602,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3337,(R (R Z7251 u74 74) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5192,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1572,(R Z5980 u83 83),Z1572,Z1572⟩,⟨(R u112 Z2385 112),(R Z6791 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3589,(R Z7375 u123 123),Z3589,Z3589⟩⟩,⟨⟨Z746,Z5363,Z746,Z746⟩,⟨Z1843,(R Z6224 u74 74),Z1843,Z1843⟩,⟨(R Z2756 u50 50),Z7060,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3799,(R (R (R Z7586 u83 83) u89 89) u123 123),Z3799,Z3799⟩⟩,⟨⟨(R u82 (R u70 Z1133 70) 82),Z5597,(R u82 (R u70 Z1133 70) 82),(R u82 (R u70 Z1133 70) 82)⟩,⟨(R u48 Z2038 48),(R (R Z6428 u83 83) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3077,Z7153,Z3077,Z3077⟩,⟨Z4765,Z7666,Z4765,Z4765⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z5071,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u96 Z1451 96),Z5786,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),(R Z6664 u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3430,(R Z7271 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z567,Z5250,Z567,Z567⟩,⟨(R u32 Z1628 32),Z6106,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),Z6821,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3647,Z7424,Z3647,Z3647⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5404,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1899,(R Z6260 u99 99),Z1899,Z1899⟩,⟨(R u119 Z2822 119),(R Z7080 u123 123),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3852,(R (R Z7604 u83 83) u99 99),Z3852,Z3852⟩⟩,⟨⟨(R u119 Z1194 119),Z5669,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2084,Z6474,Z2084,Z2084⟩,⟨(R Z3130 u57 57),(R Z7185 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩,⟨Z4848,(R Z7696 u89 89),Z4848,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z4926,(R Z7736 u99 99),(R u2 Z155 2)⟩,⟨(R u96 Z1247 96),Z5705,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2162,(R Z6530 u89 89),Z2162,Z2162⟩,⟨Z3207,(R (R Z7220 u74 74) u83 83),Z3207,Z3207⟩⟩,⟨⟨(R Z375 u6 6),Z5133,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1506,Z5857,Z1506,Z1506⟩,⟨Z2327,(R Z6748 u74 74),Z2327,Z2327⟩,⟨Z3500,(R Z7327 u83 83),Z3500,Z3500⟩⟩,⟨⟨Z654,Z5285,Z654,Z654⟩,⟨(R u96 Z1656 96),Z6141,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R Z6849 u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3701,(R Z7456 u99 99),Z3701,Z3701⟩⟩,⟨⟨(R u82 Z1029 82),Z5480,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u70 Z1960 70),(R Z6316 u99 99),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7119 u89 89) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3878,(R (R Z7632 u83 83) u123 123),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z187,Z4996,(R Z7790 u99 99),Z187⟩,⟨Z1364,Z5733,Z1364,Z1364⟩,⟨Z2197,Z6566,Z2197,Z2197⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7238 u74 74) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u2 Z474 2),Z5167,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1533 32),(R Z5903 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),Z6771,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3533,Z7355,Z3533,Z3533⟩⟩,⟨⟨(R Z697 u6 6),Z5330,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6186 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u49 Z2686 49),(R Z7045 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3761,(R (R Z7572 u83 83) u116 116),Z3761,Z3761⟩⟩,⟨⟨Z1095,Z5541,Z1095,Z1095⟩,⟨(R Z1998 u55 55),(R (R Z6408 u83 83) u89 89),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7138 u99 99),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z4745,Z7651,Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z5059,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u32 Z1419 32),Z5760,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2240 u99 99) u123 123),Z6610,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3384,(R (R Z7257 u74 74) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z542,Z5217,Z542,Z542⟩,⟨(R u32 Z1576 32),Z5990,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),(R Z6808 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3614,(R Z7411 u83 83),Z3614,Z3614⟩⟩,⟨⟨Z761,Z5370,Z761,Z761⟩,⟨(R (R Z1865 u99 99) u116 116),Z6234,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2775,Z7065,Z2775,Z2775⟩,⟨Z3817,(R Z7590 u83 83),Z3817,Z3817⟩⟩,⟨⟨(R u82 (R u70 Z1140 70) 82),Z5652,(R u82 (R u70 Z1140 70) 82),(R u82 (R u70 Z1140 70) 82)⟩,⟨(R u48 Z2045 48),(R (R Z6444 u83 83) u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3103 u116 116) u123 123),Z7166,(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩,⟨Z4779,(R Z7673 u116 116),Z4779,Z4779⟩⟩⟩,⟨⟨⟨Z309,Z5083,Z309,Z309⟩,⟨Z1466,Z5813,Z1466,Z1466⟩,⟨(R u112 Z2285 112),(R Z6682 u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3436,(R (R (R Z7281 u74 74) u116 116) u123 123),Z3436,Z3436⟩⟩,⟨⟨Z591,Z5256,Z591,Z591⟩,⟨(R u32 Z1636 32),Z6111,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2433 112),(R Z6827 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3656,Z7433,Z3656,Z3656⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5409,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6274,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u119 (R u115 Z2832 115) 119),(R Z7097 u83 83),(R u119 (R u115 Z2832 115) 119),(R u119 (R u115 Z2832 115) 119)⟩,⟨Z3857,(R Z7609 u83 83),Z3857,Z3857⟩⟩,⟨⟨(R u32 Z1209 32),Z5679,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R Z6488 u123 123),Z2110,Z2110⟩,⟨Z3147,(R Z7190 u74 74),Z3147,Z3147⟩,⟨Z4858,(R (R Z7702 u89 89) u99 99),Z4858,Z4858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4900,(R Z7707 u89 89),(R u65 Z28 65)⟩,⟨(R u32 Z1218 32),Z5685,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z6498 u89 89) u99 99),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7195 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5100,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1477,Z5822,Z1477,Z1477⟩,⟨Z2302,Z6708,Z2302,Z2302⟩,⟨Z3446,(R Z7294 u83 83),Z3446,Z3446⟩⟩,⟨⟨Z618,Z5261,Z618,Z618⟩,⟨(R u96 Z1645 96),(R Z6120 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),(R Z6832 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3665,(R Z7444 u99 99),Z3665,Z3665⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5415,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1946 u6 6),(R Z6297 u83 83),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R Z2864 u55 55),(R Z7104 u83 83),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3863,(R Z7615 u83 83),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z161,Z4936,Z7747,Z161⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5712,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2176,(R Z6536 u99 99),Z2176,Z2176⟩,⟨(R Z3235 u55 55),(R (R Z7226 u74 74) u83 83),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u70 Z382 70),Z5141,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1514 u89 89),Z5865,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2334,(R (R Z6755 u74 74) u99 99),Z2334,Z2334⟩,⟨Z3510,Z7335,Z3510,Z3510⟩⟩,⟨⟨Z665,Z5296,Z665,Z665⟩,⟨(R u2 Z1725 2),(R Z6148 u116 116),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2485 112),Z6858,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3708,Z7463,Z3708,Z3708⟩⟩,⟨⟨Z1057,Z5497,Z1057,Z1057⟩,⟨(R u70 Z1968 70),(R Z6326 u116 116),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2991,(R Z7125 u89 89),Z2991,Z2991⟩,⟨Z3883,(R Z7638 u89 89),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5028,Z7809,(R Z193 u66 66)⟩,⟨Z1375,Z5743,Z1375,Z1375⟩,⟨Z2205,(R Z6576 u99 99),Z2205,Z2205⟩,⟨Z3322,(R (R Z7243 u74 74) u89 89),Z3322,Z3322⟩⟩,⟨⟨(R u2 Z479 2),Z5181,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1549 96),Z5958,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),Z6781,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3557,(R Z7362 u99 99),Z3557,Z3557⟩⟩,⟨⟨Z735,Z5339,Z735,Z735⟩,⟨Z1820,(R (R Z6200 u74 74) u99 99),Z1820,Z1820⟩,⟨(R u49 Z2700 49),(R Z7052 u74 74),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3767,(R (R Z7578 u83 83) u89 89),Z3767,Z3767⟩⟩,⟨⟨(R (R Z1120 u6 6) u18 18),Z5573,(R (R Z1120 u6 6) u18 18),(R (R Z1120 u6 6) u18 18)⟩,⟨(R u119 Z2017 119),(R (R Z6416 u83 83) u99 99),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3054,(R Z7144 u99 99),Z3054,Z3054⟩,⟨Z4757,(R (R Z7658 u99 99) u123 123),Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z5064,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u32 Z1431 32),Z5775,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),Z6628,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3394,(R (R (R Z7263 u74 74) u99 99) u123 123),Z3394,Z3394⟩⟩,⟨⟨Z556,Z5231,Z556,Z556⟩,⟨(R u32 Z1582 32),Z6004,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),(R Z6813 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3619,(R Z7416 u83 83),Z3619,Z3619⟩⟩,⟨⟨Z769,Z5380,Z769,Z769⟩,⟨Z1873,(R Z6244 u83 83),Z1873,Z1873⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7071 u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3829,(R Z7596 u83 83),Z3829,Z3829⟩⟩,⟨⟨Z1160,Z5659,Z1160,Z1160⟩,⟨(R u112 Z2061 112),(R Z6458 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3113,(R (R Z7177 u74 74) u89 89),Z3113,Z3113⟩,⟨Z4807,(R (R Z7688 u89 89) u99 99),Z4807,Z4807⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4910,(R (R Z7712 u89 89) u116 116),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u96 Z1232 96),Z5694,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2141,(R Z6508 u89 89),Z2141,Z2141⟩,⟨Z3180,(R (R Z7200 u74 74) u123 123),Z3180,Z3180⟩⟩,⟨⟨Z348,Z5110,Z348,Z348⟩,⟨Z1483,Z5837,Z1483,Z1483⟩,⟨Z2312,(R Z6737 u89 89),Z2312,Z2312⟩,⟨Z3454,(R Z7320 u83 83),Z3454,Z3454⟩⟩,⟨⟨Z634,Z5266,Z634,Z634⟩,⟨(R u96 Z1649 96),(R Z6128 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R (R Z6837 u89 89) u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3672,Z7448,Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5448,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1953,Z6302,Z1953,Z1953⟩,⟨(R Z2892 u116 116),Z7108,(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3869,(R (R Z7620 u83 83) u116 116),Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z174,Z4971,(R Z7754 u116 116),Z174⟩,⟨Z1330,Z5720,Z1330,Z1330⟩,⟨(R Z2185 u74 74),Z6542,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3260 u123 123),(R Z7230 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z5146,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1518 u89 89),Z5869,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2340,(R (R Z6762 u74 74) u123 123),Z2340,Z2340⟩,⟨Z3521,(R (R Z7344 u89 89) u99 99),Z3521,Z3521⟩⟩,⟨⟨Z669,Z5304,Z669,Z669⟩,⟨Z1749,(R Z6162 u123 123),Z1749,Z1749⟩,⟨Z2646,(R Z7037 u74 74),Z2646,Z2646⟩,⟨Z3724,(R (R Z7477 u116 116) u123 123),Z3724,Z3724⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5526,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1977,(R Z6342 u123 123),Z1977,Z1977⟩,⟨(R (R Z2997 u114 114) u121 121),Z7129,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z4733,(R Z7643 u99 99),Z4733,Z4733⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5036,Z7826,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1385,Z5747,Z1385,Z1385⟩,⟨Z2210,(R (R Z6596 u99 99) u123 123),Z2210,Z2210⟩,⟨Z3331,(R (R Z7248 u74 74) u99 99),Z3331,Z3331⟩⟩,⟨⟨Z522,Z5185,Z522,Z522⟩,⟨(R u96 Z1559 96),Z5970,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),Z6785,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3564,(R (R Z7368 u99 99) u123 123),Z3564,Z3564⟩⟩,⟨⟨Z740,Z5359,Z740,Z740⟩,⟨Z1826,(R (R Z6212 u74 74) u116 116),Z1826,Z1826⟩,⟨Z2750,(R Z7057 u89 89),Z2750,Z2750⟩,⟨Z3774,(R (R (R Z7582 u83 83) u89 89) u116 116),Z3774,Z3774⟩⟩,⟨⟨(R u82 (R u70 Z1127 70) 82),Z5583,(R u82 (R u70 Z1127 70) 82),(R u82 (R u70 Z1127 70) 82)⟩,⟨(R Z2025 u99 99),(R Z6424 u83 83),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z3066,(R Z7150 u123 123),Z3066,Z3066⟩,⟨Z4762,Z7662,Z4762,Z4762⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z5068,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u96 Z1445 96),Z5780,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),(R Z6648 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3424,(R Z7267 u74 74),Z3424,Z3424⟩⟩,⟨⟨Z563,Z5242,Z563,Z563⟩,⟨(R u96 Z1602 96),Z6020,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),(R Z6818 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3642,(R (R Z7421 u83 83) u123 123),Z3642,Z3642⟩⟩,⟨⟨Z777,Z5394,Z777,Z777⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6252 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u119 (R u115 Z2819 115) 119),Z7075,(R u119 (R u115 Z2819 115) 119),(R u119 (R u115 Z2819 115) 119)⟩,⟨Z3842,(R (R Z7600 u83 83) u99 99),Z3842,Z3842⟩⟩,⟨⟨(R u119 Z1184 119),Z5664,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2074 112),Z6468,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3120,(R Z7181 u74 74),Z3120,Z3120⟩,⟨Z4839,(R Z7692 u89 89),Z4839,Z4839⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4916,(R Z7733 u99 99),Z141⟩,⟨(R u96 Z1242 96),Z5700,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2153,(R Z6524 u89 89),Z2153,Z2153⟩,⟨Z3189,(R (R Z7217 u74 74) u83 83),Z3189,Z3189⟩⟩,⟨⟨Z352,Z5127,Z352,Z352⟩,⟨Z1489,Z5852,Z1489,Z1489⟩,⟨Z2318,Z6741,Z2318,Z2318⟩,⟨Z3464,(R Z7324 u83 83),Z3464,Z3464⟩⟩,⟨⟨Z650,Z5276,Z650,Z650⟩,⟨(R u96 Z1653 96),(R Z6136 u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),Z6841,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3684,(R Z7453 u99 99),Z3684,Z3684⟩⟩,⟨⟨Z1008,Z5459,Z1008,Z1008⟩,⟨(R u70 Z1957 70),Z6310,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2962,(R Z7116 u123 123),Z2962,Z2962⟩,⟨Z3875,(R (R Z7625 u83 83) u123 123),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z184,Z4991,(R (R Z7774 u99 99) u123 123),Z184⟩,⟨(R (R Z1356 u74 74) u89 89),Z5729,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2189,Z6552,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7235 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z471,Z5160,Z471,Z471⟩,⟨(R u32 Z1523 32),Z5883,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2344,(R Z6768 u89 89),Z2344,Z2344⟩,⟨Z3527,(R (R Z7351 u89 89) u123 123),Z3527,Z3527⟩⟩,⟨⟨Z678,Z5309,Z678,Z678⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6174 u74 74),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7042 u74 74) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3758,(R (R Z7569 u83 83) u99 99),Z3758,Z3758⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5537,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1990,(R Z6402 u83 83),Z1990,Z1990⟩,⟨Z3009,(R Z7135 u123 123),Z3009,Z3009⟩,⟨Z4740,Z7647,Z4740,Z4740⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5053,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z5751,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨(R Z2237 u99 99),Z6604,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3339,(R Z7252 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5194,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),Z5982,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),Z6792,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3593,Z7376,Z3593,Z3593⟩⟩,⟨⟨Z747,Z5365,Z747,Z747⟩,⟨Z1844,(R (R Z6226 u74 74) u123 123),Z1844,Z1844⟩,⟨(R Z2757 u50 50),Z7061,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3810,(R (R Z7587 u83 83) u89 89),Z3810,Z3810⟩⟩,⟨⟨(R u82 Z1134 82),Z5603,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u48 Z2039 48),(R Z6432 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3078,Z7157,Z3078,Z3078⟩,⟨Z4766,Z7668,Z4766,Z4766⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z5072,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u96 Z1452 96),Z5787,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R (R Z6668 u116 116) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3432,(R (R Z7272 u74 74) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z574,Z5252,Z574,Z574⟩,⟨(R u32 Z1629 32),Z6108,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),Z6822,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3649,(R Z7425 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5405,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6262,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u119 Z2823 119),Z7081,(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3854,(R Z7605 u83 83),Z3854,Z3854⟩⟩,⟨⟨(R Z1195 u83 83),Z5671,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6476,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3131 u57 57),(R (R Z7186 u74 74) u123 123),(R Z3131 u57 57),(R Z3131 u57 57)⟩,⟨Z4850,(R (R Z7697 u89 89) u99 99),Z4850,Z4850⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z156 2),Z4927,(R Z7740 u99 99),(R u2 Z156 2)⟩,⟨Z1255,Z5706,Z1255,Z1255⟩,⟨Z2164,(R Z6532 u89 89),Z2164,Z2164⟩,⟨Z3208,(R (R (R Z7221 u74 74) u83 83) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R Z377 u6 6),Z5137,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1507,Z5859,Z1507,Z1507⟩,⟨Z2329,(R Z6749 u74 74),Z2329,Z2329⟩,⟨Z3501,(R (R Z7330 u83 83) u123 123),Z3501,Z3501⟩⟩,⟨⟨Z656,Z5287,Z656,Z656⟩,⟨(R u96 Z1657 96),Z6142,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),(R Z6851 u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3703,(R (R Z7459 u99 99) u123 123),Z3703,Z3703⟩⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5481,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1962,Z6318,Z1962,Z1962⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7120 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3879,(R Z7633 u89 89),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5000,(R Z7797 u116 116),(R Z188 u66 66)⟩,⟨Z1369,Z5738,Z1369,Z1369⟩,⟨Z2201,Z6568,Z2201,Z2201⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7239 u74 74) u89 89) u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z475,Z5170,Z475,Z475⟩,⟨(R u32 Z1534 32),(R Z5930 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),Z6772,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3536,Z7357,Z3536,Z3536⟩⟩,⟨⟨(R u70 Z706 70),Z5335,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6188 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2687 49),(R Z7046 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3762,(R Z7573 u83 83),Z3762,Z3762⟩⟩,⟨⟨Z1099,Z5547,Z1099,Z1099⟩,⟨(R Z2002 u55 55),(R Z6410 u83 83),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z3022 u57 57),(R (R Z7139 u99 99) u116 116),(R Z3022 u57 57),(R Z3022 u57 57)⟩,⟨Z4751,(R Z7652 u99 99),Z4751,Z4751⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z5060,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u32 Z1420 32),Z5764,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2241 u99 99) u123 123),Z6612,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3385,(R (R Z7258 u74 74) u99 99),Z3385,Z3385⟩⟩,⟨⟨Z545,Z5224,Z545,Z545⟩,⟨(R u32 Z1578 32),Z5992,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2390 112),(R (R Z6809 u83 83) u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3615,(R (R Z7412 u83 83) u89 89),Z3615,Z3615⟩⟩,⟨⟨Z764,Z5372,Z764,Z764⟩,⟨(R Z1866 u99 99),Z6236,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2776,(R Z7066 u123 123),Z2776,Z2776⟩,⟨Z3823,(R (R Z7591 u83 83) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z1148,Z5653,Z1148,Z1148⟩,⟨(R u48 Z2047 48),(R Z6448 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3105,Z7171,Z3105,Z3105⟩,⟨Z4780,Z7679,Z4780,Z4780⟩⟩⟩,⟨⟨⟨Z310,Z5091,Z310,Z310⟩,⟨Z1471,Z5815,Z1471,Z1471⟩,⟨(R u112 Z2286 112),(R Z6684 u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3437,(R (R Z7282 u74 74) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z612 u74 74),Z5257,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1638 32),Z6112,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2434 112),Z6828,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3658,(R Z7434 u89 89),Z3658,Z3658⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5411,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1924,Z6276,Z1924,Z1924⟩,⟨(R u119 Z2833 119),(R (R Z7098 u83 83) u99 99),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3859,(R (R Z7610 u83 83) u123 123),Z3859,Z3859⟩⟩,⟨⟨(R u32 Z1210 32),Z5680,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2113,Z6490,Z2113,Z2113⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7191 u74 74) u89 89),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,⟨Z4865,(R (R (R Z7703 u89 89) u99 99) u123 123),Z4865,Z4865⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4903,(R Z7709 u89 89),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u32 Z1219 32),Z5687,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z6500 u89 89) u99 99),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3158,(R (R Z7196 u74 74) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z332,Z5104,Z332,Z332⟩,⟨Z1479,Z5832,Z1479,Z1479⟩,⟨Z2305,(R Z6712 u123 123),Z2305,Z2305⟩,⟨Z3447,Z7297,Z3447,Z3447⟩⟩,⟨⟨Z621,Z5263,Z621,Z621⟩,⟨(R u96 Z1646 96),Z6122,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2465 48),(R (R Z6833 u89 89) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3666,Z7445,Z3666,Z3666⟩⟩,⟨⟨Z941,Z5416,Z941,Z941⟩,⟨(R Z1948 u6 6),(R Z6298 u83 83),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R Z2865 u55 55),(R (R Z7105 u83 83) u123 123),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3864,(R (R Z7616 u83 83) u123 123),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4940,(R Z7748 u116 116),(R Z166 u3 3)⟩,⟨Z1307,Z5713,Z1307,Z1307⟩,⟨Z2179,Z6538,Z2179,Z2179⟩,⟨(R Z3236 u55 55),(R (R Z7227 u74 74) u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z385,Z5143,Z385,Z385⟩,⟨(R Z1515 u89 89),Z5866,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2335,(R Z6756 u74 74),Z2335,Z2335⟩,⟨Z3515,Z7338,Z3515,Z3515⟩⟩,⟨⟨Z666,Z5298,Z666,Z666⟩,⟨(R u2 Z1727 2),Z6152,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2487 112),(R Z6861 u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3710,Z7465,Z3710,Z3710⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5505,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u70 Z1969 70),(R Z6328 u116 116),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7126 u89 89) u123 123),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z3884,(R Z7640 u89 89),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5030,(R Z7810 u123 123),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1376,Z5744,Z1376,Z1376⟩,⟨Z2206,(R (R Z6580 u99 99) u116 116),Z2206,Z2206⟩,⟨Z3324,(R (R Z7245 u74 74) u89 89),Z3324,Z3324⟩⟩,⟨⟨Z512,Z5182,Z512,Z512⟩,⟨(R u96 Z1556 96),(R Z5962 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),(R Z6782 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3559,(R Z7363 u99 99),Z3559,Z3559⟩⟩,⟨⟨Z736,Z5352,Z736,Z736⟩,⟨Z1821,(R Z6202 u74 74),Z1821,Z1821⟩,⟨Z2734,Z7053,Z2734,Z2734⟩,⟨Z3769,(R (R (R Z7579 u83 83) u89 89) u99 99),Z3769,Z3769⟩⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z5574,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨Z2018,(R Z6418 u83 83),Z2018,Z2018⟩,⟨Z3055,Z7145,Z3055,Z3055⟩,⟨Z4759,(R Z7659 u99 99),Z4759,Z4759⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z5065,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u32 Z1432 32),Z5776,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R Z6632 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3395,(R (R Z7264 u74 74) u99 99),Z3395,Z3395⟩⟩,⟨⟨Z559,Z5235,Z559,Z559⟩,⟨(R u96 Z1599 96),(R Z6006 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2406 48),(R Z6815 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3620,(R (R Z7417 u83 83) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z773,Z5381,Z773,Z773⟩,⟨Z1879,Z6246,Z1879,Z1879⟩,⟨(R (R Z2785 u114 114) u117 117),Z7072,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3830,(R (R Z7597 u83 83) u99 99),Z3830,Z3830⟩⟩,⟨⟨(R Z1172 u55 55),Z5660,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u112 Z2067 112),(R Z6460 u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3114,(R Z7178 u74 74),Z3114,Z3114⟩,⟨Z4808,(R Z7689 u89 89),Z4808,Z4808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4913,(R Z7713 u89 89),(R u65 Z115 65)⟩,⟨(R u96 Z1235 96),Z5695,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2144,(R (R Z6510 u89 89) u116 116),Z2144,Z2144⟩,⟨Z3181,(R Z7201 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z349,Z5116,Z349,Z349⟩,⟨Z1484,Z5841,Z1484,Z1484⟩,⟨Z2313,Z6738,Z2313,Z2313⟩,⟨Z3455,(R (R Z7321 u83 83) u89 89),Z3455,Z3455⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5267,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1650 96),Z6130,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R Z6838 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3675,Z7450,Z3675,Z3675⟩⟩,⟨⟨Z989,Z5453,Z989,Z989⟩,⟨(R u70 Z1954 70),Z6304,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2946,Z7110,Z2946,Z2946⟩,⟨Z3870,(R (R (R Z7621 u83 83) u116 116) u123 123),Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z175,Z4973,(R Z7761 u123 123),Z175⟩,⟨(R Z1333 u18 18),Z5723,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R Z2186 u74 74),Z6543,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3264,(R Z7231 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z450 65),Z5147,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1520 32),Z5870,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2341,(R Z6763 u74 74),Z2341,Z2341⟩,⟨Z3522,(R Z7345 u89 89),Z3522,Z3522⟩⟩,⟨⟨Z670,Z5305,Z670,Z670⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6164 u123 123),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2647,(R Z7038 u74 74),Z2647,Z2647⟩,⟨Z3733,Z7482,Z3733,Z3733⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5529,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1978,(R Z6344 u123 123),Z1978,Z1978⟩,⟨(R Z2998 u114 114),Z7130,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4736,Z7644,Z4736,Z4736⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5042,(R Z7848 u123 123),(R u65 Z231 65)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5748,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2212,(R Z6598 u99 99),Z2212,Z2212⟩,⟨Z3333,(R Z7249 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z531,Z5186,Z531,Z531⟩,⟨(R u96 Z1560 96),Z5972,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2377 112),Z6786,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3566,(R Z7369 u99 99),Z3566,Z3566⟩⟩,⟨⟨Z741,Z5360,Z741,Z741⟩,⟨Z1828,(R Z6214 u74 74),Z1828,Z1828⟩,⟨Z2754,Z7058,Z2754,Z2754⟩,⟨Z3793,(R (R Z7583 u83 83) u89 89),Z3793,Z3793⟩⟩,⟨⟨(R u82 Z1128 82),Z5585,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R u48 Z2032 48),(R (R Z6425 u83 83) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3074,Z7151,Z3074,Z3074⟩,⟨Z4763,Z7664,Z4763,Z4763⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z5069,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u96 Z1446 96),Z5784,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),Z6652,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3427,(R Z7269 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z564,Z5247,Z564,Z564⟩,⟨(R u96 Z1606 96),(R Z6024 u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),Z6819,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3644,(R Z7422 u83 83),Z3644,Z3644⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5395,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6254,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u119 (R u115 Z2820 115) 119),(R Z7076 u116 116),(R u119 (R u115 Z2820 115) 119),(R u119 (R u115 Z2820 115) 119)⟩,⟨Z3847,(R (R Z7602 u83 83) u99 99),Z3847,Z3847⟩⟩,⟨⟨(R u119 Z1189 119),Z5666,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u112 Z2076 112),(R Z6470 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3121,(R (R Z7182 u74 74) u116 116),Z3121,Z3121⟩,⟨Z4843,(R Z7694 u89 89),Z4843,Z4843⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4923,(R Z7734 u99 99),(R u2 Z152 2)⟩,⟨(R u96 Z1244 96),Z5702,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2156,(R (R Z6526 u89 89) u123 123),Z2156,Z2156⟩,⟨Z3191,(R (R (R Z7218 u74 74) u83 83) u99 99),Z3191,Z3191⟩⟩,⟨⟨Z353,Z5130,Z353,Z353⟩,⟨Z1490,Z5855,Z1490,Z1490⟩,⟨Z2319,(R Z6746 u123 123),Z2319,Z2319⟩,⟨Z3465,(R Z7325 u83 83),Z3465,Z3465⟩⟩,⟨⟨Z651,Z5280,Z651,Z651⟩,⟨(R u96 Z1654 96),Z6138,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),(R Z6846 u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3697,(R Z7454 u99 99),Z3697,Z3697⟩⟩,⟨⟨(R Z1015 u18 18),Z5464,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1958,Z6312,Z1958,Z1958⟩,⟨(R (R Z2967 u50 50) u57 57),Z7117,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3876,(R Z7626 u83 83),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z185,Z4992,(R Z7775 u99 99),Z185⟩,⟨Z1360,Z5730,Z1360,Z1360⟩,⟨Z2192,Z6560,Z2192,Z2192⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7236 u74 74) u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z472,Z5164,Z472,Z472⟩,⟨(R u32 Z1531 32),(R Z5887 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2345,Z6769,Z2345,Z2345⟩,⟨Z3528,(R Z7353 u99 99),Z3528,Z3528⟩⟩,⟨⟨Z694,Z5310,Z694,Z694⟩,⟨Z1770,(R (R Z6182 u74 74) u83 83),Z1770,Z1770⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7043 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3759,(R Z7570 u83 83),Z3759,Z3759⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5538,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1992,(R Z6404 u83 83),Z1992,Z1992⟩,⟨Z3018,Z7136,Z3018,Z3018⟩,⟨Z4742,Z7649,Z4742,Z4742⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5056,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1411 u83 83) u123 123),Z5752,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R Z2238 u123 123),(R Z6606 u116 116),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3341,(R (R Z7255 u74 74) u123 123),Z3341,Z3341⟩⟩,⟨⟨Z539,Z5203,Z539,Z539⟩,⟨(R u32 Z1574 32),(R Z5986 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),(R Z6806 u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3595,Z7380,Z3595,Z3595⟩⟩,⟨⟨Z748,Z5368,Z748,Z748⟩,⟨Z1857,(R (R Z6228 u74 74) u123 123),Z1857,Z1857⟩,⟨(R Z2759 u50 50),(R Z7062 u116 116),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3813,(R (R Z7588 u83 83) u99 99),Z3813,Z3813⟩⟩,⟨⟨(R u82 (R u70 Z1138 70) 82),Z5624,(R u82 (R u70 Z1138 70) 82),(R u82 (R u70 Z1138 70) 82)⟩,⟨(R u48 Z2041 48),(R Z6440 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3094,(R (R Z7161 u116 116) u123 123),Z3094,Z3094⟩,⟨Z4773,Z7670,Z4773,Z4773⟩⟩⟩,⟨⟨⟨Z300,Z5077,Z300,Z300⟩,⟨(R u96 Z1456 96),Z5788,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R Z6672 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3433,(R Z7273 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z588,Z5253,Z588,Z588⟩,⟨(R u32 Z1632 32),Z6109,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2431 112),Z6824,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3651,Z7426,Z3651,Z3651⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5406,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6268,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u119 (R u115 Z2830 115) 119),(R Z7095 u83 83),(R u119 (R u115 Z2830 115) 119),(R u119 (R u115 Z2830 115) 119)⟩,⟨Z3855,(R (R Z7606 u83 83) u116 116),Z3855,Z3855⟩⟩,⟨⟨Z1201,Z5674,Z1201,Z1201⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6484,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3134,(R Z7187 u74 74),Z3134,Z3134⟩,⟨Z4854,(R (R Z7698 u89 89) u99 99),Z4854,Z4854⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4929,Z7743,Z158⟩,⟨(R (R Z1275 u9 9) u17 17),Z5707,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2165,(R Z6533 u99 99),Z2165,Z2165⟩,⟨Z3210,(R (R Z7222 u74 74) u83 83),Z3210,Z3210⟩⟩,⟨⟨Z378,Z5138,Z378,Z378⟩,⟨Z1508,Z5860,Z1508,Z1508⟩,⟨Z2331,(R (R Z6751 u74 74) u83 83),Z2331,Z2331⟩,⟨Z3503,(R Z7332 u89 89),Z3503,Z3503⟩⟩,⟨⟨Z657,Z5288,Z657,Z657⟩,⟨(R u96 Z1658 96),Z6143,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R Z6853 u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3704,(R Z7460 u99 99),Z3704,Z3704⟩⟩,⟨⟨Z1042,Z5485,Z1042,Z1042⟩,⟨(R u70 Z1963 70),Z6320,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2984,(R Z7121 u89 89),Z2984,Z2984⟩,⟨Z3880,(R (R Z7634 u89 89) u99 99),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5001,Z7798,(R Z189 u66 66)⟩,⟨Z1371,Z5740,Z1371,Z1371⟩,⟨Z2202,(R Z6570 u99 99),Z2202,Z2202⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7240 u74 74) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u2 Z476 2),Z5171,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u32 Z1535 32),Z5934,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),(R Z6777 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3542,Z7359,Z3542,Z3542⟩⟩,⟨⟨Z707,Z5336,Z707,Z707⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6190 u74 74) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2688 49),(R Z7048 u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3763,(R Z7575 u83 83),Z3763,Z3763⟩⟩,⟨⟨Z1104,Z5548,Z1104,Z1104⟩,⟨(R u119 Z2006 119),(R (R Z6413 u83 83) u99 99),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7140 u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4753,(R Z7653 u99 99),Z4753,Z4753⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z5061,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u32 Z1425 32),Z5765,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,Z6620,Z2242,Z2242⟩,⟨Z3388,(R (R (R Z7259 u74 74) u99 99) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z548,Z5227,Z548,Z548⟩,⟨(R u32 Z1579 32),(R Z5996 u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),(R Z6810 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3616,(R Z7413 u83 83),Z3616,Z3616⟩⟩,⟨⟨Z765,Z5374,Z765,Z765⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6241 u83 83),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2780,Z7067,Z2780,Z2780⟩,⟨Z3826,(R Z7592 u83 83),Z3826,Z3826⟩⟩,⟨⟨Z1149,Z5656,Z1149,Z1149⟩,⟨(R u48 Z2048 48),(R Z6450 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3107,(R Z7173 u74 74),Z3107,Z3107⟩,⟨Z4782,(R Z7680 u123 123),Z4782,Z4782⟩⟩⟩,⟨⟨⟨Z320,Z5094,Z320,Z320⟩,⟨Z1472,Z5816,Z1472,Z1472⟩,⟨(R u112 Z2287 112),Z6688,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3439,(R (R Z7285 u74 74) u123 123),Z3439,Z3439⟩⟩,⟨⟨(R Z614 u74 74),Z5258,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1642 32),(R Z6117 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2436 112),(R Z6829 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3660,(R (R Z7435 u89 89) u99 99),Z3660,Z3660⟩⟩,⟨⟨(R u82 Z920 82),Z5412,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1927,Z6284,Z1927,Z1927⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7100 u83 83),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,⟨Z3860,(R Z7611 u83 83),Z3860,Z3860⟩⟩,⟨⟨(R u32 Z1212 32),Z5681,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2116,Z6492,Z2116,Z2116⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7192 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,⟨Z4871,(R (R Z7704 u89 89) u99 99),Z4871,Z4871⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28034 ok28034)
