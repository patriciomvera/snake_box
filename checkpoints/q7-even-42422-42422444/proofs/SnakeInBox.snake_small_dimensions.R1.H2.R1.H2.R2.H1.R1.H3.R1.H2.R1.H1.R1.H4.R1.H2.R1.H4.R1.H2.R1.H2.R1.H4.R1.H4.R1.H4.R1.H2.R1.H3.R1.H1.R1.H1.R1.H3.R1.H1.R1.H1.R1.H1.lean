import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s13832 : Store4 := (node (node (node (node (node (lf 57349) (lf 8523341871) (lf 140204310323415) (lf 134149948997646)) (node (lf 113811198713999) (lf 61028197556239) (lf 3326235) (lf 129755928952906)) (node (lf 3557105701) (lf 1108007568553951430) (lf 7895891089861657165840) (lf 3557105701)) (node (lf 11879702701) (lf 1827025) (lf 78074452492296) (lf 11879702701))) (node (node (lf 73735) (lf 1548473) (lf 1144052310303523002) (lf 137448886583316)) (node (lf 14161191059) (lf 5436465225) (lf 3522881) (lf 135255768875116)) (node (lf 1035927981128999046) (lf 67626072694859) (lf 1135007171857055768) (lf 1035927981128999046)) (node (lf 101716973625493) (lf 15503777959) (lf 111059801817096) (lf 101716973625493))) (node (node (lf 1122313) (lf 8486466154191170060422) (lf 140204578889967) (lf 130852890460196)) (node (lf 1253401) (lf 8929206034056162730178) (lf 3342675) (lf 135253487173706)) (node (lf 12550791341) (lf 6241820701) (lf 819747501761691678) (lf 12550791341)) (node (lf 135252279746726) (lf 140203773452463) (lf 111060070252556) (lf 135252279746726))) (node (node (lf 1155085) (lf 119860459299010) (lf 3482023) (lf 9076870031144286797860)) (node (lf 1270064576834289674) (lf 1098999269854716114) (lf 3342711) (lf 1270064576834289674)) (node (lf 11879702695) (lf 14967070935) (lf 8855364989270316662824) (lf 11879702695)) (node (lf 137451705696443) (lf 16846348531) (lf 7453232281387094294542) (lf 137451705696443)))) (node (node (node (lf 1204359) (lf 12819325087) (lf 136905775554777) (lf 90169885884436)) (node (lf 927837191354318991) (lf 114912858300559) (lf 3211559) (lf 137452510462026)) (node (lf 98967590600869) (lf 5973385241) (lf 7600959357463881646096) (lf 98967590600869)) (node (lf 11879686313) (lf 122060556402896) (lf 90169080578056) (lf 11879686313))) (node (node (lf 2617368583) (lf 1630403) (lf 14020088509751603462204) (lf 129752305074196)) (node (lf 46732801187861) (lf 16174948559) (lf 3260743) (lf 135256305746036)) (node (lf 97318121824421) (lf 121510733439179) (lf 9298122867041077215256) (lf 97318121824421)) (node (lf 134702859460773) (lf 139104127393965) (lf 130851011411976) (lf 134702859460773))) (node (node (lf 40134926082057) (lf 118761216090310) (lf 1148555360443547838) (lf 7748524313849688014884)) (node (lf 119307280490633) (lf 8929206034056095482002) (lf 3318163) (lf 134154512400466)) (node (lf 1523886) (lf 16980353243) (lf 900819991636017182) (lf 1523886)) (node (lf 12416639145) (lf 1144046262788145326) (lf 130851279847436) (lf 12416639145))) (node (node (lf 112711552868493) (lf 130306155323595) (lf 3293455) (lf 130853024677926)) (node (lf 103364630315148) (lf 65426781003847) (lf 3277179) (lf 103364630315148)) (node (lf 11745419407) (lf 14967038159) (lf 7896161321232462676012) (lf 11745419407)) (node (lf 8389107741) (lf 8121131061) (lf 129751902421006) (lf 8389107741)))) (node (node (node (lf 872488965) (lf 17114325175) (lf 1702428837122097210) (lf 108861583835156)) (node (lf 10035389090457605750796) (lf 131406606491851) (lf 3326247) (lf 134154512400466)) (node (lf 1368103) (lf 14564384921) (lf 7895918115857467949080) (lf 1368103)) (node (lf 16174686353) (lf 958573) (lf 115457848393736) (lf 16174686353))) (node (node (lf 4765048839) (lf 47834058006599) (lf 1139548161054703804) (lf 91270471270436)) (node (lf 954848893111279762) (lf 14027432081) (lf 3244363) (lf 115462009143366)) (node (lf 101716168335497) (lf 138003676356819) (lf 7895981168451274506268) (lf 101716168335497)) (node (lf 1098981675520925844) (lf 1957999) (lf 78074720927756) (lf 1098981675520925844))) (node (node (lf 900812294115631238) (lf 118761216090248) (lf 3227907) (lf 9076707901557701165092)) (node (lf 2080612363) (lf 12544308438262711230484) (lf 3244399) (lf 134156257230956)) (node (lf 11611185293) (lf 14832803997) (lf 1144014371514466334) (lf 11611185293)) (node (lf 16711622837) (lf 132507191877809) (lf 111060070252556) (lf 16711622837))) (node (node (lf 1171471) (lf 130305886871693) (lf 3277079) (lf 134151559610406)) (node (lf 1302559) (lf 119311441748167) (lf 3391869) (lf 1302559)) (node (lf 16040452239) (lf 14966972575) (lf 963870387895713844) (lf 16040452239)) (node (lf 16980091067) (lf 1117027414004367540) (lf 137448483930126) (lf 16980091067)))) (node (node (node (lf 2483134469) (lf 1441185969646010416) (lf 140204578660539) (lf 129752305074196)) (node (lf 792713258540826760) (lf 8781587041621250719886) (lf 3326259) (lf 1949806)) (node (lf 100617059360903) (lf 16711885001) (lf 7895981166252251250712) (lf 100617059360903)) (node (lf 1482805) (lf 16040911047) (lf 134149546344456) (lf 1482805))) (node (node (lf 11208351879) (lf 127008023109831) (lf 2089087) (lf 108862657576996)) (node (lf 5838725145) (lf 185823237144659) (lf 3195219) (lf 134153707094086)) (node (lf 792726454291169416) (lf 1126021967399051474) (lf 7896107269240841109532) (lf 792726454291169416)) (node (lf 135802102669479) (lf 132507192058063) (lf 90169349013516) (lf 135802102669479))) (node (node (lf 5033271307) (lf 1486237360290619402) (lf 3318163) (lf 129753378816036)) (node (lf 6107389963) (lf 121510330785941) (lf 3211639) (lf 6107389963)) (node (lf 15906218125) (lf 6376054863) (lf 9297942731852075089960) (lf 15906218125)) (node (lf 1531963) (lf 132506990543024) (lf 7453223274187839537166) (lf 1531963))) (node (node (lf 43433863667727) (lf 1062970472298815628) (lf 3195163) (lf 135253218738246)) (node (lf 14899724447) (lf 999917878962176198) (lf 3506557) (lf 14899724447)) (node (lf 8781505959783715618958) (lf 729169) (lf 9371909876321398472788) (lf 8781505959783715618958)) (node (lf 12684992669) (lf 205617131085910) (lf 115458251046926) (lf 12684992669))))) (node (node (node (node (lf 90117) (lf 8523341855) (lf 140204310192311) (lf 135249460641806)) (node (lf 783713206245908614) (lf 61028197523471) (lf 3391773) (lf 130855440597066)) (node (lf 2751766533) (lf 1777753) (lf 7379409277394614468624) (lf 2751766533)) (node (lf 11879702697) (lf 1810649) (lf 7305550239107557474312) (lf 11879702697))) (node (node (lf 2617319431) (lf 1548465) (lf 2072701) (lf 108861583835156)) (node (lf 14094074003) (lf 5436416017) (lf 3547567) (lf 137454792163436)) (node (lf 1035927981531652230) (lf 6107586635) (lf 7896107267041817853976) (lf 1035927981531652230)) (node (lf 134702591025317) (lf 1108016365720617126) (lf 8707773004689676255240) (lf 134702591025317))) (node (node (lf 40133852209157) (lf 8486466157489704943750) (lf 140204578889951) (lf 134151425392676)) (node (lf 1677893641) (lf 8043744303020015894674) (lf 3375445) (lf 9224444004624952574026)) (node (lf 12483674284) (lf 8389369885) (lf 9297915704756752678942) (lf 12483674284)) (node (lf 135252682399910) (lf 1144046262788341966) (lf 115458116829196) (lf 135252682399910))) (node (node (lf 15944059559941) (lf 119860593516738) (lf 3514795) (lf 9224480012531250675748)) (node (lf 1286173) (lf 1098999269854716052) (lf 3449251) (lf 1286173)) (node (lf 11879702671) (lf 14967070927) (lf 9298086847040151207976) (lf 11879702671)) (node (lf 8389107765) (lf 16577880275) (lf 111060204470286) (lf 8389107765)))) (node (node (node (lf 1597575) (lf 17114325179) (lf 136905708208312) (lf 91269397528596)) (node (lf 927837191354310790) (lf 122609439695047) (lf 3227943) (lf 1720402)) (node (lf 11544101029) (lf 14564384981) (lf 9298122862643030704144) (lf 11544101029)) (node (lf 11879686289) (lf 1990887) (lf 91268592222216) (lf 11879686289))) (node (node (lf 4764852231) (lf 1663171) (lf 139105067245805) (lf 130851816718356)) (node (lf 99516339626131) (lf 14027448465) (lf 3293511) (lf 137455329034356)) (node (lf 101716168335525) (lf 138003542139091) (lf 9371909843336049639448) (lf 101716168335525)) (node (lf 134702859460757) (lf 138554573168812) (lf 137448081276936) (lf 134702859460757))) (node (node (lf 110511187435657) (lf 114362699792520) (lf 1148553160883421374) (lf 108862657576996)) (node (lf 119309428007049) (lf 1744981) (lf 3408225) (lf 135254024044626)) (node (lf 11879686309) (lf 14832853149) (lf 927841589400289310) (lf 11879686309)) (node (lf 16711622839) (lf 1144045712428351662) (lf 134149814779916) (lf 16711622839))) (node (node (lf 94568470151309) (lf 114912724082829) (lf 3457297) (lf 135251071254566)) (node (lf 120956816359564) (lf 5839151175) (lf 3309947) (lf 120956816359564)) (node (lf 16040452263) (lf 17114587351) (lf 9298122878036193493036) (lf 16040452263)) (node (lf 12685107381) (lf 66528305913909) (lf 130851414065166) (lf 12685107381)))) (node (node (node (lf 1409359877) (lf 12819226783) (lf 1702429936633724986) (lf 111060607123476)) (node (lf 10035389090457605734408) (lf 122609439694991) (lf 3195187) (lf 135254024044626)) (node (lf 1324083581899038726) (lf 14564368585) (lf 819747501359038488) (lf 1324083581899038726)) (node (lf 2506804) (lf 892965) (lf 1114120) (lf 2506804))) (node (node (lf 9597689991) (lf 1468216364308684806) (lf 1139548161054572732) (lf 7453232293481722200100)) (node (lf 954862087250813074) (lf 16174948553) (lf 3260747) (lf 9002956972751445442630)) (node (lf 97318121808009) (lf 138003676356811) (lf 7895990175650529263644) (lf 97318121808009)) (node (lf 1098979476296204436) (lf 1648379043718479918) (lf 6051198665889813790732) (lf 1098979476296204436))) (node (node (lf 900812294652502150) (lf 1663051) (lf 3260675) (lf 9002956954059747770404)) (node (lf 3959676939) (lf 134704738771155) (lf 3260783) (lf 135255903092846)) (node (lf 15906218149) (lf 16980353229) (lf 7600959365160463040542) (lf 15906218149)) (node (lf 12416524441) (lf 132507124990160) (lf 81373390077966) (lf 12416524441))) (node (node (lf 25840603766799) (lf 990906280989769868) (lf 3293463) (lf 115462009143366)) (node (lf 253967) (lf 135804250415315) (lf 3416479) (lf 253967)) (node (lf 105015105872015) (lf 17114587295) (lf 963886880704348244) (lf 105015105872015)) (node (lf 12685058221) (lf 1135041812513849524) (lf 108861181181966) (lf 12685058221)))) (node (node (node (lf 2483200005) (lf 1564861) (lf 1144052860663513306) (lf 130851816718356)) (node (lf 936845489248256140) (lf 8781650092566125297806) (lf 3350935) (lf 1998964)) (node (lf 127005875364007) (lf 14564270233) (lf 819754098428903448) (lf 127005875364007)) (node (lf 3557072917) (lf 16040911015) (lf 135249057988616) (lf 3557072917))) (node (node (lf 13355835527) (lf 8486466157489772093634) (lf 69827243729007) (lf 111061680865316)) (node (lf 152834129723398) (lf 185823505580115) (lf 3227987) (lf 115462277578826)) (node (lf 828755251310133384) (lf 1126020867820241098) (lf 7896161312436369653788) (lf 828755251310133384)) (node (lf 135802505322663) (lf 132507192058031) (lf 9002749775282748817420) (lf 135802505322663))) (node (node (lf 122891) (lf 120410416455883) (lf 3326211) (lf 130852890460196)) (node (lf 1270046982769180682) (lf 134704470319253) (lf 3252619) (lf 1270046982769180682)) (node (lf 8707709976289488437388) (lf 6376054815) (lf 963870387090407464) (lf 8707709976289488437388)) (node (lf 1007675) (lf 16577896691) (lf 7748371179367729233934) (lf 1007675))) (node (node (lf 81605370651179753903570950) (lf 1695823) (lf 3244315) (lf 137452242026566)) (node (lf 122058542669966) (lf 1108007568621101266) (lf 3539325) (lf 122058542669966)) (node (lf 1450033) (lf 1585318752055656528) (lf 9372081014206750490710) (lf 1450033)) (node (lf 16980091053) (lf 140204444672231) (lf 8707809036785230168078) (lf 16980091053))))) (node (node (node (node (lf 90119) (lf 12819325111) (lf 9372063017957968363734) (lf 137448483930126)) (node (lf 927828394321764486) (lf 114912858300615) (lf 3473693) (lf 134153975529546)) (node (lf 3557072901) (lf 5973401685) (lf 7600815242275805528080) (lf 3557072901)) (node (lf 11879702673) (lf 1810641) (lf 81372987424776) (lf 11879702673))) (node (node (lf 4764803079) (lf 1515697) (lf 14020088513050675347548) (lf 111060607123476)) (node (lf 1220629) (lf 14027448525) (lf 3211591) (lf 134156391448686)) (node (lf 1384489) (lf 8255135827) (lf 7896134288639582126104) (lf 1384489)) (node (lf 134702591025301) (lf 1941613) (lf 115457848393736) (lf 134702591025301))) (node (node (lf 40133852274697) (lf 1646665) (lf 140204578824415) (lf 135250937036836)) (node (lf 10330573028832560971784) (lf 8929188018558074372242) (lf 3424597) (lf 129756465823826)) (node (lf 1425580) (lf 14832853205) (lf 7379481342685233922078) (lf 1425580)) (node (lf 3825541145) (lf 1144046262788341934) (lf 1146892) (lf 3825541145))) (node (node (lf 24740957921293) (lf 1679437) (lf 3211535) (lf 111061815083046)) (node (lf 1946329101) (lf 1761367) (lf 3219847) (lf 1946329101)) (node (lf 16040468655) (lf 17114587355) (lf 7896161319033439420456) (lf 16040468655)) (node (lf 4094009373) (lf 16846315731) (lf 115458251046926) (lf 4094009373)))) (node (node (node (lf 1597587) (lf 12819292335) (lf 136905573990584) (lf 7453232284685629177876)) (node (lf 1187857) (lf 131405532717255) (lf 3260711) (lf 129756465823826)) (node (lf 12080971941) (lf 14564384969) (lf 819740904289173528) (lf 12080971941)) (node (lf 11879653521) (lf 1892547) (lf 108860778528776) (lf 11879653521))) (node (node (lf 319495) (lf 1728707) (lf 139105067245789) (lf 134150351650836)) (node (lf 99516339658901) (lf 14027432137) (lf 3342663) (lf 137455463252086)) (node (lf 92919941079177) (lf 138003542139083) (lf 819742004069253148) (lf 92919941079177)) (node (lf 134702322458773) (lf 131957301805228) (lf 78074720927756) (lf 134702322458773))) (node (node (lf 756688309946753158) (lf 118760746303624) (lf 3195139) (lf 7748542328248197529636)) (node (lf 101165338624136) (lf 64327135158293) (lf 3490145) (lf 9003083080138081812562)) (node (lf 15906250925) (lf 14832804045) (lf 981884784928833566) (lf 15906250925)) (node (lf 12416622761) (lf 1974385) (lf 135249326424076) (lf 12416622761))) (node (node (lf 112161729937549) (lf 130306960629963) (lf 3211543) (lf 137450094542886)) (node (lf 120958896808084) (lf 7986667603) (lf 3342715) (lf 120958896808084)) (node (lf 12819226767) (lf 14967038111) (lf 7600959373956556062766) (lf 12819226767)) (node (lf 12685107373) (lf 1135043461982863572) (lf 134149948997646) (lf 12685107373)))) (node (node (node (lf 2483101701) (lf 17114325167) (lf 139105067032763) (lf 115458653700116)) (node (lf 79724190736521) (lf 131405532717199) (lf 3277107) (lf 137453047332946)) (node (lf 161630893957126) (lf 16711885013) (lf 7600815246673852039192) (lf 161630893957126)) (node (lf 20535787572) (lf 958501) (lf 129751499767816) (lf 20535787572))) (node (node (lf 11208302727) (lf 1468220762355195910) (lf 1139548160517701820) (lf 7748380198661611896868)) (node (lf 954862087519248530) (lf 14027399313) (lf 3293515) (lf 129755660517446)) (node (lf 101716168319113) (lf 138003407855819) (lf 819754098697338908) (lf 101716168319113)) (node (lf 1098981675319459988) (lf 1648386740299874350) (lf 81373255860236) (lf 1098981675319459988))) (node (node (lf 1006739467) (lf 1486230763086635018) (lf 3285391) (lf 9076743930354720194596)) (node (lf 6107160587) (lf 119311307530389) (lf 3285391) (lf 135256305746036)) (node (lf 12684992653) (lf 14832738461) (lf 7896161313535881281566) (lf 12684992653)) (node (lf 16711622825) (lf 132507124990128) (lf 81373390077966) (lf 16711622825))) (node (node (lf 43432789811215) (lf 1062963875027697804) (lf 3326231) (lf 1622086)) (node (lf 12751986830) (lf 122609976631495) (lf 3441021) (lf 12751986830)) (node (lf 131404458746023) (lf 778329) (lf 9298122893429356281928) (lf 131404458746023)) (node (lf 12685058205) (lf 2023543) (lf 7748542316153569624078) (lf 12685058205)))) (node (node (node (lf 1105927) (lf 1564857) (lf 1144052860663513274) (lf 134150351650836)) (node (lf 936845489248256136) (lf 8781650092566125265038) (lf 3375425) (lf 2015350)) (node (lf 819750800968704134) (lf 16711884953) (lf 900819991233363992) (lf 819750800968704134)) (node (lf 7852171301) (lf 16577781959) (lf 137448081276936) (lf 7852171301))) (node (node (lf 13356032135) (lf 7896134315035445444742) (lf 14093884496544902398014) (lf 115459727441956)) (node (lf 152837887819782) (lf 185823505596499) (lf 3277139) (lf 129755928952906)) (node (lf 828759099802173576) (lf 1126021967331868874) (lf 9298122869240100470812) (lf 828759099802173576)) (node (lf 104465954168998) (lf 132507191861423) (lf 91268860657676) (lf 104465954168998))) (node (node (lf 5033287691) (lf 981897982156300482) (lf 3350935) (lf 135250937036836)) (node (lf 1270064574955225098) (lf 134704738771093) (lf 3277175) (lf 1270064574955225098)) (node (lf 1433647) (lf 8523604047) (lf 7600959370658021179432) (lf 1433647)) (node (lf 16845873339) (lf 16846332147) (lf 90169483231246) (lf 16845873339))) (node (node (lf 81605370723237347941498886) (lf 61028197556295) (lf 3277083) (lf 115462277578826)) (node (lf 1351717) (lf 1108004270019068102) (lf 3359103) (lf 1351717)) (node (lf 3288719401) (lf 1827037) (lf 76974940848136) (lf 3288719401)) (node (lf 16980091037) (lf 140204444672215) (lf 129751902421006) (lf 16980091037))))) (node (node (node (node (lf 141837671120900) (lf 12819325103) (lf 9372058511608756486326) (lf 90169885884436)) (node (lf 927837190414786694) (lf 131405666967755) (lf 3490077) (lf 135253487173706)) (node (lf 99517413531813) (lf 5973385289) (lf 7379481334988652527632) (lf 99517413531813)) (node (lf 16174686383) (lf 1777873) (lf 81372987424776) (lf 16174686383))) (node (node (lf 122887) (lf 104466222612656) (lf 14020088513050138345532) (lf 8707809040083765051412)) (node (lf 46731190542357) (lf 14027448521) (lf 3227975) (lf 137454926381166)) (node (lf 22542605918217) (lf 8255135819) (lf 7896161310237346398232) (lf 22542605918217)) (node (lf 103915996881045) (lf 68727060930637) (lf 8707809033486695284744) (lf 103915996881045))) (node (node (lf 40134926016521) (lf 119310502125705) (lf 1148555360443678942) (lf 137449960325156)) (node (lf 101715094446217) (lf 8929206032956583854226) (lf 3490133) (lf 130855977467986)) (node (lf 1523884) (lf 14832853197) (lf 819754098831556638) (lf 1523884)) (node (lf 12416639157) (lf 1080995317645164718) (lf 129751768203276) (lf 12416639157))) (node (node (lf 112710479126669) (lf 59928551710733) (lf 3244303) (lf 1359910)) (node (lf 10478164998020038557708) (lf 48934106587207) (lf 3244411) (lf 10478164998020038557708)) (node (lf 12819226791) (lf 14967070879) (lf 9298122875837170237480) (lf 12819226791)) (node (lf 8389107757) (lf 2007157) (lf 1163278) (lf 8389107757)))) (node (node (node (lf 13020315782) (lf 12819292319) (lf 2056315) (lf 91269397528596)) (node (lf 9346855575561) (lf 113813078204559) (lf 3309863) (lf 130855977467986)) (node (lf 12081004709) (lf 16711885015) (lf 7895909108658213191704) (lf 12081004709)) (node (lf 16174686377) (lf 16242229442) (lf 111059801817096) (lf 16174686377))) (node (node (lf 581639) (lf 1630279) (lf 139104664527037) (lf 135249863294996)) (node (lf 810733705035423890) (lf 16174948557) (lf 3195211) (lf 111063962566726)) (node (lf 97318121824393) (lf 122610245066955) (lf 7895963154052764991516) (lf 97318121824393)) (node (lf 846777897163456660) (lf 138554371571884) (lf 7453124193896525578252) (lf 846777897163456660))) (node (node (lf 900803498022609030) (lf 972891882211819656) (lf 3219847) (lf 8781559996377811468324)) (node (lf 118759605084296) (lf 102762974726248130400632852) (lf 3514795) (lf 130857722298476)) (node (lf 12684992677) (lf 16980353237) (lf 1135007172259708958) (lf 12684992677)) (node (lf 12416622745) (lf 132507192107185) (lf 137448349712396) (lf 12416622745))) (node (node (lf 112161730035853) (lf 121509793849485) (lf 3227927) (lf 9002920926362240368678)) (node (lf 120958896808076) (lf 7986667591) (lf 3375485) (lf 120958896808076)) (node (lf 16040583343) (lf 17114587343) (lf 7896161322331974303790) (lf 16040583343)) (node (lf 12685107357) (lf 1135043461982863540) (lf 135249460641806) (lf 12685107357)))) (node (node (node (lf 1409392645) (lf 17114325151) (lf 140204578857179) (lf 1212436)) (node (lf 97316511015049) (lf 131405532684431) (lf 3309875) (lf 1933420)) (node (lf 161631296610310) (lf 14564368537) (lf 7895963151853741735960) (lf 161631296610310)) (node (lf 2506810) (lf 16577847527) (lf 130851011411976) (lf 2506810))) (node (node (lf 13355786375) (lf 1468220762757849094) (lf 1139544861982818492) (lf 91270471270436)) (node (lf 954862087519273109) (lf 1728595) (lf 3342667) (lf 130855172161606)) (node (lf 828759099802173604) (lf 999920078253867210) (lf 963870386285101084) (lf 828759099802173604)) (node (lf 9002857885867424645268) (lf 140203907735783) (lf 9002677717688710758412) (lf 9002857885867424645268))) (node (node (lf 106507) (lf 1486237360156401674) (lf 3293443) (lf 9224317882944665042980)) (node (lf 6107389983) (lf 134705007206611) (lf 3309935) (lf 137455329034356)) (node (lf 15906349229) (lf 16980353181) (lf 9298122870339612098590) (lf 15906349229)) (node (lf 16711622809) (lf 132507124760752) (lf 90169483231246) (lf 16711622809))) (node (node (lf 43433863553039) (lf 1062970472097464460) (lf 3408153) (lf 129755660517446)) (node (lf 14899470478) (lf 135804116164807) (lf 3473789) (lf 14899470478)) (node (lf 131403384938639) (lf 761945) (lf 9298122900026426048596) (lf 131403384938639)) (node (lf 16980091061) (lf 205616728432726) (lf 111060204470286) (lf 16980091061)))) (node (node (node (lf 1006706695) (lf 1564849) (lf 1135045111048782010) (lf 135249863294996)) (node (lf 936845489248239752) (lf 8781650092016033906830) (lf 3408193) (lf 2048122)) (node (lf 1035923583082487942) (lf 1794139) (lf 927841588997636120) (lf 1035923583082487942)) (node (lf 7852171285) (lf 16577781927) (lf 108860778528776) (lf 7852171285))) (node (node (lf 891803995215036551) (lf 8486430125394151096454) (lf 14093884496544365527102) (lf 1343524)) (node (lf 152837887868934) (lf 133605092909203) (lf 3293523) (lf 130855440597066)) (node (lf 828759099802157192) (lf 8389369941) (lf 9371909845535072895004) (lf 828759099802157192)) (node (lf 135252682408119) (lf 140203773452495) (lf 108861046964236) (lf 135252682408119))) (node (node (lf 614411) (lf 113263389532354) (lf 3449251) (lf 137449960325156)) (node (lf 1270064576834273290) (lf 134705007206549) (lf 3309943) (lf 1270064576834273290)) (node (lf 61026049777679) (lf 8523603999) (lf 7600977385056530694184) (lf 61026049777679)) (node (lf 16845889723) (lf 16443662547) (lf 91268994875406) (lf 16845889723))) (node (node (lf 81605370723245044522893318) (lf 43435743043599) (lf 3293467) (lf 1654858)) (node (lf 29139809902597) (lf 1108007568621101254) (lf 3383707) (lf 29139809902597)) (node (lf 3288702993) (lf 1827033) (lf 76974940848136) (lf 3288702993)) (node (lf 1564735) (lf 140204444672183) (lf 130851414065166) (lf 1564735))))))
set_option maxRecDepth 524288 in
private def p13832 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf40a487f3823e05143f8c20503921fb2232c1490fda051203fc28104b2119403f47ef86e20dcc1e547ed831207b411347eb823a1fa610281488fcf0eac1d681f706a610ca1dec2a9077a061c1eb47e5874208fa3f1c3af0fc30eac3efc2af07ad1f761b680f68fb702fc11b847509591f6618584fe8faf0e5c22084048e570f141e5872b023d1f5619a82608fa708241b380f88fa3115c08a47cf813e1f360c281448f970c3c205440383aa10321b5c36b0805083e10780f88807084420184488f930f8438747c782d613c23e2c145040e051a0dac347069a0b1a0d9c1b5044206ca1e9c3d707a6061c3e1c14d02891f0618f827b0e211efe016815f089d14b6092810c887f080c21f40bb88e202ea286c52d01721432242c46109091ef6078815d0115139e21d84e688f3016c01384788f7700d409680528f7308a41c747b7825a042a3dac0f300fd1ece0af8029022513c60ac814486f713c41bd47b1825a1eb23d7c27104bd1eb601a811e83eb03ac07781f501651eae189830b04751ea60c2809e8f4f09441c082fa8f4b1d6c0c9407789e201da06ec45308b603723d1c0f901151e860f98181044d1e7e1cc823e8387108420e834903851e761c8869a8f370e4435c4799855e0f623cbc3910b951e5601681148f030bb43c04793855208fa24ec49d087d1e461c886c88f1f09f424d478d892a114a3c5c5890026181a21bc421083607c421b41c383ee10da0e0c1c3043a070216cc0a105b20b1a3c4c31f05ca1e12198c32b06620e223c3c01b0c151e161f282c88f070c8c14f4781805a02fa3bfc02d022d1df625c877b8e6a02fa251c4dd09451de601882348eef00542c54775833a064a3b9c01708b11dc60618013004202f423884528edf007c22c476d88b2125c0c9476b839206fa392c1a30e491da6158809c8eaf069c087472b8552063c1ec46bd872618fa271c2e504f6090a26ac22909970e6424f446d832611b405e44c9832e120425b44c586460af2251c3f9057a10e418f8420893700bc3ab4499839a1caa003c49b000d120624d849888ff126c2404475893611d223ec4c908fd11ce264847288d7138c262445b89aa11f21bdc4cb06f5001e22d8006889b1134003434b845a11aa12fc22b04bd0b1611682c4858708b416142c1845a0b02120c229048108f6114823c847f08a411f42c7845a0b1a164c22d05910976115825c84c308ac13040ab869602aa250c3930d79086610c84a309411d9e1cc82970e3b00ec121429f84b21c7415e4299853e0e0414c446780b6119a3b2c3df071d1d8e0b4803901151d86116871b87ca0e3a370c02b0dc112d6209871b09691d7e0ac814688a7114c003475d82d200e4091408f811e01f23adc6dd09251d6619282ba88d31324234475785de08da3aac32505791d4e01b800e88a311440034751806a003a1fbc23707ee12a426ec4d509b913a626a84e88ddb1bb412c470580ae1c123a7c05f09b70c9c12c44d1822e115e0038457091d0ed621d84db09a20ed23a6c1db089d1d2e0ae844e8dd70bac01784a489cf104c27382bc89cb00bc17784a5846e001c25284e50899135e21d83b488cf03cc013807f000e1bac23343b38316026a12ac3b304aa1ba426b424d86ca112a063c0c70165092e125838704991d2615683470711109e15a809a83d307a421340e783ca0194073474787be08b405082db058d133e0b48148890f133c243474587b60e3a131c229051e098a3a1c3990785117e27a845f098a0b42263c1510215118e23184c688ef07a4073446b81420b12230c46108d50316062847701cd13661fc849309ca1362279c12d0219120e2468495032511de24184f308ed1d0601c800e89e313cc278473f80ba095239ec2bd097b001c25e84d508a51cee1cb83c28e730e6412146f786de0e222b6c34b01dd090e1148242815707d405580ec8aa707bc0764545840a089a24fc3dd071d01de24f821880e701cc03b80750a8901ce2a980730ad9127624e821888db1bdc236435786ae03ba27fc3690711133623184cd06f5127624e84fd89fe13f239bc25b066d1cd6272846c8e470c6420544bb807a1c8a23dc0e10976136c23d473385660f62398c1df02911cbe1f0838e8e5b0e841c7472b83e60624113472986a610da393c1a10e4b04ac0864721815e1c8405a47238742048a390c317019d1c7e1cd838e8e0f0c6c06740f5841203d2232c46509ca12ba244c70709111c7625884ba8e37132427547198db612ba38bc399071d1c5603f848b0e27136c23347118456098a387c397071d196e050800e89670e6432d423b845208ea22ac00301c211f422a84b304b1139e25d84db09cd12ae0d6810e88e313542384491899212aa22cc00708af116422b445d88ba1242386c491046e1174256447981e6038403f847909ca1192227c44f022d1c2e15e8709846e1294383c4e5097112c626d84b08e0b039406f46fb832a1bec15d44bf899212fa381c4d509791c0601881148dff08ac1c746fd857a065c37dc4bf0992125a37cc02902be045a37bc4e509251bd608a844f8912113c24981968de71b6c24946f1833a065224ac4d509291bbe12b86ed800e12c4375c4db08a11ba626484b48dcf017c12c46e58076003a371c27d0dc3096411b86dd095d1b7e019800e8dbb139425246db89ca122236cc031022d) (ReplayFast.packedGroup 6 0xa402d88e188ae1be245dc42b11760ee246fc6db0df12376123823c91b710ac1f948d98eae1c9c11348d7864220a43f282bc91ab054c08548d382a620022fac05f00b617d2070c0f301c123460168834919f0e74006872e919b1f9c08748cb83b6065a463c05b004e03cc463845290c308fc430824291930c940ed889580b6009c079889508a5231e23880be8eaf053c3ab48c582d612ea430c28f10c2202a461c1d9029123060a884aa917f0544087485787e21ec642b83ee8303201c3d8812d0f6e04840868181041a20cc11342bf857e0e3a45ec8330f4122ee20d820b089522e61a98278916f053c0d4c1a9021d22d60b484ba91670fcc1f681d10f95108e211819907e5134601684d08e9713c43a5875e86630e2419882d7058122c622b87b2913b22740cb48af8646130425b84c505ca090c13d86e68ed300b43b3457182c215c22d7c0570b5d15c60b3857084d71da4199832d04d5225622d80e0911b05143a5c1d90e951f9625f84de8ed31c443b48260859b1c44166825e8ecf123c24b836d912a045a14bc009052e21143b38171011608241b6474980120a5444642cd84b61f943a4827685770b3415d425980be09fc3848258881b072c20646e184fe1b82456c0f30bad186634680a10c311dee3bd819681f70bac26240f590e203d407d842091570af4454c0bf01ae065a44cc1f90b71216607988988c0f0dc407c41f98032005c30340e981d207be0f781f9028d06360278053031a2162453c5c7002e1862452c5cf002e1882451c48f1143125c43145b7833616da046c2450119227e02a84588907120c08a489d81c2226e23e84968c870bbc3ed461d8c3a006c321489985de02fa046c08d00a1225e16982c0912b1fe40cb48938056016c22c48918246072408f488d911a1c423bdc77b09251c26015884685731c2415c488f8372048a256c4ad09821f02446c84502e21f4c045488b89721bf439a80d381a602fa444c48109d9221e191805f10211ca6394841e910b005400d858491070bac01782368427084c07c406d82d6048a035c06b00da0d54076426b84d60e24142825e8ed30a2c135406f80d61da4037486b84e221ac3d74881839e0c44067487f85d600bc385487d870a0a7243dc1f310f307ac0a3426f814206ca135c26b04dd20c61c28831105d21de388883f09fd21d610381228ae3089c0dc857090e70df41bf82e28ae304c4090451b8ae2151c05c851a90e30d9c07b486f830a0272436c16b100521ae1b187c70fee0aac14e486982d6047a3cfc28d0e221e7c12f4867868a0d341304865850e09ac12f47c1846e1f0415e41b5866a1f540da87108ddf0c8c02f86ee90c7065c36c87f983b205740a4415582aa1fe2137c26f071121863a48710886f0cd43ea84db04de10da383c0cf0e0e2126188823a902312f415d430180ba0c023e8c02d0fa11f6e01787da809b04b402647f5840e20423f5c1670fd51f3e0c587ce89771fd425d413b8072212209cc13b044a04e242fc15310291fce3f988088faf0f843eb47ff82d61ffa42ec031022507a61a181e888ef0d0c23b4277874209da20cc20b0831216e0a9810e90470484091812b0252208a42cc2ab0135215e0fd834f869e10d219ec2290e590cee19e837d067517ce2f985ff04fa17da1dfc3bf0802112a124c39d04911c3e1ed870f07ad215602f83230e79214e0a9814290a30bac3c1484f873e0e3a426c3970e89212e14a8710905310ec1fc44db84e20982242c485012510fe1af843e896b017c0ed832709b610ec25a4233908600c4256823282b706040ad42a7854e20a217cc36105f121260b4811e86db0db407c418b8316027a423c05b000d21160b881488f3f1ce43a4879e908700c4003478380be1e0a420c2850e210a9e12082a7048511ee3aa832508f520fe13082a50e210ee61ee842b083d0aa61dc82a907ad096625b82588fb305b40b182268f0b0dfc1c08251047906d615283e5036a0f943c287d9058d0f061ee842b083e10741c782150782093237dc1d90df51cee220873a907b00ec14780849077002c41cc397106f0f8c1c748358f1a065a419c1cd038e0482180c02b04fe129215ac30d056a0e2217ec30106fe0bf2418c37d070a0a6a405c28f04bd1e4e405879307ad1cce399879307b120be1d0803d0fca090c1868250905b0e7c397482b852a097a3ddc2eb0571109e1b1829c809b00d402681cf0219013602684270f7520a6128824081f7085c1b980fa86930d2421a472b87361caa413c43507e520960a38149029e052c411c167044d207e0a8881e90430aa41de81450296054c1ec481f828a051c3e28810903b0df413c441986ca1064224481b842a082c0a447e9841a1fa21e5c36f042211221e1c3c30796061c1ec481984be1c4411f82430e930d843a4481782a60eba408c151098e2034408810e902b051c0a288138216043c40781eb102520460f588109027081c408c183044d203e08781cd021504d609a810c901b054426381cd021d1f9601e87e490170acc1eb4807825a201a404c039073605dc0914807821607cc0864277807a090a13ac277070a09d2402c0350262047214fc321053d1fce0b4803907361fcc2674803829207b40a2480182d605123ffc39b07951d2618687488ffb0a0412c47fb82ae1fe60ee81468fef056403647f58742)) (q (ReplayFast.packedGroup 6 0x7441d283e7081e0d1c1c4836506ce0d8402085770aaa15e421284ef09fa102c1fa820280830abc181834707120ccc1b0836708f60de41bb81d107ba0f9c20783070612010421284f709f21184243827300c211dc02580ad00ce146428885250a0201d40bf8090809714e41c782490e4501060e885750ad614a4391824f015a012c020853d01ce142a21fc7150fd606b40d580a5075e10ac1d582af07ba0fb40e883a507ce103c3fc834707120c74187840906960e3c126841d066e0f4c13883b107360f3c1dd856d0b6e089c0ff820902fa0d7c1a0c341067e14f21afc419059d05f62b785770aaa15e42b285270ad205f40f3835f038a127220cc4c308c613f427c84250aae10fc2bd424d88560eac20c83b704991fe63f581ab08560eac1ee83ed03a21cac1dc820b044e0f3c22587f587f60e3a38ac3af08560eac15783dd07da0dfc38a82250e551c561bf837d075e10ac1d582af050b0f741f687eb03a20ccc139840b0e1e061c27841bb86c60cb41428388837306ec0dc82268b672204162443d82be1c520cfc43d033e06742d947a5873a08ac41b478780761e7a3bec75f0fea13c23b7c7870c6116ee1c085ba842700f41d0811e810b021410980868eb708b441c460f802a1dba222c1270c1d110e005838d040a21d2112c443088a102c11283d68b770a441e145b7831e04da21ec5b70b75080e101843c8e570f743fc46e1835a12ac481890d07e1039e0bf80e687c30e2c1f8424f87c20e3c1ce824e89070904241823e85570d341c44081855602021f5c2e907ee08dc15c83eb0f490466090810d023e04640854175863e1b82076c1750e560844091409d845200f4007406f80de02741c280ec8b0b1d6c2c280110b691d6e00b80130af904c602a81308e8701743fe449b85da1df415e441383d6104a23dc363054a0e22232c14b1036089a1dec183044a087c23243ad89e20eb41de87ae858f126c3ad8196841b0f8c16382c506520bcc1c4411b80b603cc175847a8103020443741198232046c10643d188821cec1e183d10f3107d61e387cd0e8502c60fa80b09103220405848bd80ae0044229485d89360bbc25484dd105102ee05d84528fdb063c0e48226890b07ac47740e781ce01942424403831e1c3c2014571806a15c23e6c21508911ef610287ec8ab707c411341ed83da13360ef822686f70f7c16d834a86bb0d7415084cc86870d0c1bd81e88a830d34156838880d30ac403445138a82144c05c855a841b083445e44d989b2065a049c19b033a18b2023c04701251e161b187848e2b00a43bf80f30e2904c600b80e501b904be0978131044d1e0611081cd015d0a7e02e827f053d1c36386885c876700ec11e89090e21062e3c087bd0efd01a6034818a8137026c1d987cc923f125c0cb491d87ca0b0248dc27d0e9d2466176873c81bb009c07980dc922f00f4480408f811e114248ac02b08b1244e114872e922300b4446490f873a1d123b9c2eb0959158e02b87728ab30a0447545438ab2158c03c85428f1b10ac1f7471f89120af22a3c3e5045a1c7a29ac78d032903462a380d10a69141e11586de8a07141c03c8502921b075444fc1890279120e1b482fa8863102c3e5831505890d262188349090610d2219c1f708650fce1ef83f280cf019c48741bd837a06fc1cf811e8267052c099810a8a8b00a444f44d787420602241c2d71215104e0e38544868b10ac1dc841d06ca0d1419b435189ae10ec2094297821e042c0cc8125090502be05780b306a203ba0b7c297001d038602d80e082cb05bc0b244e989d20c8c192868889d31a54193867c89a7063c085430b90ce0c2a209c41309d2134a303c33b06720d1c12f43d987b20f22094c1291219020e0418607010d047601c811c921f0d5407740ad815a03b2486c14b0215242e1ef82c690ef08340c3822686170c2c43b4909868a0c2c483c361071124160e381cb07dd075e18e81d7081522561928894811f1c4c0474903835a0432296c52d0fa119761ce865c8ae30e7c2b8433187ca0cc23dbc0350f6d1b8602e86e0909308ac38d4181806a060221bc3e5086d0136112804c80db0e6c036431b86362122480c22b001d23fe01c800f11fb0e343b546e584521b9247cc16b0736047a3b5c75d0276133c0b982050ed5223e115872e904320841e2416582ca089a399c18f0e65222e1ee833c8ff310ac20d4173873e00e40b4888f02e51dee11586e48e73054c2554457851a1ce208bc02d01b3115c46887f9022d035601782eb11f2222c06c80d50ef523e601782eb08a61cf447c88d081a7034c0cb475384521d4a067c0cf070603ba47dc02d0ed905ce09d816902e61192430c28f0076218246dc22b0e811c76147871c836307dc0d843af88560eba403c42b07551fae1ee88da8f6f201c09687b702961faa47cc47101ae02fa445c02f05d6222c15e48f78326066408681250e0105ce0dd8173024523d619088f384fa21fa3f5c7eb044d139e17484e691e30f6c37f4423892a13a40ca84230821213e1ed884e90d721ac26d48ef840a0782476c48f0f6523ae19186e691d303cc23d424d871610ac1dc841d0fc6087c126488d911a051a0b1c14502c61f8a473c1db08760c9c444c1971112104a472c1590ebe136c1388415075d085e10b844a878300341e08148875b056413883ac91c7) (q (ReplayFast.packedGroup 6 0x58414687af04460e643c3803d0e22097c197832910e209a4106838905e20c6c16280b103820f7c42f81b30a36024c31f4161851a0e643d5871104be219c19780b384d20e22030c0b3051a018412f40bb856607d2030c01304460a341cc806104760ab4388832f02c2083405d83c280c3004c146839905ee0bd4178871100c20abc0fa41318f3a1a8a059c28d01661c4205dc7cd08920f1c10f8798816702cc1a3801307320ce41b285ba81670a3412f401384460a343c380b30f3e007401b81b50e220c7c0e7817d0262189c2d38013017504c63d785c30c2a04c42f240bb8bf6189c02d80f3018602ea0bec225051a088c059879f0e220c7c01b801d0f0e08ac0be87af09aa08d42c085ed0b5a22f438182ba846b161402d813112321f242e6417d844a073c146879f0e22097c18f8037003a1e1c0be85950d4217a40098234844b088c0598616839f0e9414687110666088c0da825f044a0e640e7423580b62462112c399070e0abc156873b05f608ea111c0090f3d07be0f78019002216220f7c5b9002a15f2059c28d01661ebc146839901661c4443281cf8456088c1e140b5824e18fa059c399051a02cc05a81cf044a1c4419680b0839f073c38340b5806e1e7a059c0b3044a07bc05a422587320a3411240b3851a0e6405982258f5606d443384d505c102ce14680b3016a0c6c13580ef0ada0d5412e4223882e0e3a10cc3930d89085e0e681d3016d025e38484ac8107089c3ec8033012e020a10ac05d08b108461b583cb0485081e17484ac82eb0b940ba41fb81e602fe17580be82b7081c2ad408983f60ea40ad4069909620ac14a884502e21f4c0a280690111081609787ac8407052438881d9063e0382100c293071107fe16982f3058107ce0de84cf04f60764163407b84f601ea0f4c27b03d107ae148838883d3016c01387b483cf1f7407b83710485079617680be83af0c8c23c41c58372208a0dec7110ec61f4c26741ab8b6602d20c8c3290711037602d80dc830f0d140204185805e21620bfc05b087905f61cb83d081db0e6c076417b829e119203fc05d00fd05e614783b282df00ec0b740a7814a029a0b6c00d071d02e61cd80b882c30c4c2a0414d86e6085a08fc3dd117503e609488d881cf05843e140d3806e2402021c4c10086009400382eb0982120425c873501a50316388836710e21f4c07c816d029102e6004806d02d6200408f88910f7a0522056c3930bd1010e25c82eb0e6a1b740128235008602f2055c1850f8a05e2053c01b11310246018870c80ef0e5436a4075863e1b8a033c19b0ed901162ae8505008a1452032c2a508f61bdc39540478b0e111430440418fd601041ee842b07da07440f9814d044e077c20e8149042a1e82020c3dd08560fb41d5804100161fac0e8804700ca107410883ff037d01960f5820510ee1fb40de4061868e241a023c3dd08560fb40208047045a08a417e830f05f20ff43954047808e0104116822b075e01841a3833680c30ebc21583ab055e0f741f687eb03a21cac1dc81eb0416089c1e783d2808f01041c683af08560eac15783dd07da1fac0e8837f008e101c205404b8a1a14da020c3af00ca1cac1a3804108560eac15782850711010624f83af00ca1cac3f5842b07ba10740f58041056e0eac15783ed03a20e941f3840f06060c7418c830f00ce02ac1e9806107620f3c1cd83bb0826089c0ff8209014602940d68137009605f41a0841905a1019e1ee842b07da0ebc032872b0fd6107402081eb056e0eac0e88067035e042c0c784cc80cf0c741bf8347066e09c40584065875e10ac1d582af07ba0fb43f58065068e0d941c48409049a0e3a032c3af08560eac15781d107ba0ee40f5820b044e0f3c02387f5117501061ee8041071d011e1bf8224808310ac1ee83ed0082107c20e83fb049901061ee842b07da0eac1d782af00820c740eb83fb0e1e1cac0c3834707120ccc27882728083010417283dd008e0d2c3f581eb08560fb41d583af055e07441d2840f00ce087c10582090e1e0aa4395840b068e0dfc19b82710ada081403240678fd607ac1ee842b07da0eac1d781d1044e0f3c15783d280cb0c0c18c804a80c30d1c1b18736808f0ebc3f583dd08560fb41d581eb03a206bc02383cf0999012e286806106b602e428e851f00961482030c54b0a92153c1ac804b85420d0a023c2af09a60f5a020c3af08560eac15783dd07da1fac0e8804100960d1c023838906ca10740f5840b0806042c0d74047875e10ac1d582af07ba1fac023822303d60f5c20e83b7071d011e3f583dd08560fb41d580410096127c1ee842b07da10241878319063a0c0c1d7834707560abc3f581d1074a0f9c207824d083a154c02382270552104c1eb8209076215cc1a0835f0a6e029c291852b0a521494212835d09f1011e0bd818f030e06440308341008e15d42b585290ace142c29e81c5009201940f280a70189011e21284f509ee13ec2358461059e011c28785310a5e14cc0f381c50432080429f4047814e148c28c85010a2e0194151804680c315dc2bc85690aca15bc293853b03ce0714100807703d1012e0e883dd0e560ee410581eb044e0f3c1c783fb08160dfc45d404188560f741f687eb03a210fc18180410e561fd42054041887e0ddc1ba83030fd606ac05283af08560eac15783dd07da) (ReplayFast.packedGroup 6 0x8cc046807c858b09f447542a984fa1bb20dfc007096e23aa0c3c2810e7d049e09385e682eb09f4144416d8e8e05d41bd4127824e06fc0b64127837e016c0c3804f05520b1409387d0858b00a417185a0855306fc0c382a90052016c22686db024e0452154c59f11c616a4150c3990ec1083615085a081231ecc048848f05ca1ba4164831f0e8506fe0c382f9062606fc18a827f07ca03cc0bf87db05ca0b141bd869d041a1a620dfc2a9037d0c6e22e848106d906fe17c805b0052061c17181870626016c0148453092a0e4c3ba87530d6a06fc35c426d889a1b6c1368114862705e4189431584fe0c42154c753055105fe140817e86270be402d8029030e0b8c049430d833623ea049c05b0052113436d86f90eda066c049862309aa18aa171c27f0511022604486c0850b0f9414240ff85d203fc26241878bce0b8c1868186862303cc321430d8032170c000874b04310b8e027830d05c50c3e00d8624861b19fc181c27f10a10b8e0c3830305c619d41cc822906460054187872f06190c3e07f82ed05790c363a9859a81ff130424084b90db6000408a80ff03250aa600c85bf00021d2c15442e385c6061a181c187002a0b8c08182fd8d6e1d4c2d442e3809e1abc00a87530b41040e2ac84af0db6040c3d9418785c6013c17e85f50062114c24a8219030e0f74181418785c600c417e804f0bea114c24a819703b2061c181c7750d910bf617182fd009e17dc056803106050bf6171825905f3013c33f425986460962171c2e305fa17e2171c2fd0432013c17e82e30d621d7c3a981d905f21aec01482150586125c36386f109aa1b22184c2290e2d0c0e1ca8887049e180217ec5e7009e016c18482a90ea60bf402d802908b2125c1c982290d9e132c181430985c6016c0148459092e1d7c183c1d9032d0c0e3ba86d085fb00a400384b70ab20a841c985a285f3049c2d242e3809e0b8c10c82f905f70e4c2e342f9815a00a4250869704ce1bba171c68b0bce013c014867f05c60bce1ca869a85c70104170c2cb110d0b661ca868485a3017c02d85ae84170da411c829c817721241f280bb013607fc105406580620bac0328766859f1fec11387d90f85013e027863e855b085c3b3426b8cba192a10bc4bf09220ba43e040878d961f24363404f810e013a0bcc01b0c2d05b600a859280cb12b423984bf090222aa027c5c5009e05e410b822f02220e54345833507ca06d43ea884b0e2220fc0b683a300ca1a6a10bc04f003203520bec7c90c5d035e16380d70c8505e62f385c500320a920b1c3950d2104de05081b48197015c02d85b081130bbc463404f809e021e4728050809f19d41358111009e04dc01d880b051e098c18f80b501120ab413482b1047a021c0ae80cb004605361c9859481970b94065408990c20e741c5826300c20a3c405803b00261f3c13c883d010e0534044816302821072044c089082a051a09bc04f0566013c0f782a501b2015c2d8409b873a223a027c675052609ac15b8037009e202c147806101360e24089c2b10109032e38f811281370184147880b006e0e1c123827902f208f43fd831101de020c04d821700a5026e051877a809f19d4149804f02fa02cc028c3930d2d013e33a8111006e0e1c123809b009e014406583bd026d0b0e02d88b085770e542cc42b5872a17b2159c02300521602155c0190b89072617681c8854b016c15242a9872619da135c26b0d150a9601480d8854700642e1408381061f64398429385160ccc388426b852619d43ea838b073a0e640ff820b066a04440e08263036a1c4441f80a104720a2c16080f710ce0b8c18b8279031a04e405a851284170cd4135843709b609841bf820a83ff0e2c19a81ff0e2220fc11c828b066107fe178889680cb0e2c0ff806506fa10b41988401083501960328278843721cc160420b8896086c10587288543049c30788ec85270a4c42486b110c217e4115838f07ba1b2437c86f30ee90a4e115849f10920a4c00983950d990a4e115849f072a1aca0e4c77f091a0e2c38184a2837f0b6c02040758e8e01d41bd413b82761d740e487e9037d0a361748300825f059c097407585ca01d2144c4a50f121bb2143c03d10d201b40b5873304220f12142c32b05b10676013819d00ba1db2139c0270ed909b6080876c84b70ed4245425190a61214087424f85960102048c28302be0242126c76d08b20664247810d024a0452124c02911c1090e0a98296826b068409a420d872e11043eb831504190906130883f117108fe271873c84770a9415542358be608d435f827f0d6d08d614182810d5d08960cd853484470dbc223422187361d9208fc72b06de047a106c405081a101a0fec1fd06ad07ae14381ea83e307c41a7420183b606520fbc289040107d6079889c83a3097c130828702c1073e1c581b3081608840e8882683670e2c1f081b307d906ee1a3834d058506ce0fb8434831b00dc147828b04b609c4059824704820e2c16083170319064601d8085056a08fa04fc085013e1ea410f87a282fb097c0dd826080c3202c1a38262802702ec15b801304460a341cc890104be1c4401b834700c209a40be40b58b2602d4333417d86720dfc1b08251047505861978190817701843458013051a0e640b0823f08ae0c3417b82f50166097419480bb071102ce13680b282c3)))) (q (q (ReplayFast.packedGroup 6 0x237203dc047051e0cd4388406180f6011c01d828f04c6018412f81ff065e0214158816105e20b4c11e82470632027c3d781b280f70f7c023828f0e3a0bd40c8832905ae09741a988b2808f011c2f3406388761362023c07d0f4a03ac02d80bb00fa004c02380f70d4e19a401482a50ece0c3407981db089e11a423e85c902ba036c101806300f503de07581c1017601f4023810103b603dc3df866a81ef10ec0ed801301e6222418f87110516088c07b8550820319b401488e3061a22940df832c817701f402380bb066a1f54388884110be212413c8239069a2472075c0470742067410a825105c1012e0ed804a81a71a041c88684809700a441a4047808e05fc02580130c75012e0bf804700260b0c16c404781d6011c02586410bae191c0808630809703ac02380d3009617ac05086a70cd2186c00d8138809717ac02586a68273016c0ed88d0809708bc025801505f9034e2f380d3014203ac023813902be0406014810082bf1dbc305805b03b6009c1124139814219b4310815f00b6006c26840d38bce034c03e81390097016c0ed804a82730004480825b0203057c3a640d381d601f4023866d11c6034c1a240eb81d60cf41ef827681d703ac31f40f58336016c0ed853481d701f448b80a101d600f41d084bb1032057413d846681d70e8437f839507be1872072c05b003609ca03ec17f0cfd012e0138834808f0f94080807d066a06740fc80a10e2221043ea8849013603d4145820b03fe070448e826f10ce08ec13c80eb062e063409c85130a36012c02380e5033d07e60da807d82020674168817f030207e40138459091e0afc46382e500f90afe31986f90c9d01f60fc802708b2125c03e82bf06f61dd433741818b82006431d4101817606040ce817f014204040fc805b004e116424786bf057e1be431942bf800a09cc306410182021dba0fcc5e100fa17620c0c17f01760274080866482ff06040fc817f0543171400b861682ff207c15f82a103020afc0fc83090ede0014320817f0bad0cae322801b0c3d0c260ce82be83f302843a9818103f2161440f834a83f30afc1f28229068607e4184872d0bbd0c260c0832b068107e61a1881f057e0f940c082290e5a07e40bf835500220c242cb4355861217221a1c2bf03020cdc1aa8343014202721aac00502fe0a84320434f87c60e743dc434b910a1e2a1a2c647002a16720fcc58b002216f2053c1f9014e16d21a1c7770c610afe15f85e6868316b40088580866f160400a85d6852f0a5c198c15305c10cb62ce80110b9d0cae000830c863b0f7c16d86e0862b166c00885cc86271654187c3910b310afe34f81810006092212dc03d006e1dda124c0f303b60c9c44e418183020afc124825b00b200b42d6830d82a20a5a12dc25b03010be63ce85fc85ef00a412142e3821a227c08742e18f3a1a5a161c3df06110afe0c0805d04b723ec0cc852d0493060412d80050bae060412d82bf000a092215fc2a104b501de03b864484d71af4028865884b7096c2f3424980ba0924320425b830208bc15f82c30966096c13542c380ba00a413642bf84521d9415a425b8cbe0a040af825b0df10ad6179863e84ef0ad42ee41818cce06040cec3a104521c6a0c0c66703020e841f187b88303179c13b801f0cce0e840ce81810b250836106864684ef199c1d0819d042a0afc13b83910dad09de15f83a500ba001c25b82c304ee1a62161c2810e9d0afe34b8251807a0e84094815304a21e4c4664251807a054c0b5825100d90a1e1ce891284e7066c139427787420a1a0e9c1d30f0109961b0878481770adc05d4221845a088212ac22d057d08561168764842308a4487400581fa00120d5c0a1035506fe0508752833b067433381bf05ee1a7c17285e700ba009c22984dd0d3a20a434c41bf84ee09ec119869e833b08b410a8221033a0b9417b821104f608cc0df4211807a0e6403682110ffd067612a865f0c0a067436b425584ee09ec119c1db09921d3a10ac399045a18dc1ca87650ce108361ca86aa837f231c302418b8b521dc4315416f8bce0a0434c410580be06fa080c63b000b001400a810100fa1a2c11681050d16006c044c0a10c2d0016027867f011a007400281010d1608b400780a10111049e114816e820b1b7c2c9410185f2040407d84bf1145040617c81010646017c016876908b20e54082812682fb0bb43ca84890989049e33a80510d36233c02083c105961bea080c10102070004155874b00a1040617c810100620b841ca805100821a6a080c6750dca01f207fc2ed098a1e0c25c827b0e6a1b6c0c540938fa2040447d4089861a185a043c3af100e09941e6825480fb013c09380870142022403e801b061e174c00d827f001a05fc188817d0c5501f603e8031011b017c06c4089824e021c050804f0112006c30985d3014205fc3b0861b07321842044c0a1011217dc02f830d0ba902260508092810f049c027867f011a022404385f9064603fc00688f30205021e181827f001a05fc1888086811300c402f800d108612dc04485f910aa0b1417481038bfe1f24301408d8bce023402781270cfe1a2c081832300020034079849b041a1f2434e420d8d6e233c369408d8bce013c33f8089805208543b3407d8bee0034004807d0d7e1f24044407d8062016c2288713041a0b0c141815f024a) (q (ReplayFast.packedGroup 6 0x9fc3a7406780ce00340b9805b001a08bc02f85f7015a21ac065417381ea03942298495036d03d601580f480cf1a7c442806682c3017c19182a880cf019c2f340e5804a1602033c00d0056016c229847100ce0e7c07281850c5d019e0b080670ec21852033c00d0056016c0334161801a00ac02d845308e200ac0fd407f845a01fa006c00d0c7d057e19281db039904ee1ef82db035502760b588f900da20043f88148810b0f7c0c3890a801b003433a407f81421d4202ec0b91201009e02d813a801b179c006811100ba19fa006c0470d16009c006801900fe004c46486a680ff0e8401e881904f612ec0ae811102c207fc34e81db064a0d42013c1bf0b89003604e80850c7200340048047074218f42eb80b9105a12ec322815d004e03cc03f81e50c7611bc40c871303d101fe19180f3093601fc330413f85da231a04ec085013a18e2042c0850ce9008601380210b05037e1c98618807305cc01c40d78032173a01cc077008e19d403b813f01be151c31f815f00be02841168039037a000400d807b03ce186c371827d01ad06f60af813f00ee151c02f81a58d321a7413e84e4831b09f400a8025051104fe267816910060784104813f0ec5037e06f807682fb011c33a41778b3a1a9c012807482bf19fc0b48149037a04fe0ec827b00ee011c34e82c70ce901de45a8076810b103c0af407782ee1fcc03b817d010a058c26781df059e05a43b5838b085604fc4828804810b01dc3f9818c80ef05dc0b4876b0716133c0ef817304d60b3c0e5808500ee19141ca86a9034a028a03bc08504d605dc0b9820f00ed02160428674841f083c09f4085899e09ac0ec82e911fe021437e83230cfd04fe0b484cf03be0b3c0e5876b0716069409f40858c7e05dc051808505e5083e47e86de834b06943c6413f82d2133c0ef82cf03961dac1c58803085624141f7813f0239081600a8590831b08640be416f802a163a042c04105ba0b7c042833302dd05de34588b502ee081433a867f031a1fcc34c42058fe605dc34486a70cf609f4274887e831b076c264891a82ef1a7c33a817302ee1a640c6869c840700bc3b64177807205dc1cd8809052a022c3f7820e82fb05f432441cb83aa072c08e41ff91e20bca0e6c1b711361c120dbc19b0401063e1cf874505e504fe0e6813f093206dc0c7880683f30bb43aa87e5105107de01d828f04c60994303408f803e023a0f3c2ef0655037e1168740815302a406f41c183b6018a0aac1550ae205240ef8204837f0eb413540ab82b209c427880ab0fed06ce1308711107e207414e417d8c8205f431e85d7005e0a0c17582370952125423888a90e1505f60be863d05d606cc31d827d0f0506ce175802f095a05cc22e848110c618c2047c055011d067e1b1887d067105f60be819f037e191431d827d036506fe01786550c9a0bbc13e878f07ee0b1c25384a903b212c424a84dd03260fe41f484390ca60f74210831f0dcd06ce06b887e833f06cc175819f0c8e235c31d41b38cae1954326827d10b9067e33188f50ca105f6017817d009e067c17584ad08ea191431881e503e622b20cfc6550c6a07cc2ed819d85060c420bec02f0c7a05f432286471052085c26f419180620ab20c6c32503b6139a031c2ef00c5061e18582c882ff00ac14184a482fb18f41748644811f0044047416f83ee1c4209dc4bd0eb102ee14180550dd502ce00b8544810b07dc059825e80bb017401e866680bb199c042805d116a179a042c13b010a029c1ce8015004202ec190816182be199a053c0a704a6027c2c980f78046049c1c9805901ee171205dc23f0dd9029e33388c50176029c0afc2f311161a7a09dc253013e164a093c10304d9044e37c8719030d03de3a58696813f19fc0898085013e00dc26b885f0cce03dc1ce803701fe1a72080c1db0d3d03de4578101090203da089c09f024e021404f88b5006e044c1ce86670d3204ec002869d11ce1a7a09dc03701fe1912089c229115e120415a849f01ef232c34f409f813e03dc08985e705ee199a089c113027608a442682e082770e74080869f02de08ca089c08501ee027c2f386670052017c170869d049a044c40f82a08227240c092817c820308a424f82e081ef135c04fc047013e0cec2748113027603dc2f3839d006e22bc23f810081ef179c07b8399006e079c0e080f30a9904ee02386950bca017c124404b8206012a089c047013e13a404283a1006e22bc23f85e702031a7c0ed80e081ef1a7c053c6990d3a179c14084b4813f0214114809f0732127c15a409f813e175c32082b50ab2222c25788df0c61027e002866711160ad2042c68b008f0d3c023407d8226027a023c0470d3901ee32d832a80c31e5c2e34047810a01ec01680610e9601f44468153008e049c016831b09c21a7c34c882905ca0ad41bd80a7022e03ae2e280590cfd0186042826b05c203ac030867e81d700b41868229008e00ec32d82a1005a017c126407d808e00ec147807c81770e8409d407b810a02ec03d867e8177011c016888d007608a405d874b02a6017c08b80db801e028405340bb805a02ec06d86bd061a017c11480470076196c2c2811681b706fc135881f0542036a05dc02d04d60c3405d80db80be045a05dc229008e00ec32d88a6810b011c45a866680fb097c13187af04d20cbc0b0809f05e2) (ReplayFast.packedGroup 6 0x1ce446a810f024a1f9c05b816510a607642f380290de9019601d82e1005a240c092801182021bd2006c00d005a0c32006c68b001a217c01d8065010e00ec01684e9022200440868125022a123c25f82bd05da0b8404680dd00be1a1a032c85f00760194274802d0076004408681250dea045424784bf057a0bac06d4011833206b40c980d300c2125c02f86e901ae095c00882670b29019642f802d00760364481812500ca1bd406dc1db0cf5036603280da801b00ec00685e50d2a16442e180110271035e0cc88fa801b032c159803b0222217c06b808d01b20cb41a0831503b6003206bc2b30ece0be40308545015f0044189405980b202ba067c1a103a60432063c7e7016f0f5c3ef83850866205a04dc13d11aa0b82048c10b0306214c170408d835a240c25583db05c61b840ea87b080fb078c22f842880b3033c390403b807604dc02c817d0075016601d83e5045a044433f808d00fa1f24018811100b20a5a046c285103e1d5c07783e5014208b436f885f0276205406b814b01c6043203ec5e7014205b4170869911aa0494048407b84860be202cc0a105b60dec0d683f10dc2031c3e5403b8d1602dc03e881f10be01ec01d808d0afa016408b408d8046023201dc28700f60c5404d857d0b2a099c07081130b0200ec07f40e18b2e1354187409b80221712041c125120501f605b867f01360a4c405808300760a3c40f807c813700b418680b70cfe217c488814b0452026c070813503da05240ae82e10d3a072424f40e1805a1d9c23980e10196045a070c315068203cc0f240b78cea1a2c07083dd1182240c0d68125006202da071c1d302790386018829681bf1d5c0998135044d02de3ca848f091a11cc25f849505d602f43dd82bd032e0304165831f03b202dc0fe841e81bb0c5422c40db8f361ad2041c757026a020a06bc1a101ae042c1de813c81af052c0bd81ed038502ee17f81ba8163076c211406980d21d2436f4097891e125c47b400d80b60032043c04703ed01fe0238482804300bc010404d809a000201cc039000101ee129809e80ef01dc000405d869a09e202ac1db00b607d2020c2d5016100961c08278801b0bb447440018c7e179c006802500aa0174000867f045a00d4020807b0cb609fc00d8621064e076c079845480f709fc116803500fe0c4403d404185560152000c05d001a0004345867f0d3e0bac14f401985d61d52000c26b001a009402a805d00321f1c02e800d004a015400c807f04d60034012805500ba00640018001008209fc04b868f02b213c40ae808702c5025e006827f09e21d7c0ae81d903ad010633e86830d0e0a0c17482b90596010416c407f873e055200cc2a30032025c0c0827f000202ec2e687fb00fd02ee17483950572093c2e5409780320bea02ec055004a003402e8035056e08ac00d822f1202036c43580de80bb017402a800d012e08bc05d409781ae0a8c0ed811a80bb08ac02a8025006a0034117805d105a025c05dc86b00a1025e00c85c9033a173202ac0550bcd01fe073839f012d015605d807f01760154006805b0cfe08b40c781a48177009405d8035013902ee02a800d01ba0144006802500aa0bcc05d80e7012e055c21787e2812f06e404b40dd873e02ee33f868b051a1a7204bc035024204bc091407f84420bca02ac025006a0174028800d004a015403f80970c2e03d434f4097845e0f9419a88490e2220fc1cf811f053a082c10d405580a20034117886b0056015400380bb02fe025c17585c281771dcc3474097845600ac00381610176058a02ac39500aa170c2e5822f0456213c028886b0d3a1a642e282e900aa05fa033c02b05d2025a012c0dd066e037400a8067004a007400680e101c6163c079827f0c86166c072883b0b2d039600a800300eb01d415d40e3801a038406e80150b1e0c0c2c840e181ba0054082800c81bb179c0728067001a03840b7874702760c7c07180dc82df224c24b83950d4a05ac183814881c3009400e805b08a6116c072800b001a05bc0ba8177073605ac24f814909d203820bbc68306061a3a0bac16f003a211c005816082df06ac00e884700160e54352816b029207640b1816f112a06f2072c067004a003402d817f05ca03941bd82f281cb016c0bf828300160e54072884f05d60c44349416f905a061a070c1d901c10586427818481cb1bac3484025801a019c012816102de05d4072820482eb0c0c19b4161802a041611781ef10d60532072c22d0cb50096012805b0bcd0096012800d0bce076c48a891e804b04142f8810501ca019c0068025014205842a385ea82c317dc0c68580804b009404e85ea804b178c2c0802502c21792082c0e500ce003448a8497020a05d40df81cb044205dc36141cb8eea1aaa0dfc68904b21a520bac17f05ca072c015868902c21a52082c00d00ce05d408241ab85b209640b14105813a0e5408286a506f60b941808682820b0274347802b0d0609fc0824175801a019c1ca817f05ca00ac0d580a106f605d434241ab8e1212dc34582c50cfd0396033800d035617c409b80e5045620b400385e5040e17ba0d5c09d00ce00341ca81ab0d4e1c240bf82e5037e072e1bd820c837f00ac0dec22b0d561a5442782070d5906ae0158709045604dc4168184830f058c10386a8830b1a74103868a80cf2214033861682e7))) (q (ReplayFast.packedGroup 6 0x1b64446815d02ae052407481e1043a1fa410480b701a1007630b800100120444040819b0326124c24b86db0bce1be405985c8803300dc025400b81060002004c017000300e40328667003200d402c8009007204a400e800102a20102000c66700721c9400c885f006a0024055803d0016018c00083df00da213c029806b0332215a00ec8b70071000600c8667006a00f400e80090002161434586750cfe0bac42a40198cce013401c80190042009c00f40218056199a00cc04d00720064333401f8cce00e40268725025201b40a7822702ce05440048063003e04940868213033201aa00fc0390cce01343928009019a04a4036814f044e059c02c81510132018400f83d500c6000401982990042161413a824b089a1b7403883df00aa179c029804302fa0fbc012803b020e08c42af80450a8615841d3859480e31a2c33f869d06462462019c3a1008e00ca036c815007101ae2c282030ce90136030804d05c1016602c866680c3199c01c812902d601b4030810f0826050a030c667073605ac44880390252053c0a98071044d01360048667007204a40a980bb00d6216a019c0d3070e01fa00fc85f00710066039801f0351002601c80330cce00e439380190072199c3ab84f30011006601c8667009a217c09481a1034e089c0d6819900c600640ec8443032a003c24b801d08b202bc030407181da199a021c7dd10e2010a01cc0390ccd018e33380c90cce0004168805991fa018a004c00900b1019e004808480c700243a0405580120d22029c0090861012e00489008093002436f404380120b22000c6670002179c00488da805f00243bd401f8296007a00cc8250071004602d804a801f003c004c0190012004402a82b700ee199a00cc0110ccd002600483a100c604ac25d809b1049002600486748023003431f811100aa003400880b50012001433a869f01ae027c34c81f90d3a0e740ff4011805a025c00280108013006400486668033015415b8077003200ac046869d0b260154175802f00860af418f869b07d609ec07d87110cfd006602a82b700ee028c481812d0b26010c00c869f00aa0adc03b80a3035a019a004c0710db21c04450812502ba0154175802d001212442398779110602fc05e824504f603c403c80c10092022c029858080e30154175802d091e123423984bf092a22aa02ac055001a18fc03880890d150156345817d0cce01540478039011a1a72047c02b007200bc05082ef011e06640c9846d092e030c2b1881f0afd023e004809d05de00e403388bf011e1dc40c581c10b55023e02f8057019607cc2e8402b805600e2031c00902310156345866700c600e4050862110be02ac392805480c7023c345817d0cce00e405081db00c60234317408f8d16199c05080b90c5502360048129003e043c43c807382520e7c0e2401f873e007a038c0910336006c02888fb00ae00b43a585c480cf043c0868189025602a2015c02b009901760188126803f053c0e2400180e2007c000402b825a131a013c7250155009603985030a11007e038881f04560094023805d018e03140d98329012a0e1c40f804d008e007c03880cb05c21c94427808d042a0f7c0e78825081616140f881d907de066429a401f8056007c2c64025903e013401283a1007a0b3425d827b02ba059c07c80270156222c19880ce804f1614013859d11921642013c01f011e170c2e780270b690096038881f00ce031c06281b3033e097c30383470049019e06c80ab0e4e207c0268585045620b434e80670d15036640f804d01561c9c2c2822b105a19cc09f867880bb217c02e40d78026027a03fc2a70f4e01fa069c831007a0e84417829b06fe13fc15340cf825620cc08440c9903e00e204ac2790129031e0b5886d018e052440d81e0818f00e40b5839b10421ffa026c12d0f6e043402681c702d20472062c12911a6054c0a281470176056c09581090346031a05dc1530fc2205a05bc87b035d02ae09480a880bb207c02e404f801a013a054c82503ba133204dc1411025025e006863e812b0984213825e8123199c07e8038810313c413887af0fee02ac04a80808107003415a401784d6003640f8017001a185a00bc5c5002e01ee02b811680df1a9c42686ac80d7203c0d8402783b60c94013805b08a614d422d80a880bb0f9419a81b50faa1c4441f824100ba0b0420d825506d2206c1df4069845601a2032c85f05c1015631483910c590106037806a807708d411b400d807605f4006403b903e0194018800d014208b401d80410dbe023404b86e900f600ec006808d0062090c0698173026101060328135001a0284023803b0a0e037c0998757011a217c40d8041010606cc18f82f900aa04c2041c0470eb6059404181d1052202ec0f5404181920102046c75701421ce41a4808c808302841c18040811b0b6c0d683f28107097c04183d880cb00340508065101a033a041c2af07910196088800d063a026c088800d063a1d5c01d821f0296078404840338efa2304170400d90be0034346802d0105003600680650eae04d43ec808d0066027c14780c501150236006806510be1d5c09a87d90076023401682e11206049433f86f50cea21440ec81db04fa2114353408d918603644818125005a1bd2041c03b0d2a076c37a80830f21019601d800d026a04cc3ab806502a6) (q (ReplayFast.packedGroup 4 0x142748393072a005c00a85c5003a057c00486750022084416c80f7013e1662004c015000200c4421845910221cf426084ed092e0c1400d4007802e0054000800701aa19d2003c00700b6000400281110032004c04380cb010202b2003c393072a005c0008005002a002433a8019001e021c052800b08b2001c24b84eb098200743ac801b060a1d5200ec001000a1a7a004c393072a005c0008005002a00c40c8884308b2130427684ad092e0b9c00480a50d3e006e00a832503b61d641008411067e01f2004c22b000200140068617001206dc1d8806f0419005e0818000802b000c3454011814e1a1a007c0130011002e00080290bcd000e00180010022002c02f8092800705f4007822d00060124008800b0bce05b4179400f82f20042001c01100020054023858d000600b4005800d0696003c03a8596801f0004008800d03de0444023822d001e00fc00a817109e20532008c0970001002e000800d0c7e19fc0058001009e179c008869e801719fc034800b0cfe00040888081002d002e33f800b00ce0c7c034800905b60f7c0be822d0092000400681ef0b8a0004027803100ae114c058869e80130004006863f0c2e006c004801d005e00040888081003e01ec2df401f8012185c0cd80010326124c36d81110102013c006803100ba) (ReplayFast.packedGroup 1 0x1001a18fc000800300a205644884003800e0004075800307ea049c02e80230cea027c053858e8007000c00380eb0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13832 : (runProg 6 (evenMask 217) (s13832,get4 s13832 0) p13832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h27 h34 h50 h52 h66 h69 h75 h77 h85 h89 h98 h116 h117
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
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
  have u16 := (R (R (R (R Z6545 u34 34) u52 52) u98 98) u116 116)
  have u80 := (R (R (R (R Z6546 u34 34) u52 52) u98 98) u116 116)
  have u64 := (R (R (R (R Z6547 u34 34) u52 52) u98 98) u116 116)
  have u128 := (R (R (R (R Z6548 u34 34) u52 52) u98 98) u116 116)
  have u11 := (R (R (R (R (R Z7356 u34 34) u52 52) u75 75) u98 98) u116 116)
  have u13 := (R (R (R (R (R Z7447 u34 34) u52 52) u77 77) u98 98) u116 116)
  have u25 := (R (R (R (R (R Z7691 u34 34) u52 52) u89 89) u98 98) u116 116)
  have u9 := (R u13 (R u11 (R u1 Z417 1) 11) 13)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s13832 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1581 32),Z3042,(R (R Z7160 u52 52) u116 116)⟩,⟨Z336,Z1993,Z3449,(R (R Z7743 u34 34) u98 98)⟩,⟨(R u50 Z898 50),(R Z2241 u75 75),Z4745,(R u50 Z898 50)⟩,⟨(R u96 Z1229 96),(R u112 Z2474 112),(R (R Z6738 u34 34) u98 98),(R u96 Z1229 96)⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R u96 Z1648 96),(R Z3157 u117 117),(R (R Z7256 u34 34) u98 98)⟩,⟨(R u65 Z441 65),(R u48 Z2035 48),Z3619,(R (R Z7761 u34 34) u98 98)⟩,⟨(R Z986 u81 81),Z2312,(R Z5000 u27 27),(R Z986 u81 81)⟩,⟨Z1347,(R u113 Z2617 113),(R (R Z6857 u52 52) u116 116),Z1347⟩⟩,⟨⟨Z141,Z1815,Z3248,(R (R Z7527 u34 34) u98 98)⟩,⟨Z565,Z2130,Z3706,(R (R Z7806 u52 52) u116 116)⟩,⟨(R u85 Z1070 85),(R u48 Z2361 48),(R Z5196 u27 27),(R u85 Z1070 85)⟩,⟨(R (R Z1410 u75 75) u89 89),Z2831,(R (R Z6993 u34 34) u98 98),(R (R Z1410 u75 75) u89 89)⟩⟩,⟨⟨Z247,(R (R Z1922 u69 69) u117 117),Z3335,Z7562⟩,⟨(R u13 (R Z644 u9 9) 13),(R Z2183 u98 98),Z3857,(R u13 (R Z644 u9 9) 13)⟩,⟨(R u85 Z1175 85),(R u112 Z2428 112),Z5393,(R u85 Z1175 85)⟩,⟨(R (R Z1515 u77 77) u89 89),(R u113 Z2930 113),Z7099,(R (R Z1515 u77 77) u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1601 96),Z3081,(R (R Z7209 u52 52) u116 116)⟩,⟨(R Z350 u69 69),Z2007,Z3500,(R (R Z7747 u34 34) u98 98)⟩,⟨(R (R Z931 u81 81) u114 114),(R u48 Z2255 48),Z4860,(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1238 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z6796 u34 34) u98 98),(R u96 Z1238 96)⟩⟩,⟨⟨(R u1 Z100 1),(R u113 (R u65 Z1701 65) 113),(R Z3184 u64 64),(R (R Z7278 u52 52) u116 116)⟩,⟨Z478,(R u112 Z2064 112),Z3647,(R (R Z7766 u34 34) u98 98)⟩,⟨Z1016,Z2326,Z5045,Z1016⟩,⟨Z1351,Z2780,(R (R Z6870 u52 52) u116 116),Z1351⟩⟩,⟨⟨Z161,(R (R Z1865 u98 98) u116 116),(R Z3260 u128 128),Z7532⟩,⟨Z606,Z2135,Z3756,(R (R Z7820 u52 52) u116 116)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u112 Z2377 112),(R Z5248 u27 27),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1444 96),(R Z2837 u117 117),(R (R Z6997 u34 34) u98 98),(R u96 Z1444 96)⟩⟩,⟨⟨Z289,Z1953,Z3388,(R (R Z7593 u34 34) u98 98)⟩,⟨(R (R Z718 u77 77) u80 80),Z2203,Z3870,(R (R Z718 u77 77) u80 80)⟩,⟨(R u85 Z1186 85),(R u112 Z2432 112),Z5488,(R u85 Z1186 85)⟩,⟨(R u32 Z1535 32),(R u50 Z2961 50),(R (R Z7132 u34 34) u98 98),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1605 96),(R (R Z3130 u53 53) u57 57),(R (R Z7248 u34 34) u98 98)⟩,⟨(R Z377 u16 16),Z2017,Z3506,(R (R Z7751 u34 34) u98 98)⟩,⟨Z936,(R u112 Z2275 112),Z4931,Z936⟩,⟨(R u96 Z1247 96),(R u50 (R u49 Z2527 49) 50),(R (R Z6841 u34 34) u98 98),(R u96 Z1247 96)⟩⟩,⟨⟨(R u1 Z104 1),Z1770,(R Z3206 u128 128),(R (R Z7491 u34 34) u98 98)⟩,⟨(R Z507 u66 66),(R u112 Z2071 112),Z3665,(R (R Z7776 u52 52) u116 116)⟩,⟨Z1023,Z2333,Z5096,Z1023⟩,⟨(R Z1356 u89 89),Z2787,(R (R Z6895 u52 52) u116 116),(R Z1356 u89 89)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1870 u98 98) u116 116),Z3321,Z7544⟩,⟨(R u13 Z620 13),(R Z2162 u34 34),Z3821,(R (R Z7834 u52 52) u116 116)⟩,⟨(R u85 Z1127 85),(R u112 Z2387 112),(R Z5257 u27 27),(R u85 Z1127 85)⟩,⟨(R u96 Z1452 96),Z2876,(R (R Z7010 u52 52) u116 116),(R u96 Z1452 96)⟩⟩,⟨⟨Z300,Z1960,Z3427,(R (R Z7620 u52 52) u116 116)⟩,⟨Z724,Z2217,Z3874,Z724⟩,⟨(R u85 Z1190 85),(R u112 Z2436 112),(R Z5592 u27 27),(R u85 Z1190 85)⟩,⟨(R u96 Z1549 96),(R Z2996 u114 114),(R (R Z7136 u34 34) u98 98),(R u96 Z1549 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3147,(R (R Z7252 u34 34) u98 98)⟩,⟨(R Z400 u80 80),Z2026,Z3561,(R (R (R (R Z7755 u34 34) u52 52) u98 98) u116 116)⟩,⟨Z979,(R u112 Z2285 112),Z4960,Z979⟩,⟨Z1307,(R u113 Z2613 113),(R (R Z6845 u34 34) u98 98),Z1307⟩⟩,⟨⟨(R u65 Z126 65),Z1808,Z3211,(R (R Z7522 u34 34) u98 98)⟩,⟨(R u11 Z519 11),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3699,(R (R Z7784 u52 52) u116 116)⟩,⟨(R Z1038 u116 116),(R Z2344 u77 77),Z5151,(R Z1038 u116 116)⟩,⟨Z1395,Z2819,(R (R Z6949 u34 34) u98 98),Z1395⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1897 u33 33) u53 53),Z3326,(R (R Z7552 u52 52) u116 116)⟩,⟨(R u13 Z638 13),Z2169,Z3852,(R u13 Z638 13)⟩,⟨(R u85 Z1131 85),(R u48 Z2406 48),Z5338,(R u85 Z1131 85)⟩,⟨Z1466,(R (R Z2892 u116 116) u128 128),Z7087,Z1466⟩⟩,⟨⟨Z320,(R Z1976 u98 98),Z3443,(R (R Z7739 u34 34) u98 98)⟩,⟨(R (R (R Z773 u75 75) u77 77) u80 80),(R Z2237 u75 75),Z3878,(R (R (R Z773 u75 75) u77 77) u80 80)⟩,⟨Z1199,(R u48 Z2465 48),Z5842,Z1199⟩,⟨(R u96 Z1559 96),(R (R (R Z3025 u27 27) u51 51) u57 57),(R (R Z7152 u52 52) u116 116),(R u96 Z1559 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u32 Z1582 32),Z3044,(R (R Z7161 u52 52) u116 116)⟩,⟨(R Z347 u69 69),Z1996,Z3452,(R (R Z7744 u34 34) u98 98)⟩,⟨(R u50 Z899 50),Z2242,Z4774,(R u50 Z899 50)⟩,⟨(R u96 Z1232 96),(R u112 Z2477 112),Z6739,(R u96 Z1232 96)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1649 96),Z3158,(R (R Z7259 u52 52) u116 116)⟩,⟨(R (R (R Z455 u75 75) u77 77) u89 89),(R u48 Z2048 48),Z3620,(R (R Z7762 u34 34) u98 98)⟩,⟨(R Z988 u81 81),(R u13 Z2313 13),Z5015,(R Z988 u81 81)⟩,⟨Z1348,(R Z2626 u116 116),Z6858,Z1348⟩⟩,⟨⟨Z156,Z1817,Z3249,(R (R Z7528 u34 34) u98 98)⟩,⟨(R u11 Z567 11),Z2131,Z3707,Z7814⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R u48 Z2364 48),Z5206,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z2834 u117 117),(R (R Z6994 u34 34) u98 98),(R (R Z1412 u75 75) u89 89)⟩⟩,⟨⟨Z258,(R (R Z1923 u69 69) u117 117),Z3337,Z7566⟩,⟨Z671,(R Z2188 u98 98),Z3861,Z671⟩,⟨(R u85 Z1177 85),(R u112 Z2429 112),Z5395,(R u85 Z1177 85)⟩,⟨(R u32 Z1532 32),(R u113 Z2933 113),(R (R Z7129 u34 34) u98 98),(R u32 Z1532 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1602 96),(R (R Z3103 u116 116) u128 128),(R (R Z7217 u34 34) u98 98)⟩,⟨(R Z352 u69 69),Z2014,Z3501,(R (R (R (R Z7748 u34 34) u52 52) u98 98) u116 116)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u112 Z2269 112),Z4892,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1241 96),(R u113 Z2512 113),(R (R Z6808 u34 34) u98 98),(R u96 Z1241 96)⟩⟩,⟨⟨(R u1 Z101 1),(R u113 (R u65 Z1704 65) 113),Z3189,(R (R Z7279 u52 52) u116 116)⟩,⟨Z491,(R u112 Z2065 112),Z3649,(R (R Z7767 u34 34) u98 98)⟩,⟨Z1017,Z2327,Z5046,Z1017⟩,⟨Z1352,(R (R Z2782 u114 114) u117 117),(R (R Z6873 u52 52) u116 116),Z1352⟩⟩,⟨⟨Z185,(R (R Z1867 u98 98) u116 116),(R Z3262 u128 128),(R (R Z7533 u52 52) u116 116)⟩,⟨Z611,Z2136,Z3759,(R (R Z7821 u52 52) u116 116)⟩,⟨(R u85 Z1122 85),(R u112 Z2378 112),(R Z5250 u27 27),(R u85 Z1122 85)⟩,⟨(R u96 Z1446 96),(R Z2839 u117 117),(R (R Z6998 u34 34) u98 98),(R u96 Z1446 96)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1954,Z3395,(R (R Z7595 u34 34) u98 98)⟩,⟨(R (R Z719 u77 77) u80 80),(R u11 Z2204 11),Z3871,(R (R Z719 u77 77) u80 80)⟩,⟨(R u85 Z1187 85),(R u112 Z2433 112),Z5497,(R u85 Z1187 85)⟩,⟨(R u96 Z1546 96),Z2962,(R (R Z7133 u34 34) u98 98),(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1606 96),(R (R Z3131 u53 53) u57 57),(R (R Z7249 u34 34) u98 98)⟩,⟨(R Z379 u16 16),Z2018,Z3555,(R (R Z7752 u34 34) u98 98)⟩,⟨(R (R Z959 u17 17) u51 51),(R u112 Z2279 112),(R Z4940 u27 27),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u27 27) u57 57),(R u50 (R u49 Z2529 49) 50),(R (R (R (R Z6842 u34 34) u52 52) u98 98) u116 116),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u27 27) u57 57)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1788 u33 33) u51 51),(R Z3207 u128 128),Z7493⟩,⟨(R Z509 u66 66),(R u112 Z2073 112),Z3666,Z7779⟩,⟨Z1027,Z2335,Z5109,Z1027⟩,⟨(R Z1357 u89 89),(R (R Z2810 u51 51) u53 53),Z6903,(R Z1357 u89 89)⟩⟩,⟨⟨(R Z191 u66 66),Z1871,Z3323,Z7549⟩,⟨(R u13 Z632 13),Z2165,Z3822,(R (R Z7838 u52 52) u116 116)⟩,⟨(R u85 Z1128 85),(R u112 Z2388 112),Z5269,(R u85 Z1128 85)⟩,⟨(R u96 Z1456 96),(R (R Z2887 u116 116) u128 128),(R (R Z7043 u34 34) u98 98),(R u96 Z1456 96)⟩⟩,⟨⟨Z308,(R Z1972 u98 98),Z3428,(R (R Z7734 u34 34) u98 98)⟩,⟨(R u13 (R u11 Z735 11) 13),Z2218,Z3875,(R u13 (R u11 Z735 11) 13)⟩,⟨Z1191,(R u112 Z2437 112),(R Z5687 u27 27),Z1191⟩,⟨(R u96 Z1556 96),(R Z2997 u114 114),(R (R Z7139 u52 52) u116 116),(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1643 96),(R Z3152 u117 117),(R (R Z7253 u34 34) u98 98)⟩,⟨(R Z403 u80 80),Z2027,Z3613,(R (R (R (R Z7756 u34 34) u52 52) u98 98) u116 116)⟩,⟨Z980,(R u112 Z2286 112),(R Z4979 u27 27),Z980⟩,⟨(R u25 Z1315 25),(R u113 Z2614 113),(R (R Z6846 u34 34) u98 98),(R u25 Z1315 25)⟩⟩,⟨⟨(R u65 Z127 65),Z1812,Z3222,(R (R Z7523 u34 34) u98 98)⟩,⟨(R (R u11 (R Z533 u9 9) 11) u27 27),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3701,(R (R Z7797 u52 52) u116 116)⟩,⟨(R Z1039 u116 116),(R Z2346 u77 77),Z5172,(R Z1039 u116 116)⟩,⟨Z1404,Z2820,Z6956,Z1404⟩⟩,⟨⟨(R u13 (R u1 Z205 1) 13),Z1899,Z3327,(R (R Z7553 u52 52) u116 116)⟩,⟨(R u13 (R Z639 u9 9) 13),Z2172,Z3854,(R u13 (R Z639 u9 9) 13)⟩,⟨Z1147,(R u48 Z2408 48),(R Z5357 u27 27),Z1147⟩,⟨(R u25 (R u13 Z1485 13) 25),(R u113 Z2921 113),Z7088,(R u25 (R u13 Z1485 13) 25)⟩⟩,⟨⟨Z322,Z1977,Z3445,(R (R Z7740 u34 34) u98 98)⟩,⟨(R (R Z774 u77 77) u80 80),(R Z2238 u75 75),Z3879,(R (R Z774 u77 77) u80 80)⟩,⟨Z1201,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z5862,Z1201⟩,⟨(R u96 Z1560 96),Z3030,Z7153,(R u96 Z1560 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u96 Z1599 96),Z3046,(R (R Z7162 u52 52) u116 116)⟩,⟨(R Z348 u69 69),Z2004,Z3455,(R (R Z7745 u34 34) u98 98)⟩,⟨(R u50 Z903 50),(R u48 Z2243 48),Z4791,(R u50 Z903 50)⟩,⟨(R u96 Z1235 96),(R u112 Z2478 112),(R (R Z6754 u34 34) u98 98),(R u96 Z1235 96)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1652 96),(R Z3179 u64 64),(R (R Z7266 u52 52) u116 116)⟩,⟨Z459,(R u112 Z2058 112),Z3644,(R (R Z7763 u34 34) u98 98)⟩,⟨Z989,(R u13 Z2314 13),Z5030,Z989⟩,⟨Z1349,Z2734,(R (R Z6863 u52 52) u116 116),Z1349⟩⟩,⟨⟨Z159,Z1818,Z3251,(R (R Z7529 u34 34) u98 98)⟩,⟨(R Z591 u16 16),Z2133,Z3710,(R (R Z7818 u52 52) u116 116)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u112 Z2375 112),Z5225,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 Z1430 32),(R Z2835 u117 117),(R (R (R (R Z6995 u34 34) u52 52) u98 98) u116 116),(R u32 Z1430 32)⟩⟩,⟨⟨Z261,Z1924,Z3384,(R (R Z7589 u34 34) u98 98)⟩,⟨(R u13 Z676 13),Z2189,Z3868,(R u13 Z676 13)⟩,⟨(R u85 Z1178 85),(R u112 Z2430 112),Z5397,(R u85 Z1178 85)⟩,⟨(R u32 Z1533 32),(R u113 Z2936 113),(R (R Z7130 u34 34) u98 98),(R u32 Z1533 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1603 96),(R (R Z3104 u116 116) u128 128),Z7219⟩,⟨Z353,Z2015,Z3503,(R (R Z7749 u34 34) u98 98)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u112 Z2273 112),(R Z4909 u27 27),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1244 96),(R u113 Z2513 113),(R (R Z6839 u34 34) u98 98),(R u96 Z1244 96)⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R u113 (R u65 Z1705 65) 113),Z3190,(R (R Z7280 u52 52) u116 116)⟩,⟨Z497,(R u112 Z2067 112),Z3651,(R (R Z7768 u34 34) u98 98)⟩,⟨Z1018,Z2329,(R Z5061 u27 27),Z1018⟩,⟨Z1353,(R (R Z2783 u114 114) u117 117),(R (R Z6891 u34 34) u98 98),Z1353⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1868 u98 98) u116 116),Z3319,Z7539⟩,⟨(R (R Z612 u75 75) u80 80),Z2146,Z3762,Z7827⟩,⟨(R u85 Z1125 85),(R u112 Z2385 112),(R Z5253 u27 27),(R u85 Z1125 85)⟩,⟨(R u96 Z1450 96),Z2840,(R (R Z6999 u34 34) u98 98),(R u96 Z1450 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1958,Z3424,(R (R Z7596 u34 34) u98 98)⟩,⟨(R (R Z720 u77 77) u80 80),(R u11 Z2205 11),Z3872,(R (R Z720 u77 77) u80 80)⟩,⟨(R u85 Z1188 85),(R u112 Z2434 112),Z5543,(R u85 Z1188 85)⟩,⟨(R u96 Z1547 96),(R Z2993 u114 114),(R (R Z7134 u34 34) u98 98),(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1607 96),Z3141,(R (R Z7250 u34 34) u98 98)⟩,⟨Z380,Z2019,Z3559,(R (R Z7753 u34 34) u98 98)⟩,⟨(R (R (R Z960 u17 17) u27 27) u51 51),(R u112 Z2280 112),Z4944,(R (R (R Z960 u17 17) u27 27) u51 51)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R u50 (R u49 Z2531 49) 50),(R (R Z6843 u34 34) u98 98),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1789 u33 33) u51 51),(R Z3208 u128 128),Z7494⟩,⟨(R Z510 u66 66),(R u112 Z2074 112),Z3668,(R (R Z7782 u52 52) u116 116)⟩,⟨Z1029,Z2338,(R Z5115 u27 27),Z1029⟩,⟨(R Z1358 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z6907 u34 34) u98 98),(R Z1358 u89 89)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1894 u33 33) u53 53),Z3324,Z7550⟩,⟨(R u13 Z633 13),Z2166,Z3823,(R (R Z7840 u52 52) u116 116)⟩,⟨(R u85 Z1129 85),(R u112 Z2389 112),Z5292,(R u85 Z1129 85)⟩,⟨(R u96 Z1457 96),(R (R Z2888 u116 116) u128 128),(R (R Z7047 u52 52) u116 116),(R u96 Z1457 96)⟩⟩,⟨⟨Z309,(R Z1973 u98 98),Z3430,(R (R (R (R Z7735 u34 34) u52 52) u98 98) u116 116)⟩,⟨(R (R (R Z771 u75 75) u77 77) u80 80),Z2226,Z3876,(R (R (R Z771 u75 75) u77 77) u80 80)⟩,⟨Z1192,(R u48 Z2457 48),Z5777,Z1192⟩,⟨(R u96 Z1557 96),Z2999,Z7145,(R u96 Z1557 96)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1644 96),(R Z3153 u117 117),(R (R Z7254 u34 34) u98 98)⟩,⟨(R Z404 u80 80),Z2028,Z3614,(R (R (R (R Z7757 u34 34) u52 52) u98 98) u116 116)⟩,⟨(R Z983 u81 81),(R u112 Z2287 112),(R Z4992 u27 27),(R Z983 u81 81)⟩,⟨(R u25 Z1316 25),(R u113 Z2615 113),(R (R Z6847 u34 34) u98 98),(R u25 Z1316 25)⟩⟩,⟨⟨(R u65 Z130 65),Z1813,(R Z3234 u64 64),(R (R Z7524 u34 34) u98 98)⟩,⟨(R (R u11 (R Z536 u9 9) 11) u27 27),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3703,(R (R Z7803 u52 52) u116 116)⟩,⟨(R Z1040 u116 116),(R Z2347 u77 77),Z5181,(R Z1040 u116 116)⟩,⟨(R (R Z1407 u75 75) u89 89),Z2823,(R (R Z6961 u34 34) u98 98),(R (R Z1407 u75 75) u89 89)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1919 u69 69),Z3328,(R (R Z7555 u52 52) u116 116)⟩,⟨(R u13 (R Z640 u9 9) 13),Z2178,Z3855,(R u13 (R Z640 u9 9) 13)⟩,⟨Z1148,(R u48 Z2409 48),Z5374,Z1148⟩,⟨(R u85 Z1501 85),(R u113 Z2924 113),(R (R Z7089 u52 52) u116 116),(R u85 Z1501 85)⟩⟩,⟨⟨Z323,Z1989,Z3446,(R (R Z7741 u34 34) u98 98)⟩,⟨Z883,(R Z2239 u75 75),Z3880,Z883⟩,⟨(R u32 Z1206 32),(R u112 Z2472 112),(R (R Z6721 u34 34) u98 98),(R u32 Z1206 32)⟩,⟨(R u96 Z1561 96),Z3031,(R (R Z7158 u52 52) u116 116),(R u96 Z1561 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u96 Z1600 96),Z3051,(R (R Z7205 u34 34) u98 98)⟩,⟨(R Z349 u69 69),Z2006,Z3456,(R (R Z7746 u34 34) u98 98)⟩,⟨Z920,(R u48 Z2253 48),Z4816,Z920⟩,⟨(R u96 Z1236 96),(R u112 Z2481 112),(R (R Z6758 u52 52) u116 116),(R u96 Z1236 96)⟩⟩,⟨⟨(R u11 (R u1 Z99 1) 11),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3182 u64 64),Z7273⟩,⟨Z472,(R u112 Z2061 112),Z3645,(R (R Z7765 u34 34) u98 98)⟩,⟨Z992,(R u13 Z2315 13),Z5036,Z992⟩,⟨Z1350,Z2748,Z6864,Z1350⟩⟩,⟨⟨Z160,Z1853,(R Z3258 u128 128),(R (R Z7530 u34 34) u98 98)⟩,⟨Z605,Z2134,Z3713,(R (R Z7819 u52 52) u116 116)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u112 Z2376 112),(R Z5235 u27 27),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1440 96),(R Z2836 u117 117),(R (R Z6996 u34 34) u98 98),(R u96 Z1440 96)⟩⟩,⟨⟨Z288,Z1934,Z3385,(R (R (R (R Z7591 u34 34) u52 52) u98 98) u116 116)⟩,⟨(R Z697 u16 16),Z2191,Z3869,(R Z697 u16 16)⟩,⟨(R u85 Z1185 85),(R u112 Z2431 112),Z5406,(R u85 Z1185 85)⟩,⟨(R u32 Z1534 32),Z2946,(R (R (R (R Z7131 u34 34) u52 52) u98 98) u116 116),(R u32 Z1534 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R u96 Z1604 96),Z3105,(R (R Z7221 u52 52) u116 116)⟩,⟨Z354,Z2016,Z3505,(R (R Z7750 u34 34) u98 98)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u112 Z2274 112),Z4915,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1245 96),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R Z6840 u34 34) u98 98),(R u96 Z1245 96)⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),Z1765,Z3202,(R (R Z7281 u52 52) u116 116)⟩,⟨(R Z506 u66 66),(R u112 Z2070 112),Z3663,(R (R Z7770 u52 52) u116 116)⟩,⟨Z1021,Z2332,Z5082,Z1021⟩,⟨(R Z1354 u89 89),(R (R Z2785 u114 114) u117 117),Z6893,(R Z1354 u89 89)⟩⟩,⟨⟨(R Z189 u66 66),(R Z1869 u116 116),Z3320,Z7542⟩,⟨(R (R Z616 u75 75) u80 80),Z2159,Z3763,(R (R Z7833 u52 52) u116 116)⟩,⟨(R u85 Z1126 85),(R u112 Z2386 112),(R Z5256 u27 27),(R u85 Z1126 85)⟩,⟨(R u96 Z1451 96),Z2870,(R (R Z7000 u34 34) u98 98),(R u96 Z1451 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1959,Z3425,Z7609⟩,⟨(R (R Z721 u77 77) u80 80),(R u11 Z2209 11),Z3873,(R (R Z721 u77 77) u80 80)⟩,⟨(R u85 Z1189 85),(R u112 Z2435 112),Z5566,(R u85 Z1189 85)⟩,⟨(R u96 Z1548 96),(R Z2994 u114 114),(R (R Z7135 u34 34) u98 98),(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u96 Z1608 96),Z3143,(R (R (R (R Z7251 u34 34) u52 52) u98 98) u116 116)⟩,⟨Z385,Z2022,Z3560,(R (R (R (R Z7754 u34 34) u52 52) u98 98) u116 116)⟩,⟨(R (R (R Z962 u17 17) u27 27) u51 51),(R u112 Z2281 112),Z4946,(R (R (R Z962 u17 17) u27 27) u51 51)⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u27 27) u57 57),(R u113 Z2612 113),(R (R Z6844 u34 34) u98 98),(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u27 27) u57 57)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1791 u33 33) u51 51),(R Z3210 u128 128),(R (R Z7495 u52 52) u116 116)⟩,⟨(R Z511 u66 66),Z2083,Z3670,(R (R Z7783 u52 52) u116 116)⟩,⟨(R Z1037 u116 116),(R Z2343 u77 77),(R Z5132 u27 27),(R Z1037 u116 116)⟩,⟨Z1359,Z2818,Z6914,Z1359⟩⟩,⟨⟨(R u13 (R u1 Z199 1) 13),(R (R Z1896 u33 33) u53 53),Z3325,Z7551⟩,⟨(R u13 Z634 13),Z2168,Z3824,(R (R Z7841 u52 52) u116 116)⟩,⟨(R u85 Z1130 85),(R u112 Z2390 112),Z5301,(R u85 Z1130 85)⟩,⟨(R u96 Z1458 96),(R (R Z2891 u116 116) u128 128),(R (R Z7085 u34 34) u98 98),(R u96 Z1458 96)⟩⟩,⟨⟨Z310,(R Z1975 u98 98),Z3433,(R (R Z7736 u34 34) u98 98)⟩,⟨(R (R (R Z772 u75 75) u77 77) u80 80),Z2229,Z3877,(R (R (R Z772 u75 75) u77 77) u80 80)⟩,⟨Z1193,(R u48 Z2461 48),Z5841,Z1193⟩,⟨(R u96 Z1558 96),(R (R (R Z3023 u27 27) u51 51) u57 57),(R (R Z7146 u52 52) u116 116),(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u96 Z1645 96),(R Z3156 u117 117),(R (R Z7255 u34 34) u98 98)⟩,⟨(R Z405 u80 80),Z2029,Z3615,(R (R (R (R Z7758 u34 34) u52 52) u98 98) u116 116)⟩,⟨(R Z985 u81 81),Z2295,(R Z4994 u27 27),(R Z985 u81 81)⟩,⟨(R u25 Z1317 25),(R u113 Z2616 113),(R (R Z6850 u52 52) u116 116),(R u25 Z1317 25)⟩⟩,⟨⟨(R Z139 u75 75),Z1814,(R Z3235 u64 64),(R (R (R (R Z7525 u34 34) u52 52) u98 98) u116 116)⟩,⟨(R (R u11 (R Z538 u9 9) 11) u27 27),Z2125,Z3704,(R (R Z7804 u52 52) u116 116)⟩,⟨(R Z1041 u116 116),(R u48 Z2360 48),Z5182,(R Z1041 u116 116)⟩,⟨(R (R Z1409 u75 75) u89 89),Z2830,(R (R Z6992 u34 34) u98 98),(R (R Z1409 u75 75) u89 89)⟩⟩,⟨⟨(R u13 (R u1 Z212 1) 13),(R (R Z1920 u69 69) u117 117),Z3333,(R (R Z7556 u52 52) u116 116)⟩,⟨(R u13 (R Z643 u9 9) 13),Z2181,Z3856,(R u13 (R Z643 u9 9) 13)⟩,⟨Z1167,(R u48 Z2411 48),Z5382,Z1167⟩,⟨(R u85 Z1507 85),(R u113 Z2927 113),(R (R Z7097 u34 34) u98 98),(R u85 Z1507 85)⟩⟩,⟨⟨Z326,Z1990,Z3447,(R (R (R (R Z7742 u34 34) u52 52) u98 98) u116 116)⟩,⟨Z897,(R Z2240 u75 75),Z3881,Z897⟩,⟨(R u32 Z1215 32),(R u112 Z2473 112),(R (R Z6725 u52 52) u116 116),(R u32 Z1215 32)⟩,⟨Z1572,Z3032,(R (R Z7159 u52 52) u116 116),Z1572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13832 ok13832)
