import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s38971 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3457321) (lf 7453223280784909303834) (lf 1138821)) (node (lf 7181033517) (lf 1080977171206242382) (lf 7181033517) (lf 7181033517)) (node (lf 1053955576194228362) (lf 837765196524503086) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1908841) (lf 115459526115378) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 3359067) (lf 1071946878650040356) (lf 25840603766799)) (node (lf 1378133375436881971) (lf 6862891440528599253016) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027432081) (lf 1144014369366966326) (lf 14027432081) (lf 14027432081)) (node (lf 62129856913457) (lf 6051198665889813790732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1261038684137005076) (lf 734172510832263184) (lf 1044946171204288562) (lf 1261038684137005076)) (node (lf 67624193450011) (lf 7527109337371195686940) (lf 67624193450011) (lf 67624193450011)) (node (lf 1827031) (lf 9372063014101892137072) (lf 1827031) (lf 1827031)) (node (lf 66528440393785) (lf 5682263785514463297550) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12819095707) (lf 1116985077504344104) (lf 12819095707) (lf 12819095707)) (node (lf 1564833) (lf 8043699237328807100446) (lf 1564833) (lf 1564833)) (node (lf 6241869853) (lf 1107974028952256532) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099197104318) (lf 9003056021156922195982) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13490069637) (lf 3277107) (lf 882790193923768346) (lf 13490069637)) (node (lf 12684992677) (lf 131952335093872) (lf 12684992677) (lf 12684992677)) (node (lf 13758980237) (lf 9150539919346505515054) (lf 13758980237) (lf 13758980237)) (node (lf 136355079848104) (lf 945863684692525124) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 113811198828687) (lf 3342691) (lf 9224281854147646013476) (lf 113811198828687)) (node (lf 93091568025198314593337364) (lf 8855337958876459368472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 133055538446547) (lf 9371927876426256826426) (lf 133055538446547) (lf 133055538446547)) (node (lf 16443662547) (lf 9076491715581447454732) (lf 16443662547) (lf 16443662547))) (node (node (lf 1270064576834289691) (lf 774708756306296856) (lf 1126034055449444402) (lf 1270064576834289691)) (node (lf 4094124077) (lf 918820094212669468) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 945844441829752844) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302006923448) (lf 8559982882616152113166) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1351843) (lf 918829992434565166) (lf 1351843) (lf 1351843)) (node (lf 1459212463857270853) (lf 9150368779262130241576) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 945840589646340122) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 6125057704176870785044) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10403045515) (lf 3195205) (lf 8560199061995336056858) (lf 10403045515)) (node (lf 131403519221927) (lf 9371648630159615164432) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 1144009971320455214) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175161517) (lf 1157562556744679498) (lf 16175161517) (lf 16175161517))) (node (node (lf 14026940557) (lf 3277173) (lf 1098969576328544294) (lf 14026940557)) (node (lf 12416639143) (lf 6862900449926877265948) (lf 12416639143) (lf 12416639143)) (node (lf 117112149942421) (lf 1080973870054113352) (lf 117112149942421) (lf 117112149942421)) (node (lf 136355885498580) (lf 9002758782482003574796) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1286173) (lf 819744752848519196) (lf 9224444001326417690692) (lf 1286173)) (node (lf 4228341815) (lf 9372062967922403770396) (lf 4228341815) (lf 4228341815)) (node (lf 67626341195851) (lf 882794047180668942) (lf 67626341195851) (lf 67626341195851)) (node (lf 140204578660539) (lf 7453232281387094294542) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 810742502000967812) (lf 981883685752750132) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1753294) (lf 963862687556223016) (lf 1753294) (lf 1753294)) (node (lf 17114587343) (lf 747687708901818404) (lf 17114587343) (lf 17114587343)) (node (lf 3293461) (lf 882786895388885012) (lf 3293461) (lf 3293461)))) (node (node (node (lf 95118293049483) (lf 3391821) (lf 9076897047244492931098) (lf 95118293049483)) (node (lf 3288702993) (lf 8043618164838932889616) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 9371864823832450269238) (lf 5436465229) (lf 5436465229)) (node (lf 69826438094895) (lf 1126035157578367094) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136283269) (lf 3277179) (lf 8781596026274342125606) (lf 117110136283269)) (node (lf 12416639145) (lf 9371702679952213475356) (lf 12416639145) (lf 12416639145)) (node (lf 65426915254355) (lf 9371927887421373104206) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775538359) (lf 9076680866765797359628) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 121508719730829) (lf 837759151492251678) (lf 9224471026222716846154) (lf 121508719730829)) (node (lf 17114325175) (lf 8855256897381701435422) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356811) (lf 88520618557460) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 8781532962685419290638) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241189) (lf 1080966176089964602) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564270277) (lf 9150395804158429397038) (lf 14564270277) (lf 14564270277)) (node (lf 1826977) (lf 1157562554194542628) (lf 1826977) (lf 1826977)) (node (lf 3522845) (lf 8781559987581718446100) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1155205) (lf 3244331) (lf 9002749782979330211866) (lf 1155205)) (node (lf 1342130966965370924) (lf 981901277938794580) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 44535388921925) (lf 8855337970971087274030) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 130849266090017) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5301854223) (lf 3375457) (lf 7453367401470543560740) (lf 5301854223)) (node (lf 1482805) (lf 6862900447727854010392) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 9371846811632964010042) (lf 1728595) (lf 1728595)) (node (lf 13577380161131920359472) (lf 7453151215494289850380) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1253525) (lf 810737552788455440) (lf 1126010965704917042) (lf 1253525)) (node (lf 8254873627) (lf 8855274910680699322396) (lf 8254873627) (lf 8254873627)) (node (lf 5973401685) (lf 141302814277665) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950943288) (lf 7231790287708884205582) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14966841503) (lf 810742501865848876) (lf 14966841503) (lf 14966841503)) (node (lf 1548449) (lf 8043735266125826129950) (lf 1548449) (lf 1548449)) (node (lf 8389369933) (lf 738678859909857306) (lf 8389369933) (lf 8389369933)) (node (lf 1056893) (lf 9224470993237368012814) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11342651537) (lf 3424565) (lf 1071941381091901466) (lf 11342651537)) (node (lf 1433647) (lf 5756068777307456864272) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 9150548926545760272430) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960523) (lf 1098986072023400516) (lf 7449960523) (lf 7449960523))) (node (node (lf 927837191354318991) (lf 3211631) (lf 9076743930354720194596) (lf 927837191354318991)) (node (lf 134702322458773) (lf 7822347312344609701912) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 1116994970491748410) (lf 46734814781461) (lf 46734814781461)) (node (lf 1126035163149394130) (lf 7231862344203410636812) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 102814874558603) (lf 900809545872900120) (lf 9002920942854914785348) (lf 102814874558603)) (node (lf 4094074909) (lf 8855364982673246896156) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 1157559254048997388) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979483) (lf 9224065669270903930894) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1315079681447624741) (lf 981880387217866798) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747322053) (lf 837761897989619752) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 1044923634571608090) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 7748371182666264117268) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155085) (lf 3342661) (lf 9224281848650087874586) (lf 1155085)) (node (lf 855780697969049742) (lf 7379454313390888255504) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972619) (lf 9150422829054728552500) (lf 14966972619) (lf 14966972619)) (node (lf 16108044460) (lf 1157559258746617938) (lf 16108044460) (lf 16108044460))) (node (node (lf 46731190542357) (lf 3211639) (lf 7748515307749944885286) (lf 46731190542357)) (node (lf 1107989974287311014) (lf 8043492070646436053020) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704738771093) (lf 1144024264971616328) (lf 134704738771093) (lf 134704738771093)) (node (lf 136355885252788) (lf 909804095509250060) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 51129237069837) (lf 927831143905607708) (lf 8781596046065551425610) (lf 51129237069837)) (node (lf 4228309039) (lf 6862963501421172195358) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 1157555955648282638) (lf 50033349713947) (lf 50033349713947)) (node (lf 1144052310303654074) (lf 9224119712466432475150) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 3691323431) (lf 1144013272338382900) (lf 3691323431) (lf 3691323431)) (node (lf 1477237858288402505) (lf 1080956277868068904) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 778329) (lf 909817295487451172) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 1071938082557018132) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112710479126669) (lf 3359055) (lf 7231871364596804927524) (lf 112710479126669)) (node (lf 7583703057) (lf 7822320286348798918672) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 8855392018564662329398) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735759) (lf 6051171644292049518604) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954862087250813060) (lf 3391869) (lf 9224416963235979001894) (lf 954862087250813060)) (node (lf 12416622745) (lf 9371720694350722990108) (lf 12416622745) (lf 12416622745)) (node (lf 1540295950055702615) (lf 8855401042256591503444) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 140204310421719) (lf 8781559983183671934988) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8117414157133615939724) (lf 89620801880094) (lf 9003083080138081812562) (lf 8117414157133615939724)) (node (lf 516157) (lf 7822257243650597011486) (lf 516157) (lf 516157)) (node (lf 138003407855771) (lf 909808493555621908) (lf 138003407855771) (lf 138003407855771)) (node (lf 69826975227999) (lf 7748542316153569624078) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 128104447402149) (lf 918844286085726280) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033081294923) (lf 7600878309163263246382) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810593) (lf 1157536166049300518) (lf 1810593) (lf 1810593)) (node (lf 3473695) (lf 8560235087493820203028) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 10000375941) (lf 3391789) (lf 7231871359099246788634) (lf 10000375941)) (node (lf 1417261) (lf 981902377450422358) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 7822347324439237607470) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361843598065704) (lf 134151224066098) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 96216999387275) (lf 3490145) (lf 9002893903664964468772) (lf 96216999387275)) (node (lf 33538661834773) (lf 6862999526919656341528) (lf 33538661834773) (lf 33538661834773)) (node (lf 185823505580115) (lf 8043708259921224646714) (lf 185823505580115) (lf 185823505580115)) (node (lf 132507192074449) (lf 9224038646573628030988) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563877013) (lf 927831143100301328) (lf 1108000964973576242) (lf 14563877013)) (node (lf 104466222637210) (lf 7600959364060951412764) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973385289) (lf 1157503178955145228) (lf 5973385289) (lf 5973385289)) (node (lf 136905775554793) (lf 9002677718788222386190) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270367) (lf 963864889196724268) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 981871588507598878) (lf 2105529) (lf 2105529)) (node (lf 14832853197) (lf 1157516374034399258) (lf 14832853197) (lf 14832853197)) (node (lf 2105593) (lf 693635709831168020) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92369178460292) (lf 3375425) (lf 7453367395972985421850) (lf 92369178460292)) (node (lf 4228243495) (lf 684626316519211024) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 9150566940944269787182) (lf 1695823) (lf 1695823)) (node (lf 876619) (lf 1157562556342026308) (lf 876619) (lf 876619))) (node (node (lf 44531361898509) (lf 3375473) (lf 9003083054849314373668) (lf 44531361898509)) (node (lf 1098979476296204436) (lf 8855392002071987912728) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762974726246480931749908) (lf 8855365006862502707272) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528305913909) (lf 9076536751577721241612) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407194820747) (lf 1080953530968047640) (lf 8781596042767016542276) (lf 120407194820747)) (node (lf 8389107741) (lf 954848891231698972) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 725164211931660302) (lf 1794139) (lf 1794139)) (node (lf 68727731871803) (lf 7453223274187839537166) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 160532187676709) (lf 1144009973803499566) (lf 160532187676709) (lf 160532187676709)) (node (lf 954875284611965060) (lf 8855337967672552390696) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8523603999) (lf 1098966830100152346) (lf 8523603999) (lf 8523603999)) (node (lf 3375377) (lf 9224110708565712601108) (lf 3375377) (lf 3375377)))) (node (node (node (lf 42334217805837) (lf 3457353) (lf 9076743924857162055706) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 9371702673355143708688) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 9372026952319524274228) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 1157559260223012968) (lf 1957999) (lf 1957999))) (node (node (lf 1243039680132481045) (lf 3408249) (lf 9076680881059448520742) (lf 1243039680132481045)) (node (lf 8120639543) (lf 9371657643955939688476) (lf 8120639543) (lf 8120639543)) (node (lf 134704470204565) (lf 954875279510765644) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440148023) (lf 1098955282677383180) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736230924) (lf 1080953531236483100) (lf 8781695125257353756746) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 7379481342685233922078) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439179) (lf 1157562552718147598) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372076526007534436538) (lf 1044913185855258638) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 819750800968704162) (lf 100066497888310) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 15638012101) (lf 9371765739143089799212) (lf 15638012101) (lf 15638012101)) (node (lf 729169) (lf 1071946882073083940) (lf 729169) (lf 729169)) (node (lf 3277083) (lf 7453367392674450538516) (lf 3277083) (lf 3277083)))) (node (node (node (lf 6346382602072256233604) (lf 3227987) (lf 8781397866791225835556) (lf 6346382602072256233604)) (node (lf 16174686383) (lf 7822338300747308433424) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 8855419040162426601526) (lf 5436416017) (lf 5436416017)) (node (lf 140203773255855) (lf 7453124193896525578252) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429905049) (lf 3506557) (lf 909834881834975282) (lf 14429905049)) (node (lf 16711622809) (lf 9371729701549977747484) (lf 16711622809) (lf 16711622809)) (node (lf 1777879) (lf 1080981566635507798) (lf 1777879) (lf 1777879)) (node (lf 1144050661371822294) (lf 8560235083095773691916) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 52228882915343) (lf 819747502097350696) (lf 9224480053213180903534) (lf 52228882915343)) (node (lf 466993) (lf 9150422816960100646942) (lf 466993) (lf 466993)) (node (lf 9224371956933029675162) (lf 1157540562887917588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578889967) (lf 9076707889463073259534) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 128105521160359) (lf 1117002669690388552) (lf 128105521160359) (lf 128105521160359)) (node (lf 1486246157188972619) (lf 9150404811357684154414) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 2105553) (lf 1157560355305472038) (lf 2105553) (lf 2105553)) (node (lf 3195173) (lf 9003056024455457079316) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 13221666949) (lf 3522863) (lf 8781397861293667696666) (lf 13221666949)) (node (lf 4094009357) (lf 1080983768276009050) (lf 4094009357) (lf 4094009357)) (node (lf 13758980293) (lf 927837189072076846) (lf 13758980293) (lf 13758980293)) (node (lf 136904835670185) (lf 137447141163041) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198713999) (lf 3195235) (lf 8560199067492894195748) (lf 113811198713999)) (node (lf 64324987412501) (lf 9371783742546483036184) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605361377491) (lf 8043735281518988918842) (lf 133605361377491) (lf 133605361377491)) (node (lf 16174948529) (lf 7231817308207136849932) (lf 16174948529) (lf 16174948529))) (node (node (lf 50031738724379) (lf 1080953530431176720) (lf 1126027458379579442) (lf 50031738724379)) (node (lf 137451571470490) (lf 900805695703154716) (lf 137451571470490) (lf 137451571470490)) (node (lf 5973286937) (lf 1157516373094875148) (lf 5973286937) (lf 5973286937)) (node (lf 136905641238713) (lf 693632411296284686) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319071) (lf 810743601377476654) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 7379481348182792060968) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 882794047985975322) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 8559982885914686996500) (lf 3285391) (lf 3285391)))) (node (node (node (lf 109962438312080) (lf 3506497) (lf 9002893898167406329882) (lf 109962438312080)) (node (lf 7449600047) (lf 6862891436130552741904) (lf 7449600047) (lf 7449600047)) (node (lf 100949364644900102929465358) (lf 1080959576402952238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 1071967770646528074) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389090458612408332) (lf 3482023) (lf 882796790993535014) (lf 10035389090458612408332)) (node (lf 31339772796967) (lf 9372026936926361485336) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785989) (lf 963880279742267464) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675407238955171892) (lf 7453232280287582666764) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 981871590655615114) (lf 756694358065217564) (lf 9076843027138708570180) (lf 981871590655615114)) (node (lf 12685058221) (lf 981870488995971100) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978123) (lf 738668412871671822) (lf 67626206978123) (lf 67626206978123)) (node (lf 67627146502203) (lf 9076536752677232869390) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 6641602578041397330052) (lf 918833290969448500) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430101705) (lf 8855364989270316662824) (lf 14430101705) (lf 14430101705)) (node (lf 14967070879) (lf 1125984577425514522) (lf 14967070879) (lf 14967070879)) (node (lf 3490065) (lf 7748380189865518874644) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1207006484530167821) (lf 3244363) (lf 9224416956638909235226) (lf 1207006484530167821)) (node (lf 3288719401) (lf 9371729694952907980816) (lf 3288719401) (lf 3288719401)) (node (lf 16040714383) (lf 9150422830154240180278) (lf 16040714383) (lf 16040714383)) (node (lf 69826572574767) (lf 1157560360137310318) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108257235077) (lf 3506553) (lf 8781559997477323096102) (lf 117108257235077)) (node (lf 3825541145) (lf 7822176177757792567324) (lf 3825541145) (lf 3825541145)) (node (lf 9002984002601856041108) (lf 9372062994310682837068) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1684412239320891446) (lf 7748515293456293724172) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 121506572230797) (lf 756694358199435294) (lf 9003083075740035301450) (lf 121506572230797)) (node (lf 12819325087) (lf 7822230222052832739358) (lf 12819325087) (lf 12819325087)) (node (lf 121510733373595) (lf 747678904554364948) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227619388) (lf 1125977980355887118) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 100067236438178) (lf 927843788759089210) (lf 100067236438178) (lf 100067236438178)) (node (lf 15638143177) (lf 9372026947921477763116) (lf 15638143177) (lf 15638143177)) (node (lf 1827037) (lf 1098968477689872420) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 9076680871163843870740) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7527046286980775231620) (lf 3391829) (lf 882795691481907236) (lf 7527046286980775231620)) (node (lf 11879653521) (lf 9372026932528314974224) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 1080963974449463350) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788145326) (lf 9002650696090946486284) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14362787992) (lf 3441023) (lf 1098986069003108402) (lf 14362787992)) (node (lf 4228341811) (lf 6863008536317934354460) (lf 4228341811) (lf 4228341811)) (node (lf 16577650899) (lf 9372026973210245202010) (lf 16577650899) (lf 16577650899)) (node (lf 1144050111280234678) (lf 9224317869750525509644) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10551960982613844549658) (lf 954855490918711336) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 96718788214909369626001440) (lf 7822320294045380313118) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810525) (lf 1098959680723755028) (lf 1810525) (lf 1810525)) (node (lf 140204578824383) (lf 9002956941965119864846) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15637749925) (lf 1117004868713644108) (lf 15637749925) (lf 15637749925)) (node (lf 129206375243915) (lf 7822257252446690033710) (lf 129206375243915) (lf 129206375243915)) (node (lf 1990891) (lf 111055640870945) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 9224470996535902896148) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1335429) (lf 3522857) (lf 7748371185964799000602) (lf 1335429)) (node (lf 7181131821) (lf 113260637421646) (lf 7181131821) (lf 7181131821)) (node (lf 1053962173263995018) (lf 9371783754641110941742) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 66528037642313) (lf 141301337702450) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789811215) (lf 3391835) (lf 1098968476816916516) (lf 43432789811215)) (node (lf 168228903354419) (lf 7822122132363240767512) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948553) (lf 8043681238323460374586) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161132323209264) (lf 6124985642184786214924) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10330573028833030774804) (lf 734173610343907344) (lf 1071967769371164722) (lf 10330573028833030774804)) (node (lf 3959840795) (lf 7600896313666168111132) (lf 3959840795) (lf 3959840795)) (node (lf 16577716439) (lf 1144046255204171888) (lf 16577716439) (lf 16577716439)) (node (lf 66528306077785) (lf 6051198666989325418510) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14966579355) (lf 92369916493864) (lf 14966579355) (lf 14966579355)) (node (lf 2105535) (lf 8043708244528061857822) (lf 2105535) (lf 2105535)) (node (lf 6241820749) (lf 1157560354097512468) (lf 6241820749) (lf 6241820749)) (node (lf 9445881518900173848766) (lf 9003083042754686468110) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11342651525) (lf 3309875) (lf 909811792090644506) (lf 11342651525)) (node (lf 11611185293) (lf 1144046257687216240) (lf 11611185293) (lf 11611185293)) (node (lf 14027432133) (lf 954858786836348974) (lf 14027432133) (lf 14027432133)) (node (lf 1117024664621220008) (lf 1157540566109143108) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 783713206245908618) (lf 3178857) (lf 8560235096289913225252) (lf 783713206245908618)) (node (lf 93091568025198314593222676) (lf 900803496679899160) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 9150666026733141884986) (lf 1744981) (lf 1744981)) (node (lf 16846348531) (lf 9224065668171392303116) (lf 16846348531) (lf 16846348531))) (node (node (lf 87421711769739) (lf 783715955561054232) (lf 7748542345840383574084) (lf 87421711769739)) (node (lf 4094124061) (lf 9371864809538799108124) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 1157540562351046668) (lf 14564384921) (lf 14564384921)) (node (lf 9445854496202495295672) (lf 8781343811501069385742) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1368227) (lf 927837191689322542) (lf 1368227) (lf 1368227)) (node (lf 178125984563269) (lf 9371729708147047514152) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604059) (lf 945844442769276954) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 738671706104954900) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624270987) (lf 3227973) (lf 8781559990880253329434) (lf 13624270987)) (node (lf 131404458746023) (lf 6862900443329807499280) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040730831) (lf 9371765743541136310324) (lf 16040730831) (lf 16040730831)) (node (lf 15772262573) (lf 1157552661676752978) (lf 15772262573) (lf 15772262573))) (node (node (lf 7674638256168252850316) (lf 3309941) (lf 1107976775717503014) (lf 7674638256168252850316)) (node (lf 12819292327) (lf 7379409283991684235292) (lf 12819292327) (lf 12819292327)) (node (lf 134704470319253) (lf 9372026963314640552008) (lf 134704470319253) (lf 134704470319253)) (node (lf 136355885498548) (lf 9076545758776975998988) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 15944730714125) (lf 837759151358033948) (lf 9224471022924181962820) (lf 15944730714125)) (node (lf 4228341807) (lf 1144000075715805212) (lf 4228341807) (lf 4228341807)) (node (lf 52232909840411) (lf 1157532865903755278) (lf 52232909840411) (lf 52232909840411)) (node (lf 138005018534075) (lf 7748380186566983991310) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1368103) (lf 1080962877555081268) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 981877086065737768) (lf 1646665) (lf 1646665)) (node (lf 14966972575) (lf 90170758414372) (lf 14966972575) (lf 14966972575)) (node (lf 3326229) (lf 909808493555761172) (lf 3326229) (lf 3326229)))) (node (node (node (lf 112710479093899) (lf 3440973) (lf 9224470999834437779482) (lf 112710479093899)) (node (lf 7583703085) (lf 837748703850086416) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 8855364996966898057270) (lf 5436465225) (lf 5436465225)) (node (lf 13503521126143666798638) (lf 1157562559697469558) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 810733705035423876) (lf 3309947) (lf 9002956955159259398182) (lf 810733705035423876)) (node (lf 12416639129) (lf 6862963500321660567580) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907539) (lf 1080977168588996686) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204444672215) (lf 9224254819355742208012) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 6936696433977169445004) (lf 927831144039825438) (lf 9224480033421971603530) (lf 6936696433977169445004)) (node (lf 12819226783) (lf 7379535385880762466334) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356763) (lf 141297176690708) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827243729007) (lf 9002893891570336563214) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10920940896786848227366) (lf 1116994973108994106) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15638012101) (lf 9371756733043346669614) (lf 15638012101) (lf 15638012101)) (node (lf 1810649) (lf 91262820859937) (lf 1810649) (lf 1810649)) (node (lf 3359007) (lf 9002920916466635718676) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1220741) (lf 3260715) (lf 9076536759274302636058) (lf 1220741)) (node (lf 163834346455084) (lf 1080980469741125716) (lf 163834346455084) (lf 163834346455084)) (node (lf 42336231399437) (lf 9150485876150976970798) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361844068098120) (lf 130850541649970) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 5301985295) (lf 3408225) (lf 7748515306650433257508) (lf 5301985295)) (node (lf 31339638579237) (lf 7895918115857467949080) (lf 31339638579237) (lf 31339638579237)) (node (lf 50033618231379) (lf 7822338323837052616762) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 7748299120674179547148) (lf 16175194345) (lf 16175194345))) (node (node (lf 1515673) (lf 837759150552727568) (lf 1044950569250865202) (lf 1515673)) (node (lf 94905178124558541550665754) (lf 9150422815860589019164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401673) (lf 141303619682337) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950812216) (lf 7453151216593801478158) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122608365592719) (lf 837764099630121004) (lf 122608365592719) (lf 122608365592719)) (node (lf 2105533) (lf 8043744273325080887326) (lf 2105533) (lf 2105533)) (node (lf 6241755165) (lf 747682203089248282) (lf 6241755165) (lf 6241755165)) (node (lf 1056889) (lf 9224480000436622770190) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13490135185) (lf 3359031) (lf 1098962979258777626) (lf 13490135185)) (node (lf 3288719399) (lf 7379382255796850196496) (lf 3288719399) (lf 3288719399)) (node (lf 13758931085) (lf 963865986091106350) (lf 13758931085) (lf 13758931085)) (node (lf 909419) (lf 1157559257807093828) (lf 909419) (lf 909419))) (node (node (lf 927837191354310794) (lf 3244399) (lf 9224317882944665042980) (lf 927837191354310794)) (node (lf 846777897163456660) (lf 7896134288639582126104) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 64327135158293) (lf 9372062984415078187066) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 7748371178268217606156) (lf 2007157) (lf 2007157))) (node (node (lf 120407060603019) (lf 954852741401444376) (lf 9076707919149887209540) (lf 120407060603019)) (node (lf 8389107765) (lf 9371873816738053865500) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 1157560353560641548) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979451) (lf 6125057700878335901710) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1315079681447624741) (lf 1080959579020197934) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 112713432342661) (lf 9371783751342576058408) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376054815) (lf 1157552657918656538) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 8781388850795878055956) (lf 3178765) (lf 3178765)))) (node (node (node (lf 24740957921293) (lf 3375433) (lf 8560235090792355086362) (lf 24740957921293)) (node (lf 1071961176731410598) (lf 7600815242275805528080) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714443) (lf 837768495059386420) (lf 16040714443) (lf 16040714443)) (node (lf 131957100478636) (lf 1157560358258262098) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 46732801155093) (lf 3252619) (lf 8560172046994641551398) (lf 46732801155093)) (node (lf 1515577) (lf 8855148809891132719132) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 9371873843126332932172) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 945832893065084940) (lf 2023543) (lf 2023543))) (node (node (lf 85835946946058649289785356) (lf 954852741669879836) (lf 9002956974950468698186) (lf 85835946946058649289785356)) (node (lf 4228309023) (lf 8043555122140730982430) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694811) (lf 1098956383061966862) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052310303523002) (lf 882783596854001678) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 3691372583) (lf 837769597188259894) (lf 3691372583) (lf 3691372583)) (node (lf 12101532535098593321028) (lf 9372026945722454507560) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 778321) (lf 1157536165915082788) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 1098959680723894292) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112711552868493) (lf 3457359) (lf 7453232293481722200100) (lf 112711552868493)) (node (lf 11879702701) (lf 7896107262643771342864) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 9150539923744552026166) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 6124958620587021942796) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087519248516) (lf 3416479) (lf 9003083055948826001446) (lf 954862087519248516)) (node (lf 16711622837) (lf 6862972507520915324956) (lf 16711622837) (lf 16711622837)) (node (lf 14564384979) (lf 1080980467123880020) (lf 14564384979) (lf 14564384979)) (node (lf 140204310421687) (lf 9002920912068589207564) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8117414157133615890572) (lf 774711505823563816) (lf 9224444009022999085138) (lf 8117414157133615890572)) (node (lf 516153) (lf 7896044219945569435678) (lf 516153) (lf 516153)) (node (lf 138003407790235) (lf 909808497246945300) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634616894) (lf 8560199055398266290190) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11879653543) (lf 954873083104755784) (lf 11879653543) (lf 11879653543)) (node (lf 12175328519692063703115) (lf 7822239238048180518958) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1777873) (lf 1157552658723962918) (lf 1777873) (lf 1777873)) (node (lf 3490079) (lf 8781596016378737475604) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 11074117765) (lf 3457325) (lf 7453232287984164061210) (lf 11074117765)) (node (lf 3288703013) (lf 1080981569252753494) (lf 3288703013) (lf 3288703013)) (node (lf 14027432139) (lf 8043708253324154880046) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803273) (lf 141303619682354) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113809185431691) (lf 3514795) (lf 9076680879959936892964) (lf 113809185431691)) (node (lf 64325524299827) (lf 9371765728147973521432) (lf 64325524299827) (lf 64325524299827)) (node (lf 185823505596499) (lf 8855364999165921312826) (lf 185823505596499) (lf 185823505596499)) (node (lf 132507191877809) (lf 6051225687487578062860) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 954852740864573456) (lf 1126015363751493682) (lf 1269787)) (node (lf 137451705696443) (lf 7822320292945868685340) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901717) (lf 1157506477490077708) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554777) (lf 9224038647673139658766) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270365) (lf 981879287706239020) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 9371927861033094037534) (lf 1450145) (lf 1450145)) (node (lf 14832853149) (lf 88521021210650) (lf 14832853149) (lf 14832853149)) (node (lf 2105585) (lf 7231817312605183361044) (lf 2105585) (lf 2105585)))) (node (node (node (lf 109961364504708) (lf 3408193) (lf 7748515301152875118618) (lf 109961364504708)) (node (lf 3154436111) (lf 5829873768000938803216) (lf 3154436111) (lf 3154436111)) (node (lf 61029271330891) (lf 981880384600621102) (lf 61029271330891) (lf 61029271330891)) (node (lf 1958123) (lf 1157540566511796298) (lf 1958123) (lf 1958123))) (node (node (lf 10035389081661512728588) (lf 3408241) (lf 9076870031144286797860) (lf 10035389081661512728588)) (node (lf 1098981675319459988) (lf 954846692208443416) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762974726248130400518164) (lf 8855392028460266979400) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329169461) (lf 9224110704167666089996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073901723) (lf 1116982327987077144) (lf 9002956971651933814852) (lf 120409073901723)) (node (lf 12685107381) (lf 8855401011470265925660) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278219) (lf 693632416597884942) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827243630683) (lf 7748371179367729233934) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 99517413531813) (lf 819754099167117364) (lf 99517413531813) (lf 99517413531813)) (node (lf 112163609419908) (lf 900812292772921384) (lf 112163609419908) (lf 112163609419908)) (node (lf 14967070935) (lf 1157559254988521498) (lf 14967070935) (lf 14967070935)) (node (lf 3408145) (lf 747678905359712276) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1206988891270283277) (lf 3490121) (lf 9224317877447106904090) (lf 1206988891270283277)) (node (lf 1071961176664227982) (lf 8043555114444149587984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532717199) (lf 9372062981116543303732) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574827) (lf 1157560359734657128) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1243039680132513813) (lf 3424633) (lf 9224254833649393369126) (lf 1243039680132513813)) (node (lf 3825639465) (lf 6862945485923151052828) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406084) (lf 9371900864724097204300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975031351) (lf 1107962482066341900) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86322065875085) (lf 1116982328255512604) (lf 9003056054142271029322) (lf 86322065875085)) (node (lf 8523341855) (lf 7600842271570151194654) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139091) (lf 725164212334313492) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084829) (lf 1071934784022134798) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 819750800968704162) (lf 1144014371850010678) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1646789) (lf 8043618180232095678508) (lf 1646789) (lf 1646789)) (node (lf 1056849) (lf 1157555957124677668) (lf 1056849) (lf 1056849)) (node (lf 3293467) (lf 7748515297854340235284) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7526974222789667537028) (lf 3277139) (lf 9002758795676143108132) (lf 7526974222789667537028)) (node (lf 11879686313) (lf 9371864802941729341456) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 981884782647132214) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788374734) (lf 7748272099076415275020) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14429905055) (lf 3539325) (lf 945863679390810162) (lf 14429905055)) (node (lf 1531963) (lf 6862999529118679597084) (lf 1531963) (lf 1531963)) (node (lf 16577667287) (lf 9372026971011221946454) (lf 16577667287) (lf 16577667287)) (node (lf 1144050661371822262) (lf 8781596011980690964492) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 52231030431771) (lf 837761900606865448) (lf 52231030431771) (lf 52231030431771)) (node (lf 1056825) (lf 837756400431480862) (lf 1056825) (lf 1056825)) (node (lf 9224371956933029609626) (lf 1044923634168954900) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578889951) (lf 9224281842053018107918) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 15637749927) (lf 109962102538312) (lf 15637749927) (lf 15637749927)) (node (lf 120410416455883) (lf 819750798014988334) (lf 120410416455883) (lf 120410416455883)) (node (lf 1712289) (lf 1157562554328760358) (lf 1712289) (lf 1712289)) (node (lf 3227941) (lf 9003083046053221351444) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 13221798021) (lf 3162419) (lf 9002758790178584969242) (lf 13221798021)) (node (lf 11068316686594672459788) (lf 1117012565295038554) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 112713566560397) (lf 9371873826633658515502) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355549880520) (lf 137449758998578) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 96217938911371) (lf 3228003) (lf 8781559996377811468324) (lf 96217938911371)) (node (lf 31339638464533) (lf 7600959361861928157208) (lf 31339638464533) (lf 31339638464533)) (node (lf 119861130461395) (lf 8855419042361449857082) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445818464106941382832) (lf 7748326142271943819276) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738740763) (lf 1116982327450206224) (lf 1099009158747635762) (lf 50031738740763)) (node (lf 137451705688218) (lf 9371846795140289593372) (lf 137451705688218) (lf 137451705688218)) (node (lf 8120901657) (lf 88520081686540) (lf 8120901657) (lf 8120901657)) (node (lf 136905641107641) (lf 7231817309306648477710) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319069) (lf 819750800632234030) (lf 1319069) (lf 1319069)) (node (lf 1613893) (lf 7600842277067709333544) (lf 1613893) (lf 1613893)) (node (lf 995415378645057692) (lf 1157532866709061658) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3318163) (lf 9002704743684521541652) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597722763) (lf 3522881) (lf 9076680874462378754074) (lf 9597722763)) (node (lf 7449468943) (lf 7379400270195359711248) (lf 7449468943) (lf 7449468943)) (node (lf 12322920488879407095822) (lf 9372026949020989390894) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16040943819) (lf 1157555959674814538) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956877) (lf 3506545) (lf 909818389160411174) (lf 9731956877)) (node (lf 34638307680295) (lf 1143997876692549656) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206611) (lf 9150566955237920948296) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641320629) (lf 7748380185467472363532) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 981886983952629915) (lf 774708756574732316) (lf 9224416979728653418564) (lf 981886983952629915)) (node (lf 12685058205) (lf 9371927859933582409756) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905995) (lf 1157516373229092878) (lf 52232909905995) (lf 52232909905995)) (node (lf 13946297033705294348346) (lf 9224110705267177717774) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 810742502202319010) (lf 927840490224205876) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14362984648) (lf 927833890537193512) (lf 14362984648) (lf 14362984648)) (node (lf 14967038159) (lf 1125988427864424474) (lf 14967038159) (lf 14967038159)) (node (lf 3522833) (lf 8781397857995132813332) (lf 3522833) (lf 3522833)))) (node (node (node (lf 86321394720907) (lf 3260747) (lf 9003083049351756234778) (lf 86321394720907)) (node (lf 3288719377) (lf 6862999522521609830416) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491791) (lf 837769594571014198) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129856700463) (lf 1157562559160598638) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136316053) (lf 3187075) (lf 9002920926362240368678) (lf 117110136316053)) (node (lf 8120639529) (lf 7895963154052764991516) (lf 8120639529) (lf 8120639529)) (node (lf 9003002017000365523092) (lf 1144026463994871884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1684415537855774774) (lf 8560172032700990390284) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 103914386137229) (lf 774708756708950046) (lf 9076870052035007725642) (lf 103914386137229)) (node (lf 17114325179) (lf 8043591150937750011934) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139035) (lf 747686058761961492) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 7453367389375915655182) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1384489) (lf 954865386523361338) (lf 1384489) (lf 1384489)) (node (lf 1777865) (lf 9372062976718496792620) (lf 1777865) (lf 1777865)) (node (lf 1827033) (lf 1157559255659610148) (lf 1827033) (lf 1827033)) (node (lf 3440925) (lf 9224254823753788719124) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7527046286980976582788) (lf 3424597) (lf 909817289648783396) (lf 7527046286980976582788)) (node (lf 16174686377) (lf 9372062961325334003728) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 9372026953419035902006) (lf 14027448465) (lf 14027448465)) (node (lf 1144045712696787118) (lf 9076437672385918910476) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117659959279768) (lf 3473791) (lf 1107993268392067122) (lf 117659959279768)) (node (lf 67624193450035) (lf 8043600157037493141532) (lf 67624193450035) (lf 67624193450035)) (node (lf 1761491) (lf 1117012562677792858) (lf 1761491) (lf 1761491)) (node (lf 2039929) (lf 9224416948942327840780) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550798350) (lf 963862690173468712) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564861) (lf 8043681222930297585694) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 1098966829697499156) (lf 6241869909) (lf 6241869909)) (node (lf 140204578693311) (lf 9076743918260092289038) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 15637881001) (lf 112161125793868) (lf 15637881001) (lf 15637881001)) (node (lf 120410416439435) (lf 8043618181331607306286) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925283) (lf 111061479538738) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 6125057707475405668378) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1335435) (lf 3162411) (lf 8560027925209495666714) (lf 1335435)) (node (lf 7181131823) (lf 1144027565989544014) (lf 7181131823) (lf 7181131823)) (node (lf 1053962173398212746) (lf 7600959373956556062766) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 66528037642281) (lf 127554154201138) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863553039) (lf 3490139) (lf 1107975676205875236) (lf 43433863553039)) (node (lf 168229171789875) (lf 8043483061248158040088) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027399313) (lf 9150485882748046737466) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161132323012656) (lf 666609714020384780) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1261056277933719577) (lf 774708755769425936) (lf 1098989367538040882) (lf 1261056277933719577)) (node (lf 8254873651) (lf 7822257242551085383708) (lf 8254873651) (lf 8254873651)) (node (lf 2023639) (lf 1144050653250683000) (lf 2023639) (lf 2023639)) (node (lf 66528306077753) (lf 6124985643284297842702) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12819095695) (lf 1144006675268616232) (lf 12819095695) (lf 12819095695)) (node (lf 1548473) (lf 8855364983772758523934) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 1125988427461771284) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 9076870019049658892302) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13490135173) (lf 3326259) (lf 945840589646479386) (lf 13490135173)) (node (lf 12684992653) (lf 136350381604984) (lf 12684992653) (lf 12684992653)) (node (lf 14027432077) (lf 9371900848231422787630) (lf 14027432077) (lf 14027432077)) (node (lf 1925227) (lf 1157552660737228868) (lf 1925227) (lf 1925227))) (node (node (lf 927828394321764490) (lf 3211625) (lf 8781596025174830497828) (lf 927828394321764490)) (node (lf 101716973625493) (lf 7822338305145354944536) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 1080966173472718906) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 6125057699778824273932) (lf 16577880275) (lf 16577880275))) (node (node (lf 102815008792731) (lf 810737553325326360) (lf 8560199085085080240196) (lf 102815008792731)) (node (lf 8389107771) (lf 7822347314543632957468) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 1157552656979132428) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 9002704740385986658318) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 954858789453594670) (lf 1351717) (lf 1351717)) (node (lf 178126521434181) (lf 9371765736944066543656) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087583) (lf 945840592800858138) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 7231862348601457147924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624369291) (lf 3260741) (lf 9002920919765170602010) (lf 13624369291)) (node (lf 131403384938639) (lf 7379409277394614468624) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448463) (lf 7822257255745224917044) (lf 14027448463) (lf 14027448463)) (node (lf 16174915757) (lf 1157555960211685458) (lf 16174915757) (lf 16174915757))) (node (node (lf 1220629) (lf 3342709) (lf 1125991174495420454) (lf 1220629)) (node (lf 16577454263) (lf 7526983236581629083676) (lf 16577454263) (lf 16577454263)) (node (lf 134704738771141) (lf 1117002667073142856) (lf 134704738771141) (lf 134704738771141)) (node (lf 1117027414004367540) (lf 9224119711366920847372) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 51129237069845) (lf 900809546141335580) (lf 9224480030123436720196) (lf 51129237069845)) (node (lf 4228341791) (lf 6862945487022662680606) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195803) (lf 1157540562485264398) (lf 67626341195803) (lf 67626341195803)) (node (lf 138004481663163) (lf 8781397854696597929998) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 30239724216359) (lf 1116991674574110772) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 9371927866530652176424) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114587295) (lf 141298250432548) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 945837291111596052) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112711552835723) (lf 3457357) (lf 9224480007033692536858) (lf 112711552835723)) (node (lf 3288670225) (lf 9371783738148436525072) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 9150512902146787754038) (lf 7583965263) (lf 7583965263)) (node (lf 13503584176538449985582) (lf 5460875833932270125068) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 954848893111279748) (lf 3342715) (lf 9224317884044176670758) (lf 954848893111279748)) (node (lf 16711622839) (lf 8043555121041219354652) (lf 16711622839) (lf 16711622839)) (node (lf 1540282755513507922) (lf 9372026966613175435342) (lf 1540282755513507922) (lf 1540282755513507922)) (node (lf 140204444672183) (lf 7748542315054057996300) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8117288054694580748428) (lf 963859941058854942) (lf 9003056058540317540434) (lf 8117288054694580748428)) (node (lf 17114325167) (lf 7527109338470707314718) (lf 17114325167) (lf 17114325167)) (node (lf 138003407855819) (lf 882794047583322132) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243728991) (lf 9076680867865308987406) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 10920940896786848227364) (lf 102265521143866) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 15638077641) (lf 6863008546213539004462) (lf 15638077641) (lf 15638077641)) (node (lf 1810641) (lf 91268122558502) (lf 1810641) (lf 1810641)) (node (lf 3408159) (lf 9076707892761608142868) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1351813) (lf 3309867) (lf 9224110711864247484442) (lf 1351813)) (node (lf 163834346553388) (lf 1117009266760155220) (lf 163834346553388) (lf 163834346553388)) (node (lf 12249052440094493458444) (lf 9371846805035894243374) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1621361844068098088) (lf 141303216980018) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 43433863667727) (lf 3440993) (lf 8560172045895129923620) (lf 43433863667727)) (node (lf 31339638579221) (lf 8043492068447412797464) (lf 31339638579221) (lf 31339638579221)) (node (lf 1522266157846528083) (lf 8043699252721969889338) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16175194321) (lf 8559955859918876213260) (lf 16175194321) (lf 16175194321))) (node (node (lf 1777817) (lf 900809545336029200) (lf 1071972167417741362) (lf 1777817)) (node (lf 138001394393243) (lf 837755300919853084) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 134151224172660) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 7748299121773691174926) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140627843104910) (lf 918828892922937388) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 8855419026968287068190) (lf 1515697) (lf 1515697)) (node (lf 8389369885) (lf 747686059164614682) (lf 8389369885) (lf 8389369885)) (node (lf 1056881) (lf 6051225691885624573972) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13490266257) (lf 3359035) (lf 1107970178647736346) (lf 13490266257)) (node (lf 3288719375) (lf 7600743184681767469072) (lf 3288719375) (lf 3288719375)) (node (lf 14832738445) (lf 9371909855430677545006) (lf 14832738445) (lf 14832738445)) (node (lf 8255266891) (lf 1107993268392067105) (lf 8255266891) (lf 8255266891))) (node (node (lf 1187857) (lf 3285391) (lf 8781695104366632828964) (lf 1187857)) (node (lf 1098981675520925860) (lf 8855364980474223640600) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135043605) (lf 1144016568390221882) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 8560027917512914272268) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120409073885339) (lf 963859940656201752) (lf 9224281871739832057924) (lf 120409073885339)) (node (lf 4094009373) (lf 8043735265026314502172) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 1125988426924900364) (lf 14564270233) (lf 14564270233)) (node (lf 68727732002907) (lf 738668407570071566) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 160531650773029) (lf 1116988376039227438) (lf 160531650773029) (lf 160531650773029)) (node (lf 117111747289221) (lf 7600959370658021179432) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604047) (lf 1071945232335880218) (lf 8523604047) (lf 8523604047)) (node (lf 3244301) (lf 9002749779680795328532) (lf 3244301) (lf 3244301)))) (node (node (node (lf 42333143965709) (lf 3408201) (lf 8781596019677272358938) (lf 42333143965709)) (node (lf 1071953480082833550) (lf 7895963147455695224848) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13893197967) (lf 9371864822732938641460) (lf 13893197967) (lf 13893197967)) (node (lf 15705145516) (lf 1157562557281550418) (lf 15705145516) (lf 15705145516))) (node (node (lf 46732801187861) (lf 3277175) (lf 8781532975879558823974) (lf 46732801187861)) (node (lf 3825655861) (lf 9150296715071022415900) (lf 3825655861) (lf 3825655861)) (node (lf 121510330671253) (lf 8043735291414593568844) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827109511255) (lf 1044912086343630860) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736280084) (lf 963859940924637212) (lf 9076743951245441122378) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 9371720695450234617886) (lf 8523341879) (lf 8523341879)) (node (lf 67626072629275) (lf 1157559254183215118) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052309766652090) (lf 909805195020877838) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1324087980348211239) (lf 954863187500105782) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027399365) (lf 9372062974519473537064) (lf 14027399365) (lf 14027399365)) (node (lf 761945) (lf 1157540563961659428) (lf 761945) (lf 761945)) (node (lf 3522841) (lf 1107966880112853012) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112711552835717) (lf 3162451) (lf 7748380198661611896868) (lf 112711552835717)) (node (lf 11879702697) (lf 8855337954478412857360) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 9371900852629469298742) (lf 5436448785) (lf 5436448785)) (node (lf 132507191861423) (lf 639588116256112652) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12282224793) (lf 3441021) (lf 9224443984833743274022) (lf 12282224793)) (node (lf 12416524441) (lf 7822203199355556839452) (lf 12416524441) (lf 12416524441)) (node (lf 14564384979) (lf 9372026969911710318676) (lf 14564384979) (lf 14564384979)) (node (lf 135805995245751) (lf 9076707888363561631756) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302559) (lf 783718705078321192) (lf 9076897078030818508882) (lf 1302559)) (node (lf 516145) (lf 8043618172535514284062) (lf 516145) (lf 516145)) (node (lf 9224371956933029675210) (lf 1157536164841340948) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186097745982) (lf 8781559984283183562766) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 128104984289447) (lf 963880282359513160) (lf 128104984289447) (lf 128104984289447)) (node (lf 1486246156383649867) (lf 7896026214343152943150) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 2105561) (lf 1157555957258895398) (lf 2105561) (lf 2105561)) (node (lf 3522847) (lf 9002956945263654748180) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 13221601413) (lf 3506477) (lf 7748380193164053757978) (lf 13221601413)) (node (lf 4094009381) (lf 1117010366271782998) (lf 4094009381) (lf 4094009381)) (node (lf 114912724082829) (lf 8855364992568851546158) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 135250735710258) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96217938927759) (lf 3539297) (lf 9224254832549881741348) (lf 96217938927759)) (node (lf 29140480991253) (lf 8043618169236979400728) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953392339) (lf 927843786141843514) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175145169) (lf 6125012663782550487052) (lf 16175145169) (lf 16175145169))) (node (node (lf 32437673631771) (lf 963859940119330832) (lf 1071984262045827122) (lf 32437673631771)) (node (lf 1126004373065261210) (lf 7896107269240841109532) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385241) (lf 725164211797442572) (lf 5973385241) (lf 5973385241)) (node (lf 136905775456441) (lf 6051225688587089690638) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270361) (lf 1116987276527599660) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 9372026940224896368670) (lf 2105521) (lf 2105521)) (node (lf 14832804045) (lf 84671052791834) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 7453178241490100633620) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109962438246532) (lf 3440961) (lf 8560172040397571784730) (lf 109962438246532)) (node (lf 7449468967) (lf 6198808649475800924176) (lf 7449468967) (lf 7449468967)) (node (lf 61028197556239) (lf 9371927869829187059758) (lf 61028197556239) (lf 61028197556239)) (node (lf 2056427) (lf 1157552661139882058) (lf 2056427) (lf 2056427))) (node (node (lf 82209907429036952849072140) (lf 3441009) (lf 9224443983734231646244) (lf 82209907429036952849072140)) (node (lf 9002857885867424645268) (lf 8855401009271242670104) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 9150539933640156676168) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407239156768852) (lf 747674507313201164) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 120409073868939) (lf 89620399226904) (lf 9076743947946906239044) (lf 120409073868939)) (node (lf 12685107373) (lf 8855419025868775440412) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978131) (lf 1157509776159227918) (lf 67626206978131) (lf 67626206978131)) (node (lf 69827243630651) (lf 8781388847497343172622) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 95119098552453) (lf 837768497676632116) (lf 95119098552453) (lf 95119098552453)) (node (lf 116561655931012) (lf 9371846801737359360040) (lf 116561655931012) (lf 116561655931012)) (node (lf 14967070927) (lf 1107974029354909722) (lf 14967070927) (lf 14967070927)) (node (lf 3440913) (lf 7231871355800711905300) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1207006483456327693) (lf 3539273) (lf 9003056027753991962650) (lf 1207006483456327693)) (node (lf 1450033) (lf 7379481334988652527632) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 1144013269855338548) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929839) (lf 1157562558757945448) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516339658901) (lf 3449251) (lf 7748542329347709157414) (lf 99516339658901)) (node (lf 3825639449) (lf 7379454319987958022172) (lf 3825639449) (lf 3825639449)) (node (lf 8117540287063797563540) (lf 9371927886321861476428) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1684415537923154006) (lf 1125976880844259340) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 103914386186389) (lf 89620667662364) (lf 9076843030437243453514) (lf 103914386186389)) (node (lf 12819325111) (lf 8043564129339985739806) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439131) (lf 738678859507204116) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084797) (lf 1098956382189010958) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 95668787273890) (lf 900822190994817082) (lf 95668787273890) (lf 95668787273890)) (node (lf 15638077641) (lf 9371783753541599313964) (lf 15638077641) (lf 15638077641)) (node (lf 663585) (lf 1098968476816801825) (lf 663585) (lf 663585)) (node (lf 3326235) (lf 8560172037099036901396) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7527046280383705464964) (lf 3293523) (lf 9076545771971115532324) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 8855391997673941401616) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 9371927874227233570870) (lf 14027448525) (lf 14027448525)) (node (lf 1144046262788374702) (lf 8559928838321111941132) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12215107736) (lf 3359103) (lf 1044942872669356082) (lf 12215107736)) (node (lf 8254890043) (lf 7822230220953321111580) (lf 8254890043) (lf 8254890043)) (node (lf 14967038163) (lf 1144031961553010774) (lf 14967038163) (lf 14967038163)) (node (lf 1117028513516011702) (lf 9002956940865608237068) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10551816850933027127310) (lf 918826693899681832) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 401441) (lf 9371783745845017919518) (lf 401441) (lf 401441)) (node (lf 9224362949183415074970) (lf 1157552657516003348) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204578889919) (lf 8560235084195285319694) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11879653541) (lf 954875282128011340) (lf 11879653541) (lf 11879653541)) (node (lf 113813212455051) (lf 9371765740242601426990) (lf 113813212455051) (lf 113813212455051)) (node (lf 9445732885817342951584) (lf 107762944606258) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260709) (lf 9224443974938138624020) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 319503) (lf 3195187) (lf 9076545766473557393434) (lf 319503)) (node (lf 11879686309) (lf 119857707188314) (lf 11879686309) (lf 11879686309)) (node (lf 14832738507) (lf 8043735274921919152174) (lf 14832738507) (lf 14832738507)) (node (lf 136355549880488) (lf 141304022384690) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 113810124955787) (lf 3260771) (lf 9002920925262728740900) (lf 113810124955787)) (node (lf 33538661720085) (lf 7822320290746845429784) (lf 33538661720085) (lf 33538661720085)) (node (lf 133055269994707) (lf 9150566947541339553850) (lf 133055269994707) (lf 133055269994707)) (node (lf 16577896691) (lf 8559982881516640485388) (lf 16577896691) (lf 16577896691))) (node (node (lf 1270046982769180699) (lf 89619862355984) (lf 1108016358136594482) (lf 1270046982769180699)) (node (lf 1548349) (lf 7822338307344378200092) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 141296639819788) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812360920) (lf 7453178238191565750286) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319065) (lf 837765199141748782) (lf 1319065) (lf 1319065)) (node (lf 46734412161093) (lf 7895990182247599030312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 909815645750247450) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 9076491719979493965844) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10403029131) (lf 3547567) (lf 9224254827052323602458) (lf 10403029131)) (node (lf 61026049777679) (lf 7600761199080276983824) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448523) (lf 1116988373421981742) (lf 14027448523) (lf 14027448523)) (node (lf 16846250187) (lf 1157559258209747018) (lf 16846250187) (lf 16846250187))) (node (node (lf 14026940559) (lf 3539313) (lf 945847186716246054) (lf 14026940559)) (node (lf 65424633258023) (lf 6198817663272125448220) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330785941) (lf 981894678251782216) (lf 121510330785941) (lf 121510330785941)) (node (lf 134706483601589) (lf 8560036924712169029644) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 981886983818403978) (lf 783715955829489692) (lf 9003083072441500418116) (lf 981886983818403978)) (node (lf 12684992669) (lf 1080949680798302236) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195859) (lf 78073983025166) (lf 67626341195859) (lf 67626341195859)) (node (lf 13946306040904549089338) (lf 747675606824828942) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 774711505958748292) (lf 954862087988478004) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1687752) (lf 954855488301465640) (lf 1687752) (lf 1687752)) (node (lf 17114587351) (lf 1125984577896005658) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 9002758786880050085908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 95117487743115) (lf 3293515) (lf 9076870025646728658970) (lf 95117487743115)) (node (lf 7583703087) (lf 7822230214356251344912) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 9371783759039157452854) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438324271) (lf 1157560360539963508) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117108525670533) (lf 3219847) (lf 9076707902657212792870) (lf 117108525670533)) (node (lf 8120639513) (lf 8043537106642709839900) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834291348) (lf 8855392031758801862734) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204444672243) (lf 8781532961585907662860) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 121506572181645) (lf 783715955963707422) (lf 9224444004624952574026) (lf 121506572181645)) (node (lf 12819292335) (lf 6863008537417445982238) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 747678910661312532) (lf 122610245066955) (lf 122610245066955)) (node (lf 14020102025499227422780) (lf 7748515294555805351950) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 26940786663461) (lf 963872585778118714) (lf 26940786663461) (lf 26940786663461)) (node (lf 1908937) (lf 1144008871808827436) (lf 1908937) (lf 1908937)) (node (lf 1827025) (lf 1157560355171254308) (lf 1827025) (lf 1827025)) (node (lf 3473693) (lf 7748542319452104507412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1171471) (lf 3359063) (lf 945846087204618276) (lf 1171471)) (node (lf 16174686353) (lf 1143993478646038544) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 1116992771468492854) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 9224011624975863758860) (lf 1974385) (lf 1974385))) (node (node (lf 14362787998) (lf 3506559) (lf 1126007667169984562) (lf 14362787998)) (node (lf 4228341787) (lf 9371765730346996776988) (lf 4228341787) (lf 4228341787)) (node (lf 16577650899) (lf 9372063002007264231514) (lf 16577650899) (lf 16577650899)) (node (lf 66528440393833) (lf 9003083041655174840332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613844549646) (lf 981877088682983464) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1564857) (lf 8855337962174994251806) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 1098959681596850196) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099734106334) (lf 9224317870850037137422) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8560118009301034123428) (lf 1144026466477916236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1053962173398221003) (lf 8855274920576303972398) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1990819) (lf 111059332055090) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 738675004639838234) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 10872766596) (lf 3195179) (lf 8781388854094412939290) (lf 10872766596)) (node (lf 163831125229612) (lf 963886879429279828) (lf 163831125229612) (lf 163831125229612)) (node (lf 1679437) (lf 7822320302841473335342) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 141302814277682) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3154370575) (lf 3318163) (lf 1125990074983792676) (lf 3154370575)) (node (lf 168229171806259) (lf 9371648634557661675544) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948497) (lf 900822188377571386) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991730552880) (lf 7231790286609372577804) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10330573028833030774804) (lf 783715955024183312) (lf 1107996566926999602) (lf 10330573028833030774804)) (node (lf 67623924949019) (lf 8043618171436002656284) (lf 67623924949019) (lf 67623924949019)) (node (lf 1777753) (lf 88521021857818) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 666610813532012558) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14966579343) (lf 783720904101576748) (lf 14966579343) (lf 14966579343)) (node (lf 1548465) (lf 9371873817837565493278) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 1157562553120800788) (lf 6241820701) (lf 6241820701)) (node (lf 1056895) (lf 9224443971639603740686) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13490266245) (lf 3391797) (lf 1044919782925025306) (lf 13490266245)) (node (lf 846773498580074636) (lf 139648916504700) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738501) (lf 8855401021365870575662) (lf 14832738501) (lf 14832738501)) (node (lf 8255299691) (lf 1157555959272161348) (lf 8255299691) (lf 8255299691))) (node (node (lf 927837190414786698) (lf 3309929) (lf 9002956954059747770404) (lf 927837190414786698)) (node (lf 134702859460757) (lf 9371864807339775852568) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135158341) (lf 9372026955618059157562) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 738667308058443788) (lf 16846315731) (lf 16846315731))) (node (node (lf 120407194837147) (lf 837759151089598488) (lf 8781560013969997512772) (lf 120407194837147)) (node (lf 4094074925) (lf 8043708243428550230044) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 1157555955514064908) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979499) (lf 9076491716680959082510) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 29140078370853) (lf 963865988708352046) (lf 29140078370853) (lf 29140078370853)) (node (lf 178126521466949) (lf 8043618178033072422952) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376054863) (lf 1157540563290570778) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 7453223277486374420500) (lf 3547567) (lf 3547567)))) (node (node (node (lf 909811796654784651) (lf 3293509) (lf 9076707896060143026202) (lf 909811796654784651)) (node (lf 131404458745999) (lf 8043492064049366286352) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 8043618184630142189620) (lf 131405666967695) (lf 131405666967695)) (node (lf 16108044492) (lf 1098993768604794962) (lf 16108044492) (lf 16108044492))) (node (node (lf 29139004497941) (lf 3162487) (lf 7453367402570055188518) (lf 29139004497941)) (node (lf 16577388711) (lf 7600770212876601507868) (lf 16577388711) (lf 16577388711)) (node (lf 119311307415701) (lf 9372062992111659581512) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706416484532) (lf 882782497342373900) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 33537051025421) (lf 918823944650850332) (lf 8560235117180634153034) (lf 33537051025421)) (node (lf 8523341883) (lf 8043537107742221467678) (lf 8523341883) (lf 8523341883)) (node (lf 67626072694859) (lf 1157552657113350158) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052310303654106) (lf 9002758783581515202574) (lf 1144052310303654106) (lf 1144052310303654106))) (node (node (lf 3154452519) (lf 98966986260532) (lf 3154452519) (lf 3154452519)) (node (lf 1477229061658452036) (lf 9150666016837537234984) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 778333) (lf 1157532867380150308) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 1044916484390141972) (lf 3424537) (lf 3424537)))) (node (node (node (lf 95118293082253) (lf 3490125) (lf 747687701452734500) (lf 95118293082253)) (node (lf 7583703081) (lf 7600959357463881646096) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 9371873831031705026614) (lf 5436465169) (lf 5436465169)) (node (lf 132507192090831) (lf 5682236762817187397644) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954862087519273109) (lf 3375485) (lf 9003056034351061729318) (lf 954862087519273109)) (node (lf 12416622761) (lf 774704906136551452) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856315822162) (lf 1144027563506499662) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905775308983) (lf 8560199054298754662412) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8117414157133615939732) (lf 981874339568369694) (lf 9076843034835289964626) (lf 8117414157133615939732)) (node (lf 17114325151) (lf 7600896314765679738910) (lf 17114325151) (lf 17114325151)) (node (lf 120410684874907) (lf 1157532866306408468) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243663423) (lf 9224254820455253835790) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 11342766245) (lf 1144016570873266234) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 7379517380278345973806) (lf 1663051) (lf 1663051)) (node (lf 2105565) (lf 1157532867514368038) (lf 2105565) (lf 2105565)) (node (lf 3440927) (lf 9224281845351552991252) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1613957) (lf 3326251) (lf 747682203894595610) (lf 1613957)) (node (lf 163834346553390) (lf 116559172304980) (lf 163834346553390) (lf 163834346553390)) (node (lf 12249052440094493409292) (lf 9371864819434403758126) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1621357445551554600) (lf 134148203626529) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 87420906365067) (lf 3473761) (lf 8781532974780047196196) (lf 87420906365067)) (node (lf 33538661834789) (lf 7895981166252251250712) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823237144659) (lf 9371864826031473524794) (lf 185823237144659) (lf 185823237144659)) (node (lf 16175194289) (lf 9002677717688710758412) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416393365) (lf 918823943845543952) (lf 1098993765584617522) (lf 12416393365)) (node (lf 138001528610971) (lf 9371783744745506291740) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401625) (lf 141303753916449) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955257345633878072) (lf 8781316789903305113614) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1318945) (lf 954857689941966892) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 9150566932148176764958) (lf 1515681) (lf 1515681)) (node (lf 14832853205) (lf 747682209196195866) (lf 14832853205) (lf 14832853205)) (node (lf 2105599) (lf 6125012668180596998164) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13490266265) (lf 3350935) (lf 1125984577425653786) (lf 13490266265)) (node (lf 7449485359) (lf 7895891089861657165840) (lf 7449485359) (lf 7449485359)) (node (lf 8117504253868195217548) (lf 8855419035764380090414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007723) (lf 1157560357318737988) (lf 1007723) (lf 1007723))) (node (node (lf 26939175854093) (lf 3309935) (lf 9224416962136467374116) (lf 26939175854093)) (node (lf 1098981675520925844) (lf 7896161310237346398232) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 102762974726248130400632852) (lf 7822347338732888768584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 9002749775282748817420) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102815008776331) (lf 981874339165716504) (lf 8560235113882099269700) (lf 102815008776331)) (node (lf 8389107757) (lf 8855392004271011168284) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 1157562552583929868) (lf 16711884953) (lf 16711884953)) (node (lf 68727732002875) (lf 7231862345302922264590) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 160532187643941) (lf 95668451377198) (lf 160532187643941) (lf 160532187643941)) (node (lf 116561924391109) (lf 7896107275837910876200) (lf 116561924391109) (lf 116561924391109)) (node (lf 6375989279) (lf 1157555956453589018) (lf 6375989279) (lf 6375989279)) (node (lf 3293453) (lf 9076536755975767752724) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42334217707533) (lf 3424585) (lf 9002956948562189631514) (lf 42334217707533)) (node (lf 1071961176731410574) (lf 756683910557270032) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491851) (lf 9150548929844295155764) (lf 131406606491851) (lf 131406606491851)) (node (lf 16107798700) (lf 1157555961688080488) (lf 16107798700) (lf 16107798700))) (node (node (lf 1243039678521868309) (lf 3309943) (lf 9002893904764476096550) (lf 1243039678521868309)) (node (lf 3825655833) (lf 711654511353249820) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206549) (lf 9150539935839179931724) (lf 134705007206549) (lf 134705007206549)) (node (lf 69827109511223) (lf 1071933684510507020) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280076) (lf 981874339434151964) (lf 9224317903835385970762) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 6862972508620426952734) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357895706) (lf 1157560353694859278) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1130536563082215610) (lf 945833992576712718) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 100617059377319) (lf 981884785264377910) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270277) (lf 1144006672785571880) (lf 14564270277) (lf 14564270277)) (node (lf 761937) (lf 1157552658589745188) (lf 761937) (lf 761937)) (node (lf 3244315) (lf 1125981278890770452) (lf 3244315) (lf 3244315)))) (node (node (node (lf 112711552966797) (lf 3195219) (lf 8560036937906308562980) (lf 112711552966797)) (node (lf 11879702673) (lf 9371846788543219826704) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 9371909859828724056118) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485263) (lf 7231763265011608305676) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14429708441) (lf 3473789) (lf 9224480013630762303526) (lf 14429708441)) (node (lf 16711622825) (lf 8043564128240474112028) (lf 16711622825) (lf 16711622825)) (node (lf 16577667287) (lf 1144030862041382996) (lf 16577667287) (lf 16577667287)) (node (lf 140204310192311) (lf 9224281840953506480140) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 34636696870927) (lf 810740302842593320) (lf 9224471042715391262824) (lf 34636696870927)) (node (lf 499761) (lf 8855274911780210950174) (lf 499761) (lf 499761)) (node (lf 8191345281055680184474) (lf 945844442366623764) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711701987074490430) (lf 9002920913168100835342) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12416524455) (lf 981894680869027912) (lf 12416524455) (lf 12416524455)) (node (lf 1486246157188956235) (lf 8855256906177794457646) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1777825) (lf 1157559255793827878) (lf 1777825) (lf 1777825)) (node (lf 3178789) (lf 9076743921558627172372) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 11074183301) (lf 3457327) (lf 8560036932408750424090) (lf 11074183301)) (node (lf 3020201997) (lf 117658683932758) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849541) (lf 9150512897748741242926) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789159081) (lf 141303753916466) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124972175) (lf 3162467) (lf 7748542328248197529636) (lf 113810124972175)) (node (lf 64324987412517) (lf 837753101896597528) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605092925651) (lf 9371873833230728282170) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175145137) (lf 693631311784656908) (lf 16175145137) (lf 16175145137))) (node (node (lf 50029859676187) (lf 981874338628845584) (lf 1099005860212703282) (lf 50029859676187)) (node (lf 1126004373065261210) (lf 8855337961075482624028) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901705) (lf 1157509776025010188) (lf 8120901705) (lf 8120901705)) (node (lf 136905641238745) (lf 6125012664882062114830) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270353) (lf 94568939749420) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 1144001175227432990) (lf 2105505) (lf 2105505)) (node (lf 14832803997) (lf 141297579343898) (lf 14832803997) (lf 14832803997)) (node (lf 3252619) (lf 7748326146669990330388) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109962438312068) (lf 3473729) (lf 8781532969282489057306) (lf 109962438312068)) (node (lf 4228243471) (lf 6420169578360718196752) (lf 4228243471) (lf 4228243471)) (node (lf 61029271330831) (lf 9150666020136072118318) (lf 61029271330831) (lf 61029271330831)) (node (lf 1925323) (lf 1071967769371164705) (lf 1925323) (lf 1925323))) (node (node (lf 10035389090458612408334) (lf 3457393) (lf 9224471005331995918372) (lf 10035389090458612408334)) (node (lf 1499191) (lf 1080947481775046680) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 954873080487510088) (lf 119311307530389) (lf 119311307530389)) (node (lf 1675405039931916340) (lf 7231871351402665394188) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 837756402579759242) (lf 734173611149213724) (lf 9224317900536851087428) (lf 837756402579759242)) (node (lf 12685107357) (lf 9150566931048665137180) (lf 12685107357) (lf 12685107357)) (node (lf 51133398278171) (lf 738678859104550926) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243499579) (lf 9002749776382260445198) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99517413499013) (lf 900818892459933748) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561924366468) (lf 9371864816135868874792) (lf 116561924366468) (lf 116561924366468)) (node (lf 17114587355) (lf 1157560354500165658) (lf 17114587355) (lf 17114587355)) (node (lf 3457297) (lf 7453232284685629177876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1207006484530069517) (lf 3162443) (lf 9076843004048964386842) (lf 1207006484530069517)) (node (lf 3288719405) (lf 7822203192758487072784) (lf 3288719405) (lf 3288719405)) (node (lf 14966972559) (lf 8043618185729653817398) (lf 14966972559) (lf 14966972559)) (node (lf 69826572574799) (lf 1157559260625666158) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108525703317) (lf 3473785) (lf 8560199068592405823526) (lf 117108525703317)) (node (lf 8120639541) (lf 7600815248872875294748) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406036) (lf 9372026965513663807564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1684415537923153974) (lf 7453367388276404027404) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 121506572230805) (lf 1144003926019784732) (lf 9224416983027188301898) (lf 121506572230805)) (node (lf 12819325103) (lf 6862999530218191224862) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139083) (lf 1157515274120101908) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619420) (lf 1107963581577969678) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 100066833784994) (lf 918836589504331834) (lf 100066833784994) (lf 100066833784994)) (node (lf 1712329) (lf 9371927868729675431980) (lf 1712329) (lf 1712329)) (node (lf 106390194915959185433296928) (lf 1098968479837356068) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375389) (lf 8781532965983954173972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7527046286980976582794) (lf 3342675) (lf 9224119724561060380708) (lf 7527046286980976582794)) (node (lf 16174686381) (lf 1080943083728535568) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 9150666024534118629430) (lf 14027448521) (lf 14027448521)) (node (lf 1080995317913600174) (lf 8781289767206029213708) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14362591384) (lf 3383707) (lf 1071964470836232242) (lf 14362591384)) (node (lf 67624059232283) (lf 8043591149838238384156) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967038163) (lf 1080983765658763354) (lf 14967038163) (lf 14967038163)) (node (lf 1144050661371592886) (lf 9076743917160580661260) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10551960966121102983182) (lf 927833893154439208) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1056817) (lf 7600959365160463040542) (lf 1056817) (lf 1056817)) (node (lf 9224371956382669815962) (lf 1157555956050935828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204578824415) (lf 8781596013080202592270) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12416524453) (lf 981896879892283468) (lf 12416524453) (lf 12416524453)) (node (lf 120410282221707) (lf 7600896323561772761134) (lf 120410282221707) (lf 120410282221707)) (node (lf 2900074) (lf 141300398063666) (lf 2900074) (lf 2900074)) (node (lf 3309861) (lf 9076897043945958047764) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 10268844165) (lf 3227955) (lf 9224119719063502241818) (lf 10268844165)) (node (lf 11879686285) (lf 1144034163059310682) (lf 11879686285) (lf 11879686285)) (node (lf 121509793849485) (lf 8855392014166615818286) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957033337000) (lf 1157536168062566468) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 113811198697611) (lf 3309923) (lf 9076707901557701165092) (lf 113811198697611)) (node (lf 64324987297813) (lf 7896107267041817853976) (lf 64324987297813) (lf 64324987297813)) (node (lf 133055538430163) (lf 981886981670387770) (lf 133055538430163) (lf 133055538430163)) (node (lf 16846332147) (lf 9002704739286475030540) (lf 16846332147) (lf 16846332147))) (node (node (lf 1270064576834273307) (lf 734172511369134104) (lf 1126030756914511922) (lf 1270064576834273307)) (node (lf 4094124085) (lf 8043699236229295472668) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 1157536164304470028) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812229816) (lf 7748326143371455447054) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319057) (lf 900815593925050414) (lf 1319057) (lf 1319057)) (node (lf 1459212463857270853) (lf 8855220874082240544808) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087639) (lf 1157536165243994138) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 9224065672569438814228) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624254603) (lf 3178821) (lf 7748542322750639390746) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 8043483056850111528976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967755) (lf 9372062977818008420398) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175161549) (lf 1157560357721391178) (lf 16175161549) (lf 16175161549))) (node (node (lf 11879456909) (lf 3178869) (lf 1071947978161668134) (lf 11879456909)) (node (lf 11437260579666835947558) (lf 6346391615862070296604) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 134704470319301) (lf 9371927884122838220872) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 8781397853597086302220) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 981886983952621706) (lf 810737553593761820) (lf 9076870048736472842308) (lf 981886983952621706)) (node (lf 1564735) (lf 9372026939125384740892) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 141296774037518) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578857179) (lf 7231871352502177021966) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 810740302977712260) (lf 963869287243235380) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1753288) (lf 8855401018067335692328) (lf 1753288) (lf 1753288)) (node (lf 14967038111) (lf 1157562553523453978) (lf 14967038111) (lf 14967038111)) (node (lf 3277077) (lf 9224119715764967358484) (lf 3277077) (lf 3277077)))) (node (node (node (lf 112709673787531) (lf 3342667) (lf 9224443978236673507354) (lf 112709673787531)) (node (lf 3288703017) (lf 9371765723749927010320) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 9371846809433940754486) (lf 1712209) (lf 1712209)) (node (lf 61030076637231) (lf 1157562559563251828) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117110136348821) (lf 3244411) (lf 9224281855247157641254) (lf 117110136348821)) (node (lf 12416639157) (lf 756690507627036700) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 981897976786665550) (lf 1761367) (lf 1761367)) (node (lf 136905775538391) (lf 9002893890470824935436) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 121508719730837) (lf 810737553727979550) (lf 9076897073632771997770) (lf 121508719730837)) (node (lf 12819292319) (lf 8043600158137004769310) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 1157516373631746068) (lf 138003676356819) (lf 138003676356819)) (node (lf 14020102025498824769596) (lf 8560172033800502018062) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 31338833174565) (lf 981886984287633466) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035269) (lf 7822230230848925761582) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105567) (lf 1125990077601628196) (lf 2105567) (lf 2105567)) (node (lf 3490077) (lf 8560199058696801173524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2080514063) (lf 3539287) (lf 1044925280483164196) (lf 2080514063)) (node (lf 32439284441139) (lf 5829873772398985314328) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948557) (lf 9372062982216054931510) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 5682263784414951669772) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 3539327) (lf 945866977925742642) (lf 1253401)) (node (lf 8254906427) (lf 7379535384781250838556) (lf 8254906427) (lf 8254906427)) (node (lf 16577716439) (lf 1144034160576266330) (lf 16577716439) (lf 16577716439)) (node (lf 66528440393817) (lf 9224443970540092112908) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10671579279) (lf 1080956280485314600) (lf 10671579279) (lf 10671579279)) (node (lf 1564849) (lf 7822338308443889827870) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 1157559254585868308) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099733975230) (lf 8781695092272004923406) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3959808045) (lf 963883580894396494) (lf 3959808045) (lf 3959808045)) (node (lf 981897982156300426) (lf 9150422825756193669166) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16242262178) (lf 141300800766002) (lf 16242262178) (lf 16242262178)) (node (lf 3424553) (lf 7231862351899992031258) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p38971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f4294ec78f13a637bc94e929f000e4a866f7878f072a0e0c0208d4d049208cc5fa529f87160e0c3cc8314a53b0034709878f07220e2c6ed82ad18860a540058d7ea51f1a9c947529b860a47b294cc041027d4a5e3c986330c8d4a56189813ea52705fc09c5291a32221c28dcc40b23714a3e3c787470ad21e62944c4fb0781202610588090f2e226c944528d8082001a945c29f03614a2631885f6a50f08448c152858f1e17042fa52838b2604ac0b4412f86b204bc0c652818c2a1c8a573d281064a0c84573528195c60cbc586527f8f1614342cf85d6a4fb0de4386927ba4ca20d293cd26302a149de1c185df031904a60948006a4eb175c91688f5111145d61c6837d22e949ce01e8006980b16d49378c04a4e30ea42ca842ea4df163c2c883b6a4db20cc1bc51838bee460c1054c0588ee0f3c2fa4b7789361274353857296a32ddc042808316a12dde5bb80811809497692e8378a4d71a7437952698d461bc2933c7a7112949963d088d2a4c7175c3ec88eb1115052e91e814aa4c3066c2cc806f02d1497e475887891231e9444885d690cf0cbc2c4821b081e20544498866a4bb20c447ac8f711e9496e1f9856ea4b342ac2a490a0a4af0a8c1bc882711d620ca92ac52b0e41494e43887cf91961f3a928c6350c99493e26882aca49b1864391524b8c6a192a924c273067206cc1134ddf9bbe37841cc52478d4617fa922c1b324870ce41565241867209cc1cc523f8c6a17fa91ec7df06f2357e3d288389ab7356c6af8398a4770d541885239915a202a91bc3ed246b46d4106523390b221c2918c88711c548ae198922a8edf1e1c2d4876e905b23dc416522f8c7217fa916c7870edd48ae3c4858d06f20544419922991d61f62913c78d0d0e48961bc88b7117220da911c8712343232c46f487d91ee21f2434c8f710d133fe8da83ee91330aa40e04739913217da39ac5f1072e0e5403580c28e4f1e3c393872f0e6a1ce467f472d8d4a4682393c78f0e4e32843968cac8e4f1ccc3938c9e996b1e442f685e70d5613742568cb4a44310c48de479d8f3a203a90fc79d10911e663cc86390f1e070c3c98395070619cc33a845904914876318921b87e248668da820e8ffb1e743fe521789f603f290ac00f000d484e00b8006a4231e4c3c7867290b3232c42c47998f1e0e2c1c186350f320c443a6520f907e236c40d520d87a60efa635ce451cae1e443c785ed0bce134c71384a7091e31ac3668c6ca41720240d687970fe548262538c64a3cf1e743fc51af8c56464a72ec407074d1e6690487990bce479c298863503861e443c785ed072a0e441c1824b235e1a7c35184d31c2e0b247018e0d1c2637dc11a84a71cba30943678c20a413179c2ef91e70ade18d4624c7931891481e3ca87ef03614816404879710e21242901d1d51009480625391ff892247f61d391fba34e21b28fcc8db0f7947de0a1811ea3eb03840034c638cc2196463151f389be124a8f8c6af0d5a47be14291eb092135164438874913b22742fb4c658bee124444ec89d10e722b44394799a3ce179c2ef856f0c6a47bc34f86a30e861e646d38e491c960af472281c307060e44164839518ca11341288d45047a0c0c5f24c659c960af40e1838307220b241de8c650dfa0f747214c658f261e443c78c7f18ee195c6324ddd87a2186a3ccc5e70bbe15bc29887930f32191c20383f3083238ac8c3849310da1e5441f83a30f370f0c1de47998bce177c2b785fd0f36070c1c1839105921e646ee4c7d846a082a3ccc53118fa1e6442291f10f26191c20384191c4e129c1d351f18a62070c1ca83830496397263ec791104221cc1418c7d092139763c8878f0c5608d42fb8bf517e22274366879910e6124a6eece591b6e18ac18191c68f370af46db83030f35328e00c800698931064323479b857a397472c85310f261e443c78c491bba124443988750f321e6c44e8823050a47c46558ca30ca617da8f8c7930f1e1abc2fb8cad0ca632926eec4a3094e38bc00d83b718970fdc0034c499cba1e441c8838b1bba0ab48e7829710463124625879b0d5a21d424851ef8c6a46be3c791aea3db124c14391eb90ea221c41151e983c206ba8f3c6350f1e1a9c8d7d1af0e91479615e91c78bee471c14351e3802a001a63ec6b10d6631f28f0c14301a5477e15e8286a3bb22742fb51db852e47668e791d78362206c8eac8db0fdd474e8e791d1a38e17da8e7c29705091eae46d87aaa39b460442c51cb8f22130c36051c98bee0a148e3c89d238b22b441051c3a30a08328e0c407236146fe3698c3ea37b46b41f851bba3660fc28dcc3ef236f46a41d151b5901a46ce443885ca36346b41f7517b802a465a5e6c62b22f52f1e3c987910f1e2f345e38659174146be1c58383062146b68c78858a3570fbc1d391a990ae469e46d883ea34b00ec05d80a6a34717c42ef84fb077e0f0407c80fd08ba02740128006a3431e443c784fd0de1467e3c9878f185e30d432b83f0a33b050c02c519b801217ec8cb51998012465e01d8006a32b202410651938bee460c1075191919620228c7c797231b226c2fb518b8bf2462627d84a0a30f137c1e0517ba2f646162fb918390124606465889a8ff723743fd517f846a45f6315820ea2f708d41075179846a393a8bbc395070645d60d18248a2e70e541c881cf03f9) (ReplayFast.packedGroup 6 0xb6c13385d5018a1ffc4e9870f11a2234c3cf87a111d222d434485cf08e61d7c52f833100d621e24e9c78f0f2231fc28684fb18dd1ffe2ea80c50f1e1e4463f8c8107220e2c35586af055e310a2eac78f0f2231fc4148ba505b612241508c810f0a497c90f89d30f1e1e4c63d82670f2231fc16d82a10f0a07943ff88010f421e8c45a87c90d1217542378473020e317c52f802b1525274e3c2878f19021e4463f82a1091220a45d282db24be31b440889d30a1a31bc24b85fea53b1e8c40081e4a4bf1ab428985850e1e12bc92f88d0a43f20a43c988110c8e101c324821105421e3c3c88c7f190231b49038d75098613047288e250d5e317662e83a6a40f1e443c9861c9a1717dc903889698bb21248f381b0918f1fdc423c887108d1fe63fc921f074d20a63c988110c921e3c3c88c7f1902274c1c8838b0706231c2ff86a7248a310c35792b925690a86408878f13a60a8441488c78d4217fa414c78f0f2231fc640879318f618145d28391102219249228c430d5e384c150860318be009c017882903ce37bc94e928f25723172414c78f0f2231fc6408c430d5e274c6ed82951afe038c0038061253d0a863c7879318f61e4463f860318be204415086490c8e20a421583ab0752231a633c8d511d9231e3c78c810f2231fc63686ad0f2631ec3018c5f0c0a2e94017924901d2342a414c78f0f2631ec3c88c7f0c06317c3028ba5190217b42f383910716134c4148c6d004e00bc0d986ad056a039495192608f9b1e9c3e6487982d62bf2414c78f0f2231fc6408c430d5e39243c98c7b0c06317c3028ba50bda179c2698e2b18da12a4013802f01d235fa150c78f0f2620444e986490c8e101c41482a10bfd0bee0d981fc85431e3c3c88c7f0f2631ec3018c5f0c0a2e942f6802f1526146c16e802d14be11cc13481970d5632043c285e7072e0e2c43c86bd09aa310c062832b020e1f143e3879f0f42209c47487b5106a0a843af875901720de42c6857f00920bec57e8c7518ba04b40b448798f1e1e4463f851b05ba1e4c63d8473032e1aac3028ba50c0632043c2839107161b2463681b30b0a0aac06281070f8a1f1c3e5879f0f421e9443c888d11b212cc25785d70e160e8c27186db107e236c46348298f261e3c63d879118fe180c1e98c5e90230e2c408839110521e442fc92ad05561b0a630c027000d2fd672a8e350a8e390a408c82907220e2c63388110d560aba5e8cd830dfa35d2408cc61034a18dc3c7879318f632043c2804904462f44131832f04362044409879f0f4622cc477875f0b9e1a148cd8bf498c3319c41486350c6e17e43c7879118fe1e4c63d8c810f0a17c42f38397071605ac57e858d06621d7c474879f1166342c36092c924e2193c63081b308d62e9413386050d11319e41485f90f1e1e4463f8c8118861b0c35792b71a1520a63c7879118fe32044e98785018a319c0d280172596310c0e086af06560b5c32182a318c220a42c487a111da1d7a965cc6725764adc31a86370f1e1e4463f879318f632042f8838b07060c4c62e92b90d5a31b496492710c9e06cc5d2861d0c0a4b1a964c78f07060e2c1898c5d0f2231fc3c98c7b18be186c30192c79c0e0c1472a52bb8bf24aae3c882a90d85319e06286350bf21e3c3c88c7f19021e141c5838325564aec62186c30d5e0cac16b8e5f18ce190c63085890ebe23b43d0882905420c1495ac31318b9319e3c7879118fe320495592bb18861abc2fc86c30c4a1e4c63d864f18ce101c2158e510c064ad2955c6370bf21e4c3c885f10bce0e541c582270c9e10bc95584d10d814aae955929ea57718dc31985f90f1e274c3c8801125761b049558e57232e2fd295dc0110c6a18dc3c78c810bce177c1c5838301be2bf495d83170ae6317463a92c582324b0e3988dbea5571e3c3c88c7f19020e441c592aaa583053495fc7d90f3e4af63e28106a5771e3c4e99272a56f4adc00880c50c6a01243c7879118fe1e4c63d8c8113a60e2c1c181a504462f440e08263065e086c40983130f4631743ee92b90d5a31b406d80df15262bf40ca858d02a14ae672f83051c254ade024878f0f2231fc3c98c7b19021e142f685e7255a06941118bd10c9e098c197821b0856204c26e87a318da23bc35685850ebd4ab63c7879118fe32041c8838b056a310c3578ddb1afe0a547094c6798ce012430080c50f1e1e4463f8c810f261e145e886490c9e0cbc2fc8625080e10ac30d83c3255a4ad436086c301b6037c5498afd032a0b7428d858d0e1e054491488d0a56b38ac959c3a3256317dc41f92af91b6225a956c78f0f2231fc640839107161aac955c6af055a310a633c78f0f2231fc64087930be2179c1ca838b044e192432785f90c6e186c21783a90d8231b4356929e97eb1e3c3c98c7b0be2177c1ca83830ca2093c22e8bf50cb6319a685c78f0716179c1cb816b15fa34a46bf81431a1636ca954c00b000d4a8608480f49a171e3c4e985e7072e0e2c685816b15fa4a84003800d253f34a43c7839507164a7c6ed52a19a521e3c4e985f1072e0e541c592a10082030c0eb8a5f03ce012c1138bd09a17044c3c78c811a161e1406292a315fa4a9e2c68331029a4a963ef87a511e21d7a951c00b0f1e32044e983950706001c09492a1008204ac62e8c7503b21cc41278e5f0c721d3294fc227042e)) (q (ReplayFast.packedGroup 6 0x163419892fca6231e641c8838b03ce0aaa935c7910f1e49aa987c791097e1a84360530d91aa1f1a95fcb3f0b1a031c95f92f0a6171e3c3c992df144631fa984c83506f14b7e1cb803b25bd1e663c9878f1446002400387930f1e0e5c1ca8383007600f43cc824924ee30ec5ca808114f2017c02e864e8f331e3c3c98d030bce177c1c58383007600f401f8d3b0f320c5c2b98d51260f329c981c73119f14c063c9878f072a0e0c03e8233049230ea93dd27b06f14bfe1d484dc8f531f1c46a87b481bf33b406f8c508f4b012400487930f1e288c6818785000e1ea493180c5167e064c2c6833125e21f7c3d288f10ebe1e3c3c98d030f22340435686af19da036c62847a9801201243c9878f14460e5c1c58383000e00ec01e803f24c649dc59f8b9525fe4c0c15080f119e616ac98087a8a60b08ec6f647a98f1e1e4c68183310b1a064c3c2838b0706053c3eb87df0f521e943f188f102f21d6c1a28725062e329a981c78f0f26340c198858d03261e142f385df06964c0c0a787d70fbe1ea43d287e311e205e43ad85a50e4a15cc67c53038f1e1e4c1c58383260304541888ca6905723dc41552ff8f1e1e4c68187911a020e441c586ab0d5e0abc62852638f26018c030864e9a6b064c08b85a524c6053a672c7930f1e17c42f38397072a0e2c21783f7008601141fa8cf9018605a493b8ce514f22cfc5ca8083022e34d297ec78511d21d7a97dc8d925f3224c3e55179a2f237aa97bce27046a379a97ac043000d4bce3198672a5e30cc40a84c6f8d5e31ba96bc7930f221b042fc8648976b1e4c3c78bb50c064b5a5dac7930f1e2ed466152ef8f261e4430d52ed8bae02d43d1888e91134b9c44452eb8bae4ba63e388d511191e8e3d187b6a5cf23dc3f141318262001a633cc6710f54b963198674a5ab042455d519b80320eda553c10725a20542464c8dd119106a60d487910f262a9c3604afd872e0f0407b809d024649da0d4c4c309462bf400587930be2177c1ca838b0706466c0d1864f1646191c94b86350c6e4b5410882890552036c11383c3000e00ec01e805d049e117401881d90782076c0d452e383ce06fa970c7910f1e1a7437886f30d86137c15b828925b3123c8f58282a5571e443c792d8a3371e4c55392ab25ba042407a8793072e2c8c3238cd50bf6466c8fa92df807a49da96ec7910f1e0e441c182c90d3a4b6628286f09b9b042407c4dc58f2217f436141a989be0adc6e68dc5035237da6e6d2d9035237846e58dcd25b7151c94d52d99c46366c71888c78a964a6a0d4c1a9118e0e9296bc609179506fe0d081bea5ab1e4c2f885df072a0e2c3278b230c8e4a5c31b82a90bf6089c1de8011232e11725dac60517694b4e3c880d701aa1b2257ec4d115f9493e1c8838b249e0aaa965c3e307654b1e46381aea39b1e9c3dd51958bee0bcc44d87978f2e465266cc7910bda179c36186c90d42135266bc51b020d323e3c9879103d21872626c2bd0541303e95883a6912f225c2fb4bb78a1a1c3a539c5f7239a0fb24fec7910f1e33643c98cd707160e0c3278a7313fa191c31a92490c3a2edc1898605258e323a4feca7325961e3c4fe879119b2336c6268b230d5e335494b81bf03ce395c3c783950706092c6f78235181d33563c992c90c9d334e1d18ccb918e06b2591c7930f221b0c553c5f90c8d29ce02487930c9e088c553878f19ae1e142f885df072a0e0c32392970c6a18dc66a8b2300ce29cc0cb826908e602e48cd87b9049e11743d28c0f199622ec32d8684954f1e443c78cd919b60e441c586ab0d5e1ab46268cd3056a031406f80db16462a9c0c9858d0662054428d82dd257d4b463ec88eb0f8933563c78cdb0f0a179c2ef838b0706064c2c683310ebe23c43d287df029e044c18b8573191e046466a52cf8f4622da966c05d000d4b2e3c9864f00120034964c3950716089a95ec7930f221874017861aa56f1e4c3c88e511bb64ad60fc8622a55b1e443c786f291af1c3c1e588d711722142951c2230c91487e009800698ff00240034c7b872a0e440fe8c75801a001a636c39b18bf031426e4c438f4e200a57ec79107220e2c36483b70032006c1554a938022001a52fc03f000d274e0228006902302e43da87a10f8e04122eac065000d0a86408878f0f2231fc3c985ed0bce191c2ea82a10a26145c28d8c6d18be2a4c1d4810909a90a862ea87931022191c3c7879118fe32043c285ed0bce177c4e980c505421aac35686af18da310c26980db01be10645498afd032a16341988a5f0f3e1f64474814d0eba044c2b78c750a962e962a68e3294bf1e3c3c88c7f05ba065495e42a185421e3c3c88c7f0f2631ec6408785174a297c57e4ba593a60314150878f0f2231fc3c28ba50e1e234446c879f0f4a23a43e5921f15264a7e0ca8106a4bf09a42398688a43f1e3c640878501ae03546368c430b0a31be195875e974b0b7416b8a9301aa310a4e9c5d50f26204432386490f1e179c1cb838b13a62e9457e806f02d52e96150878f0f2231fc3c98c7b19021e1452fc58d06621d7c43c88e906e20b6c16e879f174a2a4c4598689005e11bc62f49d38f1e1e4463f8c810bda179c35586ad09ae31b243cc3310b1a1c3c3af882991a21ffe47588e88bab1e4c40886470c920a843c7879118fe31ec64087850bce0e5c1c58829174a) (q (ReplayFast.packedGroup 6 0x294452c8605038a37aa151c38b0bce0e5c02280df02d617c41ca80410186001400087930f22177c1c1842f261e0a8c93887d90c92188c361869f077e15b4189813b01de00ca3ecc5f10bbe18cc22e83bc8c471af432185fe878f37ac72982bd1c0d0a8e2f385f1085e05de1e983b481bf1e442f885e7072a0e2c0d4842f09a21b2496b80af8552089a02ec7930f1e17c42f38397072a0e2c511805d015e2cfc0b581690016037c96981a9000e010467280c302530f4c01940df871601742f383970f1e1e4c0578b3f02d6002c06f81691446340c00381292506329c67c87311cbe05d631a874c81bf0e2c02e85e7072e1e3c3c980af167e05ac68187911a021ab435780de8263064c960412f844e1922070c2d106920de2059c7930c9d02be3c7879300ba0e541c580b3015e089c5ec40af8f1e1e4c681858d032602bc3cf87d9072202cc3c287911a0223a46378c5107160cc43af86ab056a031497886ad19da038402e8a230be20e5c1ca8211009629e4061812f000d02ce057879f11d21f643c787931a060cc42c687911a021e142f685e701661d7c3ae86ab0d5a33b409886470c6e05d41e984dc82eb1c943c787931a060cc42c681930bce177c1c58383018a05341898113194e15cc98141318f261e3c68187911a020cc4057879f11d216343c2875f0d5a33b4059800d00ba288c1d48ce5000d02ce057879f11d21e3c3c98d03066216343c88d010f0a02cc67686ad0ebd02ce057879f11d21e3c3c98d030b1a1e446808785016605d40988c6f18a105d6006805d0f261e3c51187911a0217c41cb8395176a188c6928143006a36ac94680c2826302bc3cf88e90f1e1e4c0d981e703f22f6409887930f1e288c0978c7a82631e3c3c9805d0be20e5c1ca80c314f2012c68c93011a2104be3c787931a060cc42c687850bce177c1c583830082010c324875d0c6a15cc18b9306816700340d280af0f3e209c3ec878f0f26340c198858d0326017451187911a0217c41cb839507160e0c978814d022604bc62880b314f2030c09881e703f231ec0478311154e2e52098c7930f2200dc5da862301b635d2059c7930f1e02b402580b317b104be35782d7054502ce00681b3006902be3c7879303261e4468087c5015e2ae428d82dd020902be468805d0f1e1e443c98d010f0a02cc679850d015e29e46898109005200ac5e5862305b634946ba870d028605da057c78f0f221e4c68080b319e602bc62883c7025e0b6c0988bca825f1e3c3c980af18a202cc67981091066064c3c787931a060cc43c288d10f22340428683c706f2222c1c8838b026204bc006884d056a1aac387412f815a1e3c3c98a23006a001c3c787910f2634042868d030b1a064c02e8785025e2e542d585d708da27f41e98ce4825f1e4c3c785df072e03b415083410692329c61d809b025d04c61cb878f0f221e4c680850d11161ecc681858d0326288c3c2802f0046330c23885d724fe02dc2d58cf900fa2e54098927681671e3c3c988331a060cc40c987911a021e1407780f1172a0a84168834b06f204243c78793015e31443f2819300ba1e4468085f1072e0e5405983c714f200a40618d130c4601f46ba8d25028605d21e3c05d0f261e3c1328261179649245ec40b38f261e3c015802f14f209945e540af8fca1f143c78793032601743c88d010be20e5c1ca87a5157202bc2e4850d19e603bc0788b9505420d2c0be807d018629e43c787930f22340405785171986143467987c50f4a2ae416b88331a060cc40c9878501de03c45ca82a106960de4132802f179502be3c787930f2234043e287a515720b5c68186af051223443d9819314461e1438783c7019a33b44268007015e344c53c9263016602e2931c05d0f261e3c236847113fa330c1d48ce4816701743c9878f072a0e2c1c1826504c2096c5e58bd9187600bc661822708e24b8c059807d0491344e014802b176902be1cb878f0f261e4468087c50f4a2ae41e382d71a061abc3c288d10e1620cc3f28331032601742f88395028605dc67980ef01e22e54150834b02ea0de403e80af1a2505de44587e50f1e1e4c681858d032601743c88d010f0a17c41cb83950da20a840768b950b56175c0bb807d0162344e0618a78878f1e3c3c887931a020b5c68186af0f0a234438787c50f4a2ae41448d13021235fc1e3884d804a008c5da43c78f221b24426878f0f26340466c839b24c60ea46618bb5005229e423883c6a4c71e3c3c989fd076601340158a789a2701740848d128f4b0b5c0c9851b018e040a02ec78f0f26340c3c88d0100921e9455c81950a360b7402e8c51257e1e3c3c980091446498c0034db7832a163406392f097a3045c9614aa7822a329a41acdab0dfa36da400cbd11afd1e663e488b9100101763cc878f0f262f2c00487a514460e441c5803100ba0aac96681bc8f430654553405d818a00243c7879326162e543c88d010f4a2ae416e851b032a288c681878507160e0c08180070f8e00f43d08311106a329c192834506f2099412f8a7900ba2f623ccc78f0f264c2c5ca87990f2234043d28ab905ba146c0ca8d030f0a0e4498880c525fa49145ec832f020603d43e381cf0f4230ec41a834f04ae0de297ed31103521aac06280090f1e1e443c98d010f4a2ae416e851b032a288c6818103000e1f14031879f167e) (ReplayFast.packedGroup 6 0x3da057c79100461e4c30d4023871602bc2f38397004605ac0b3803d0f1e289c63f40238f1e2d0c0c987911a0a017401182dd0a360e84301860519922f3c01680df14fa0124134847310210e863c787911a0a008c28d82dd13fa2d0a011c4e30f1e2d0c0c980af0d561e44682805d0f0a2aec011802b005e037c53e8bcf009209a4239860505b602e438387b909f6224c67a88d9176d008e057878f09c623a45a186ab0f22341402e8785199211bc30185170e0e1a8436084a300462f3c13382db0e1e234c46a88b50d11008e6ba878f1576315451380230052001c53e87e31b560e8401f92df0076034471a8b971a8e1ef431881170106236c42b83f08fc71e3c01e8d252492012c5ee47078f1e17b42f384d5106633ba271c78f1686064c05786ab0f22341402e878507364c3c1e98cc908de180c28b8d751c86235c1e5836b06e20b4416d82dd1096214c4278c81179e2aec47b889311aa00a43f188d90f6a29f407880ed0e0e02e467a8b970286138c0bc49fd83261aac3c2870f11b2224c3e5810491d31e3c05786ab0f22341402e878505120b5c66c86c9073623a446bc46f0c06145c46b48e999920ea459148339aea38942548e428f3f004452f40af815e018a3a6cc4b0ad902be3cf81a90f1e289c2f885e7015e1344217864325521e3c1cb85e70bbe0e2c1c1804307ee0114188818d02d232b43a68a51168502be3cf8791072a0e2c05786c88f3f06a4032801105471e3c513800680c706a406f80490d5620cc53d803f00c6017c3cf878f07160e0c1888cad14b20a8c070479f8d5601743c78ad115d22904131832f032e11cc4fe88e90f3e1ecc05c4ad1818a1aac3c28a9383260cc45534a7b94f62a4c06f4ab98bf21b0a553c58d254a4bc253dc5fb07f120ce062878f0f0a044c01e81531526289c4ab81b783264a9a06fc79101be06dc53d81a91066134400c86c10bfa001a53dc1b701be1e4c53d864e950f13ec07b4a7b90661e441c8838b109a001c1d6801b05561b22426c391071606841558dc48e97003c3a548338be2179c217863707f106de06f83950716089c0d081b7104f068490947ed91e21f7e44987de8fb31a742ff41b7800e06dc00d8cd88f2b1e5459d8b0f02362b423cac7d916ea045c650474b87a60eca1d0cd251b56050c6ba42a38f1e1a7c3a541d18d424622070c84d06120c0c70e40df8d561e3c2f3839707160e0c151816903a2010c06f80e10622296453787ed0f2a209c393809b14f60e2c1c1831114b229bc3c78a5119422dd44198117261e36ac1d087e4904f0e2c1c183110bce0e5c0b4805d0f261e3c1148679104e2a9c64b865b1a4e2a1c6d74aa78bce0e2c1cb816907060c4441387930f1e08a433c805d109a0464670865b1a4e2a1e0a18d76904f1e4c3c782290cf201745a18b2b16762c3c32d88268fdb0e2c1c1831100862964537807d0f1e027404f87270fda29ee5a18ad116762c3c3988a79823636fa537c78f02e929663c785e70bbe15cc2b786350d4e1d223f6c38b07060c443c787ed02ea29423f6c1930f1e1e146568ca116ea1634198875f0b4a0d3c08b88f302f61e9e3d387ec94a31e3c3ec884d9b7e0c146cb48338f1e32845ba81171b3e369c2a38dbe81c30744021807d0bce0e2c1cb82a302d2000435587930f221e3c2f885df07060fe42fc86c10c9e18d421792710ae60c5c98783bd077e024c04e809f0e4e20cc42680e11a3e345c69181ff0a923282426c78f17ba2d345eb8bd117a903860c9805d04ba1e443c78785006603c4150884d08e6012c05b8bdd17b61ee41988d5f01c1213602e87910f1e1e1453d8a7d14de0b44301851710f10fe63c9864883a30a8c3c981d1008e02cc1fc8648906701743c8878f0f0a2d045208b0f15a22b9c0cb847304d20d144268ae113fa23a43cf883311660de434482dd0c062a1c0178b1a93fb1e3c5a187850bce177c3af87590afe1c942b98b3a909b181416d883fa44a1a223f2c05d0f221e3c655860517551f6608c811517251e563c987910c3a0ef41e883a18be2179c21781a919aa06cc66c41d1854600143c9839507160e0c02382270c6e191c1fa9211049e07440f381d483a30a8c2f3838b072e05a41c183950622011c3c986370c8e0fdc3c7874d07ea4844127872725ba0a840e881c51bda08ec69d41d187160e5496e82a105460e0c188878f008e18dc3c9864707ee1d341fa9211049e179c1cb81690e4e101c62482110f22074436484a3077a0f0c1d041d18be20e541cb80c30f1e49240e88a508e4f1e3c3f28af087434bdc1d0883f0f2a20140e58df31b221c9c311c309041907461ca838307160a8c02386370f26191c1fa9211049e1e3c1fb822706221d3400282a9249207440ea92dc83a30a8402e826908e6065c2f3838b072e05a41ca83910706093c0e887d90c461f944268d910286356a426c78f038a08d45e28bcf1756209e3988e5a8fcb1e3c6208c35258a300a311c78f1a2234646978d1704660c2460142a3800a01743c987910f1e17c42f385df072e0e541c58383008a010406180df02d60a8c4fe846b1646193c9248647252e17e431a845d049e0c4c30e81d525ba0a843798623032e09a43ec804d1a32347415e8d2a8fb301743c8878f16822d0c5878ae116562bc416883250682181432d92268c4701743c8878f14f6)))) (q (q (ReplayFast.packedGroup 6 0x49dc3c78a51047610d446b8c1b1832304c3958a7895c333fc10748098c622022568c6610cb6017253dcdaf0a9a396a528cdaf0612396a520c1e71bd927f60288a3e91d3020c0428b5491af1e4c3c78b87170a19645a948af8856191a083c19301920b6408348898f1a099c303868890ab09d406148518c52198c1f691b3115d212e2db878290672fc48df8c28902311f42c885f48d0f1e343434803890a030a0b5c19b02d52006198875c8fc7003c96547cb8a3e16ec23b85f48f9318cc33d47c7873a11a420747bd8bae22240be47b983260c8c08c814c8207143c08147b7832e01342c581508547064c196804b02a109463c485850d661d7a059c6a10986127a013c2dd0a36175c97481028047008c004802700760a8a011c0b300461e3c1ca838b04a20034005822710222f746ed82171a5109462f385f101660944217802700860a8a3ccc6a30e91094602e878f19b611ac3c88d050f260e541c583830c9e089c32392970c6e1e6453e8251005a07e40f38cc90496180c8bc8c4084a302cc3c787911a0a01743c98bcf0c3a18141284799804e01f43c787911a0a01743c283970bce0e2c0cb8269016e1ee43db8893117222ec3e4925f0c0618146648bcf005e492455d8c5505ba146c08380c5018e05ac5a142519c6a38942058d24816702cc1f192ef01671e3c3c88d05144e017405982510c0618146648c61179d0946059878f144e1e64128801b000d1e66059878f144e328a059c02700fa1e3c3c88d0500ba0e5c2f3838b007601040b48b4303261e64301860519922f3c0168833005e29f455d847305ba146c05b87b711721f2408380c9018e235c6778c55075206cc05947bb94b229ba3ccce07004e1e3c1c5838300820c446d58303195919e63c987911bb90e8666583a485b7089c217864e804f0b6c1ee8026847b0044939402785b608f4011878f0f22341402e85ed0bce0e441c58027056a094462a8605179e0f4c01788e909ba2aec0658cee804f0b6c3c787911a0a01741d08605179e017411e83950722009c1e9878f005a29f406288330fc61e44682802f1576146c16e8785032e041c3e5889311761a1432881fd0046289c1c58383000e1e648b98679055a0ee457e80e28f33093c0ec43a1818a0b6c3c792d50f1e1e44682851b07a61f8c3c787911a0a0b74684805d0f0a041c41987cb112622ec34442db847a1e3c3c88d0500ba332423786030a2e0f2442888b90f924bbc6848251018a0b6c55d82dd020d0b6e3c7823d00ba1e446828cc90c064bbc0848251804639446e7878f07220e2c425423d874203140d2878f0f22341402e87bb106608f4016802b179e2aec30282db1002065428d8799020d08f63dd83d30fc620cc1d080c500461e3c3c88d0500ba1e141ca838314fa065c11e8605179e00bc0f38abb04a237bc16e851b020e35343e5889311761ef434242518f1e1eec3c88d0500ba08f43028bcf005e2aec0f38a7d032e0f4c3f18833074203143c2839507061c1438181070f961f1c44988d511761ed405b86850ca2094411d8c40847b1e3c53e81970f760f4c3f18833074203140d287911a0a01743c2823d0ca21a1c45b88bd117220f43e4880310022f3c0178abb05ba335a400c2db03c908f63dd83dd0742005c11e81e7021200c211ece4f1a8e1e3c1ca8383047a37aa3ddc3a1002e1e3c3c88d0500ba1e141ca8383199211bc30185170792214c44988bb0f76351c4008a7d006a09a40f386871bd61ef6328823d847a1ef2400c7bb0f1e33241d08017144e0e5c2f883950186234c42a880091a713ec1df4855802e0ed41d9805f00d647d40e0480180ba1e3c3c88d050c06008c2f685e71c4a134c677878f144e0e744698cda8f771e4c3c892b487430694011878f0f223414513805d072e17c41ca83a114fa030c00687bb1992180c95b89fd11a60eca3ddc0230f1e1e44682805d07a60f7401689fd179e181472843a180461e3c3c88d0500ba0e5c2f685e7071600341d0816b16861eec1e983dd09ba27f46778e511afe34a40668605009631545e781b317b91eee3c7805d08e61e4468287851992180c28b83c910a6224c45d925e874301742398269032e1e3c3c88d05009202e43dd883d10aa0e8466486030a2e0f221d0c0230f1e1e44682805d0bda179c1e983dd09ba33bc40089fd1ca218145e7802f074127f63c787911a0a008c2f685e709ba33bc1c8838b0d620abc62a48019afe359c40084a70e5a35c2474c0230f1e0e441c58d7f056a355c62a82971ac5235e011878f072e179c1c8838b018a05ac15a8b43018e3152469c05f000d22d606485870f411f8e011878f0f22341402e83970be217b42f383950ba2173c239846b14fa336c061802d005601ac0348049179e2aec5ee8b4305b60cb43d080c90fc5212e6ba82b5053e3152419c05d0f1e099c1348bcf005a29f2408c0230f1e1e4468285ed0bce0e441c582b509ba31543588cee8fc7031426e8cee8f7b094462046798f1e339c02e8c410cb61e3c6738793188219e40428d488e0f22ec271c8930f7102be13484730169008e01186010d561e3c3c88d050f261e14057870715760b7428d870f11a6235445a84e30c0201743c7878524be29f2383d2bd0045138e016861c87431e3c55d8a27072e17b42f3838b24e6059c5a180c919de135427d800725be) (ReplayFast.packedGroup 6 0x478e1e983bca3970adc0ed81d6a37f1bf435b51a9833a066407b4ccb999617da8cfc1e703ad463e4118282a303128c2475179a31a47748c891c519e537be0f381bc9bb715248d84dc5861a37126e7c2990505371618783989b5f1adc447881a885310a41db4dab83ce07526cfc2890509335666a83bc9b2f0adc0ec4d91a31a46441058229112e47540ea81db035935d646e83f11acf137c66d4d638a920ef41df843109be0fc491988dc9abf48cc6494d5b83b607526abcd450fed353e12281d49a9b11641de4d47852a344269fc4ab05324b6269ac2b71a5f07640eb822903b63472695c54911ba0c0c43891ed1a534644692c2b7041e08a40ec4d238786347e21883bc9a3b482c1054d198d3e1d3a661c4a91985345e3fb880d1a01344e14b8d11a3ae0a0a681d1b707d934060d68cff841633e60ed8cf78452075267ac03d23c533ce1818cef850a08341448211038133b637e873911921b62673c63919693396253848e99c304240724cdf8daa182c3b0867d0ce5336e21883c099af1bf425586b691ef068447b4cd588620fb2665cd45091d332691983ee998747f42474cb5834231be34f85fe97a30fb48d4839e954f152418183f1050e209442f48f7802649ca475c54907e123762a4849291b71a14967888a8e9b16443a648d5832649e20a5c1930295232e314919e804f065401348c183262a9a43cc78910f122fe2c08d349173031465a48b58a2a22d2456c193245522960228bd0820f14540834103832a040a3e3c5830f8d20063c4880091471e2c637489383264bc2443c791250122161739240907b1e44926470f8f161c3a386c78b0e191c263c58708829f064c0a7414d832605320a8c19302a11dae3c3876a8edb1e1c3b6470b8f161c2a3acc7890eb102e60cb80b8816b065c05a46838f1a1a0a344c78d0d1104060ca8100820b0654082475b8f121d6a3afc7890ebd1d5e3c487568ebb1e243ae46858f1a1a1240cc83d10311f8641e87e090a7224c442482f9126214a3f5c8930fd5209641788248fab20bc3ea47c3905e1f0a3e9c8870fa51f0644387c08f5f221c3d7486b917221aa432c8b910c9205e45c8816902722e4409487b91aa21ea427c8d5109d220e475888290c323ac430488191ee220244fc8ad11811f4645687d08f7f22b43df47ad91961eb244ac8dd1149223e46d88be911b236c45145f7913e17da2ebc8950bad222e44785d6911322342eb48399116175a1bcc83906f120de41b837882f306440bc417b832205ea05bc197016d05f60c8817c88df11bc444484b8f1e212a65dc79124a921560cf88549007067c4014ca780360ed2128c32b04a1226600b8898815f065c05747b98b021ee2651c78d24bd325e23e9270992b0b9c92241678336059a061c19f018505960cd816482c7066c0b14169833605a234dc7930d35324e31883ee83ab068c0ea4c818d42472a624c63718911c8e3c8872283af068c0eb41d9834607620e9c1a303a51e0e3c787828e431e44390471f8f221c7a38ec7910e3906f60d081bc837306840dc41bb834206ea0e0c1a1038106360cc818c8f031e3c3c0477f8f1e1dfa3bec78f0ef931fe19e926098f7066493b4c73850e2084106483b86f2175c933883a906320c41bc4c5b86f220f441d4c55850e083c410d239104131460bf80a4967700ec05d807491bf11641e0489b8416071c0d648758bee471c44f889b110e232c43a88df1676124a5a6c0411699312e2a388ab87e248cc24942538bee4604455424d849a0dfc1294c3b8c4e2d4a45bc4730bae223c45c88b724bd30b63f781ac90bb1cf4918885c9637189c3168e3a8f331e3c3cc4af195e22c8c3c78b1a9853383415e8e58984f05fc94c4c1b801249ca0d5c2970355305e3c88cc50e5232ea60ac6fd0db12f462b38404979f1ab461248cd915a2332470c8ad11c1036600380d901ed2e6e3c987911736305c3028c14974303845d54b998f222f3c5e88ba10c062e6260cc23326091fbe2fb92af0fdd2e9660c8ba51b4d30662a585471b3d2f163c8878f00ba33f43028bc497972f2c6a84b2b96562c8c1508b2b0e5631ca609c79300ba33dc3958c9a9817232c4554be58c4e1d8c5f24bff8a9a46f25f6c62d0a9a0fc25f2c73d231e237a5eec54b11392f3e3c98791179d2f6e10b820c97b308a48c94bd78e7a488c2494bd58c0630325cec7930f222e725e8c6050c0e302a5e7cc37173e18246044bcb87060e441648d491a76353c69f876318992ede0bf80fc973b30a45ce8605184d2ed656887930f1e324c32c8c9691cb0adc8e3480f901e1cf441788e497571e4c3c8878f17ee300c5ff8bfd17ca1b3c32b8e58913b22742494b958c5e464a5c3c02d01492e16395872924352d4e3b1866490671e443c7883316a61b3c3668bec96a71e3c3c8883305421b446164b4d82fe02aa5a1c2110c9122a646e88a896830e441c182c9078e0a8259fc887080e21741f648a1914217da59dc6d30e792cae1508c570e52316a591c7370e62008a58dcaf119c21cac66f4afda50e1922578c78f1922325c3948c9495d318c45394a798c6248da46bc78f004630d43988c02872f0e5403e8383049e0f9c2f385df07160c5c2b988d7072e2fdc648823b14f50e5e1f385e70bbe15cc1cb807d24ee10d453d8b6d011a2fea46bc3e70bce177c2b9839700fa)) (q (ReplayFast.packedGroup 6 0x194c4528bf68ca7194c2538e030606369a5e5c7930f1e309460f86571821194e70983031b6506d68f88d830f2617e43238bfd078e19242fe92e5272606d49038652974314141e048a58f261e3c5e58c028ca717f42fc86a903ce0e0c1c882c90ca60e2c1c18313114a2e829c9c38b070647c41898d830f2617e43238bfd0bfa4b941c881d527260b240068007008a0fd45d053958a0a0efa9c9c5fd001a481e2828653078147c63c985f90c8e2ff421092c90c91392e37684fb0d51360e5fe87930bf2191c2108d831b0e19241ca838b1c9646960f382269c9734ec5204d8780861134053802d805a0ef26c1c1d50f2617e43238bfd084219241ca838b044e29042fe8d3b18eb010c63a4cd983b21e4c3c88395072207f463dc3dd0c3531ae3578bde9893392c3b18e4c97fb0e6c3c985f90c92191c2fe85f10bce17525e5c65717f92ed63148a72878f0e6c3c985f90c92191c2fe85f10bce0f1c2eac42f00da17521e3c69d0d421a7c52087930bf2191c21083c71c96312472643c78f2617e432384210c920e541c583c7044d1d361c8838b055633621e3c7930bf2191c210869d0d421a7c5208649080e17f497285df078e36ac96e80df176a0f0426f8cc3001a2f2c3a68109080a03d4022804318f52f2e6c387631b052ed61cd8dab25ba0e2c1c183130bda179c1fa844d179630645da8b99077220cc6e68e631c2e360c26a830509522fe25dac1b5000d194e1fa8006878f08441e38653191e037c72a87631ca5194e3c992dd05422ed45f7865323052ed615087931832318c2268bca9757194c2fb43c787160e0c18982b703b20f1c90381b5000e01141fa80e1176a2eaa624c76301bd290697287930bf2191c32491a51c76312471391f11482070c7068211080e0e441c193971cb20b246358e450d4e396c6f6c3050c5e4792635ce270f2231ac25184a70952395c6bb86c905520a249ca4c6b8912389c1d39393108a396c439869f18d529066f68a4103a94e5e39686a30d3a391472d8e57094e4e4a520ce0d0422101c3c88a411cae1a7c3508e5b1c8a4e4c25186c9051206cc9cacd111ba54e4e1d38849108a2094439828716461242520c2111a2629046e95391a40e393a8f8d2e5056e0764614cded056e1e443c78c290a0a1bda618c7910f1e30d46188c330e5647c29bdc8bb25f204128d2d1a525ca17c41f385df08ba4dec1de51a587ce469421887930bf2191c2038ae8a6f71e4c2fc8647080e4b941e183d31c4e4dec1d1538f8e722254308538d83b20754016938b81e602a28d2c3bd0f2617e432383d30be2179c8d2842e9abf151c6af4d3b847608d469d53898422082a9c3c235230522be3c985fb115e04ba9c2c2171b214e0e203864e91f74b3c47d412f8f260e541c581a10bf604ba9c0c72923794dfe3c9863515f930de56887930f221e3c61b8657187d4df631a8cb4a6f718c49584ab98f261e440d681af04220a2455c864885b71e4c2f885e7072a0e2c16d537983c2076c0ea8deca6ef18dc01f8421080121ae43588faa6eb085c6165373860a31ca972c7930f1e4b929b8c63708011d9e1348473066216340c988f111761d743af86850d121c143b38378a6df19c43c1536d85ca1c829b5c197111622243d1930d016e0dc494f53698002030c13c8036a6cf05940b4833b01d14d962cb833702d14d8e2c78572a6c3006c1d94d4386c606326a0cd411a8617d29afc6a70ad2127a9aec35d26b70b8c16453598df61b629abc2291b2d4d2611481ff26914d56181925ea6a70f0c1df53519d2a00ec78b534f8ffe49b29a6c2b725494d2e15b81d6a69323940ec53478ad24ada907c569241d4d162e1818ca6871164944534186660c4299fc33904d60e626d1cda71b460e6299ec6fd0c214cee0fc9339801a06f299bc2bd03994cd615e8282a42346349319210a667129c7de533189a60392997c1bf037a0a2410882831042082a996c289037d4cae08480e8a6530844106532788624692992c47907794c8e0f481d49aeb15248c685f710b235146ba521190b24842990c80d104633ca98fc4df091d4c760fc83dd0c3d4c6e24793198786137c1df5281a502217a98bc4df0db54c561f192709a3f347c1f8530789f64a241df8477260d4c4e20383eea623211c1d3530b8452083a983c3bf256e0f6495e520f89f64ada03dd20f074d01de03d800100ed4c16353849f093a13ac95e530386ba093a980c74f0e920d8442552fd801200da978c2e50e3d4ba63cb87f2a5c70adc36b52df90420a1296ac30323bd4b4e298840719254b361e988d2a59710c494452c5897a127a66fc6fd19bd33561e18cd4a587031c94f52c183f61c7a95fc00f076d0ec600783b0a57b154c2af85f4897f12fc24e52b78d4e128295accf718a9348e247887110da21648d383ed1a460e7a6afcd5f09254abe31c8c6ea54f07c416081d6a54b0a24141529987e24a5e9198490a52307cc0ea52838272066c0ac85f4a5031e741054177801e05da93fc2dd107549e61e683bca4ef08ec1055271801e0ed2933c4070fc5498e203874aa4c34a44105525f857a315292ac3dd077949363f58378a48b0f741df524190d6222a91cc3d1077d48de30f861b05de48c6290871ea4570424913c00b006d489614b8282a4470b8c07b52138466082a8c0d181194d48461f691f58862) (q (ReplayFast.packedGroup 6 0x1c1615b87011bfe1c0e18291c68e0306d4956878f0f221bc426f82b70e5a4b943c987011c8a380c1828c5518e60a1c568821110462cfc32747018a8e4a6c706849310e221641f88ad1119519e60da88af0bfe18d41c583830626189433c87910f1e38d47038e550e02394c39692ad0de2390c15b84df25b51c0633c8e071caa0c1471a92e51c9e1e3c3b186ff98061bb656886d48cff18d43128ad1046a19fa340d3190c2119fe6f986d51bd1194e97281b5115e17fc31a86251c76396c8fa86d488d7151c24944338a8e227202ec1b5115e17fc31a86250cf211ac02e8e3f0ca6390202ec1b5115e17fc31a862500ba398c37e8c3724c629ca02ec7930ca6343c450879d0daa2b4461b8433041e1c1438182ff00ba1cac32b8c3880bb1e1402e80230d0219fc3a9875510751b562fb91b311421e743c98a7307e2101c59193290c9d194e37e87630bab1b5c46691dc88d71e146848e351ca639543b191dd00ba008c46687530eaa1b5c36d87010dfe137c66d918d181617dc8d98a7307e230ec2358541047208bc41d42a1a36646441f88b23041906d63c985f90c8e06d432482a103aa0e2c215839523490f1e8e88282836b1e4c2fc86490c8e17f42f885e70baa0a840ea83c7036a29042f885ed0bce177c6c3823b1a810a861e381b525ca4bdc3c985f90c8e106452083c715a2101c97282a10d4619743298a731bd119763148b1b1c81194e5208235078d0a863c985f90c8e19e420c865314820f1c56884070f220e441c182c90542196432e86ed0daa37fc6f48e35057a1bf463b46d594821e4c2fc8647080e0f1c32984190cf20a84568865d14e50a861c8838305922b4402e8b410542195436a86ed94e638fa36ac6fd0bee477439c91b3119a225436a84df077e0f0c30881c507da37a2329c1b51482194c37687430d3a1d9c39a8e2e8e87194c37692dd0d3a1a8434f83c714821e4c2fc864725ca106421580df0bce177c2b68c4910661d0c3b182351be120ce32c83510f2617c42ef8c7918c631c422e85a30afe1ca403e87571c82239c2a492e71b7e05ec0bf8b608ddb29041e38ad1036a076415b86ed0d421a7c3c985f90c92191c2fe87671c6237dc71180df0c4e108403692731c3e2a9c6cd46ed8d3a1a8434f83c714821e4c2fc86490422191c2fe92e5083210ac06f865d18920f4c2f885df24e20ef41df84a3075a117426f928d091e03843cb88708ca71e4c2fc8647036a38ac20c8e3d14820f1c568840717690f1e3c985f90c92191c3c8878f078e0754376867908562eac02e8023187e037c3298e5110662f525d5c7930bf21bb45208649042217f45d58c6f0d3a0f4c9878c49077e49c426f84a3091e18ac9304bab8f2617e432386ed085610641e381d503b219242fe92e50be217b42f385df0716325441983bd077e49c422e80f1092e135c1d6928d02d2038a419c3d30dd91c9e3938c6b18411c9e35688328ddb0f1c0ec82b703aa06d452087930bf2192410886470f2217b42f387270ece38ac3768e2f0ec62eac7188c3d0d4e134c64a8c2110671acc5f046ed9c5617b42f3872d0d461bb471184d31c6237dc1e0883307e630c43948c2b0916308a5d5c7671c561bf47128c8f1bee344c6e347678d3e1a7471887631c5d1c9e1e381d5036a1e4c2fc86490c8e17f43c8878f0bce177c1c58383004630fc3298e2b0d3e1a8406f842100da01bc93983130ada1c9a329c6ab0d5e32545f143c7836a1e4c2fc86470f221e3c2f685e7078e008c61f865317561cb434e87670f1e179c2ef84190cf215b461a8bf510a71e443c78c3f10a601725d5c7910f1e0f1c61f805d036a2eac717867910a6394a5d5c7910f1e0f1c61f805d036a1cd433c8b4110a7180c1e98c0c8ecf38ac2698bce8e6b379c1c88383059231346fb4653878e06d41c883830d461cd41648de71bee313471743c7836a29043c987910bda179c1c883830ca61a7c35386a305921cd46f38df71c5e134c71582bd078e2fc43568bf28e6b1e4c2fc86470cf21064351869f1482101c32487351c7a18a49bf473587220e0c16487671be237ac39a8de88ecf08443c887671bfe38fc71a82bd0dfa2fc23b3c62923051cd631486fd186e29ca329c1b50be217b42f385df07220e0c32992dd1c960b2439683c1077e1cd43b38de71bee38ac419844d003a3502419ce230bce177c70f856d0a8e30c23b3c7930bf2191c2fe92e50be2179c2ef838b070610641d5845d0ada4a3418a8ba517f61cac619473587a638c2329c1b514821e4c3c8883309be141427d876717e22fbc5f986570e6a2fa471883b90cf2194c5f34833836a1e443c788330dee0efc1e98e2e8ecf06d452087930bf2191c2f385df09be141427d8c490e861d8c39a8e2f083238fc2b6854718651d0e6f98e63057a387239aca41189206d43c985f90c8e179c2ef87630e5238bc20c856d092630bc6a28baa8ca7180c72a43c798d219645f541b5878e0e6c3c985f90c92191c3c8878f0f0a17b42f3838b07062ff41f384211b0647c40da87250d4e134c32983f307ea11340ba87350622044c413816b0e86309460f8c2118462bb460e8a570b021d9c2d188530a9d1d0e3a18e49095235fa3a1c4a7095a35c2329c1b50d4e360c5fe83c7148217e41c583830ca60c443a180450809194e2f3839b0bda134c5e58a6f0ad6) (ReplayFast.packedGroup 6 0xec020809b05b60c5c2b9816903ce181406f48d7804619e445c8007073e1e4c32480650c8d20d601187930f1e0e541c1824b049218cc41a48b98f261e3c1ca83830bf6068c8bb824b106b11643394679825e19e23f2c7e516462f12302c7930f2220d45918729194a32a43028ba8906b304c41a860517861cac5d348358f22209e67d872b1939037e06f88270f1e04ec3ca88351b65094e1298c3a904f1e443c78cfd164632aa36ac3950706075c12541358c5e0ef421886d50269125e3c992a2873f04bc3c985f10bce10bc3234135892e0e7c392812f0f221e3c2f385df1c3e38fc37e89f1198a331c45c872b182e35b46428573026a08f441382da892f0e7c3928793077e235c31984970c91235e097839f077a10c431787910f1e1b5471f8e3b0dfa1d8c663449791ae10ac45786ab072a0e2c32182270bfe329c24b86a891af1e4c1ca838b0c9e4d841d98015044d0e7e097839f119638f21cfc8d7261e0e7a46bc725025e179c2ef838b070615b446b831311f5235e392838b07060c4c591878f11ad23ee3c78c83197e1cac65e48d799121ca464348cb8c5e17dc45091b30f3a232a1cfc62f025e008c11488970bee22848d391b30f3a232c70f8e3d27121e4c32792d7080e128c1cf48cb8c5e008c11487930416083c1088b232626193a452c8fb0d09227631385f690a718ac105412f804618dc09783950706214c0d08c75049d214e3c986370c92191c21092c8906711349bb412f8f261e3c097480f87864e523c2d2870c9d1d9e407820e836b0e541c58cb5044d04be22586728047008c31b81b50f2617fc3238421025d1d0e2538cca8e6b4c641d24727894e1232150c40b198501762058a7280471e3c0da80230c6a1d243a385e70bbe1d0c2b7813300ba1c9c16d803d0e6a0a8497287930be2002493986470c9201ac051845d1a76268c3a9c9b10cae26aa3a1c7350f1e008c31a81b50e8e14c4150862b251e37a4382918c8e6b1e3c0118635036a1d2402e872705b60e2c0d181d9001249cc91d40238f261e4463d87270046378415081b50f261e443c783950722395439a8df303fa08d40f08b99173e2f1c5d1865717360ee43788b9d0d9a398a39ac05d0e4e008c7188de11c820a8431581d503b61e4c2fb88971b22211c8ea8211035e2ae43278e5f080e29cc1d386b1186d1c9e6d58023054206d40d085ff0c6a18ac02e8727232239043c985f10bce37cc11a820b0422193c203842f003a29cc9938d508e4f0a84315918c8e0b1e4c8c8885907e2324c568867e8543008c0da92e50f1e38ec72d86350e921d1c17985310542374c37fc1a10bfd0a863188743054208441cbd20b04190a863c991c10c9d008e02e92e50f262c6c0118e3b1c4e0e5c21886ff0e0a374c39387430542084439a8d77047a1d362fd8648854306b43fb82a10fe51d0e97281db26f24e4239ac7930c9e101c1f68857234e0e9c25184ad25ae395a393d2e500460e5c2188e3b16361c943c7838b0706294453d831714b232849c08c9e8e0b17c497285df072e117437f803b0e03068490f46ff8be24b941cb843100ba008c7138e3b0f26179c693842f0816193c1088a79060a38321cbc05d0dfe07541cb81e705b50e5e9728725004638ec3808d49072e1bfc1e085e70bbe1c14944856c8e0b00f40ec872507160e0c07992948e031bfc1e0938d07791bfe01192e50dfe30646a487250bce177c3808b4d0ae51c0601192e51c762c6c972872507220e2c1c1831318521c041648b2a8dff008c9728e3b16361bfc3c985f7114246cc3ce8c930cff19fc10546ff9646464a376c72d0ad919fe10893828cf3002400682da8ca71ffc41c45ed99461c1c05741a98946038695883a480471c941c5838306264b9458d81b50bce177c01180e10e5a4ab42b6870481c34b9458d8e171c7e0c14376875280c746ec40640238e4a0e2c1c1831300ba4b943c785f10bbe0e44365876300c6194c0d482db055a17b401191a3251213ec4f3845d176e03822f6c5f10bbe0e441c182c903460754011928909f611741df803b18c1008e011872507160e0c18987910f1e17c42f685e70bbe134c2b6872715a22bc422e8c270cf106a63658391070606a46d582c88cf303845d28ca0835306d40d085ff0e4a0e2c1c183130ec64b942f385df03b2468c2b6867f11ad018e0da87910d821bfc06f8063034219e42ff4063a5ba037c0da87910d861b043a68cd9002206a403180db00d600c237fc791036a1b040d185ff01be19e43a681a90c86018a33cc5ed0bce23dc95d8a5903a21352329c7630e4a0e2c1c1831325ca2c6c3c78e3d25721bfa02ec391070622bc39a86cb0e8619e415b82c903aa194c3b1805d0f0a1d9c7094785836a1e4c3c886c10d86037c92781b30856193a3b3c1b50bfe189438146798e861cd433c81b5115e17fc31a838b07060c4c97287910bce177c0ec87671852383459583050ada316498786fd1cad1d9e39a87430cf206d445785ff0ec619fc4294743836a22bc2ff86350c4a1d0a02ec7350d9601723a1d2111c811cd60da88af0bfe18d439a92ab1cc51cd60da88af0bfe18d41c583830626189497287351cb2385c71f83050e860adc0ec8df1046a1d4e45286d48e871cd470b8305036a22bc2ff8625238d1cd60da88af0bfe18d431285e70bbe1cb42b681b5255a))))) (q (q (q (ReplayFast.packedGroup 6 0x10649b84b498a3e14b407c415b82b600440714b41a5a24a7a058c7eb112202c40bd4b3f8a5e1c8a59dc6a7093d2cae3458676964716442ca849e96371a2c325402380464cfa57ec023260d2bc6011928295c3008c9824ad180464af255fc0231b89204601188108f97008c3e54885804630122fac02311090e6601185f48637008c1cc4319860a0c247c842b386320dec18d42b185660e141584ab989463192382c705172129ee08b8b0c94f30c145ca4a6f9802300c3948bfa94b30c148e44a51a58e0e92520c44d080923ee29891f291cb02ec03848cb8956319245cc3530ed922be14c83c6909b0adc26f8d3e906b2c7c5c08115191920262b48138900b2afc5a5811916911eee24a856e8f3302ec0194793912a232430891cb0db1179e8c688590bcd1e4626f922107811e3e184820e8f0b0104628472d8a0a0b22382cc9f022a2ce237bc30518a91bb618291928dab1534184921c8cf3002459d465d8a9212422f8c4a70749179e96583f08bbf471414143eba35a0faa0a9c01102a603aa1cfc23b23250e563948b748717128c1d243838f3a083a16dc6cb0ed5082614b83c6837700346f7412fa5ce05e206fc88f112d008e09781bb041238d406f83c30f261e3c2f885e70cba390431a82db1c7e0e0c3a487bb02ea17f434f86a70a62191c3248e3d1bfe38cc2ef86fd092621bc43688c9111e305460d8023085e09fc93884a30d6d0e0e179812f0412197472086350f260e2c1c18311073e17f435386470c92008e2ef8211041204bc71980df0786008c11485f10bce0e541c582071836203421782271a8a46022efd31901bd0e7e104812f0cba390431a839f115e17fa1cfc209025e1974720863500460e7c45c8c1a85b70824097865d1c8218d43cc85df05b51976317918d232204bc104862f004608a46ff864f860a083a104c20908621972302d21907d908263cd80de8377037c1e192ee81bf1e4c3c881bb1bba037a101c29f035d037e104843101be080a1c8c217251508268f181bb81be008c1ca8383037622e4104843114b2093c33c9197025e38d4318802304521e4c2f885e7085e1e12104c0df0376080e097865d1c6906ee1018407106a323c3c987910c3a076c09781bb0c4a1924108820919a618c46e542098c62387a0ddc203080e1e443c9861d004620d40e78c8f025e4acc70f8dc71a5e084432486350375080e3c887930c3a20d464781db0c9e191c10886250c6a04bc1018c2d1b95080e0118229072a0e441c58383041620148ea81ad1196377a0ddc8cb1c6104d68fd848e81bf037c09781350376080c2ef86051c7a04bc104872d1c6508263cc812f1c8218bc182802304521e4c3c8878f11ca1bdc26f864904220824406880b1a8a471424782850d661ac4654460583761e4c3248211004608a440445df825e008c11487910f1e0e2c1c182f306260c4435187470de21bcc298856909be0adc8f68e3307f318c462a420387160e0c101831305b704bc5208dfe840706ec06f812f0f32181470e41bb81be04d409780230f221e3c2f385df072a0e2c1c186250bf218cc31a86f304960adc0e7831303761bb416d41bb804608a41ca839107160e0c70e8e5f231a22848c8882504160a0c1088289052e06ec6ef4135825e008c3c8878f072a0e2c1c1869d24d61bc436084a3026a18cc31a824b039e0c4c10182db1c3a4b843968e4c8407179c2ef84950ad904d63c8869d0d82128c361926b0c0204bc01182290f26179c2ef820307f2191c20381350daa14c42b6879905e61c149708dff0c622b82382c12f109a38ca36ac7910d3a1b04251878f07160e0c3a3831305b639349708e1c826b06cc8b940df826a290406f467f8c6223ea06fc0df14b210c409a865d804608a43c98631114229cc3ce867e81bf1b5406f85e7025e12242ef856d026a008c11483950706396c32e824f114246343ce8705041e15241798c271b7d1b5606f879114a2393436a8e5f261e1a8471886c10406128c31280e08dab037c5288e63026a008c11487930dfa18c48c6873923222254464820b0c22182c10881db0c9e101c539843114b2396c36a865725c529663c9878f25e5294609a8a41804608a4318937e909b18d401182290f261e3c34f83f90c8e1d1c10884070a62324c31892808407320442685fe826b04bc09a80df040639023f2c1a30bfd125e25191be840704bc70f8635073e125c6e58a411092211c8f388251bfe18d4097878f0bee1f9417982030e9206c434f82971c7929063c983a3080e191a3f2c12f0f220a148e782891c7a06d634f86c2826b04bc06f8e410f1e18d471f87930c92191c21581b51c7a1bf409a87491bfe1a9c5378531072a0e2c113801b148221bc43b8895104a18440ed81bf05121f92520ce330922128c1e98ca68fcb04bc1419335056e075c6f44135825e18d43c986490c8e10ac108802304520e541c582f3044e006c1038807101637fc44a91c50c220a140ed932c81bf04d406f87e505e618bc8c2930b0045235e31985fe8fcb18bc097802304521e4c46b88cb1c7e1bf43f287631c7618cc57e48fba5020fb246bc62f025e008c11488a111961e7471e93890f26193c1d492d68fcb04bc3c8878f19560c14302c8cb1bfd0b6e30287e481bf180441a8023117219e4392812f0bce177c1ca838b0706001c46b8633049e) (ReplayFast.packedGroup 6 0x4ec6dd86ab00f629f434e8d931b6a0c145b68ca11cbe0d4c2d88763193611cc730812f1161398613486849cbf066c5838e5f17a6191464f8c8d0b1a0cc40268e5a9cbf066c583832d0096327c2c68e5b8ebe1fb40a74a7d80f6298c0cc819b027636ec3178e5f13be396c2ff863f0c8229f45e94e5f8332066c09d8a651b75396e0cc819b0276277c6508c9b0bfe18dc3198d9d1b5a196432b921a80f706640cd813b00f6364a46dc26908e6236a587c51b24fd2a463b186da80f706640cd813b1b7601ec182862f2385204e31b803f0842100a03dc199033604ec6dd830514c60e3c1c48393070206741308a7d080e396c68a8421085636746cc85390a8e368c0598d53161e0cb40a787dd1026086c0d2829505562a4414280c900f52c3e0cc819b02762c3c6dd4e5b8336012c587cb0f0e522c3253ec211033e066c03b8d15009e012c5804a638332066c09d8dbb033e298c0cc819b027636ec0cf8a6114cb0c146c94a6394c61cc43948a6494c7298c39b8a7c9ca3010c0cf81991ca1331e1e18cc69cb3151c8d84e57846619fa72ac435047619fa5c9c2dd0a3649f21cac3950e621cac5c94395872a2db2727c229033e06642188e4e9ca702a46984e4f8152393a728c2290145393e0428d309c871f348e68e429c9b175c8e680b6917316c445c430182de3212057c0af08e609a441d8379028a4be494f40af84d202ba013c2690a360b741988027015f05cc0b8837909c64be418040278662163423982690a360b7441d85d702de47340578143004d39264ef819916da066c1a9834b0f2a392c62b4e45a5f2138c28c8e4496b717bc0cc82d905aa2d1c5ad86bf107939062f7838f033223fc479876b0d961c7c3558e489bff17bc2f0838f07021b8c6ff871e99f7392c3ca476985b209941bc8cfb09c63902343c199033604544b38e4b0f2a067c5238473064617bc1c7818f0e424bc47198b9102ea18043558e610eb623bc47892cf11221da43434e4b8bde17841c086e51bfe4bc2724c75b172139162388e43a53e39060a180b89c7f4c3494f4cfb84ca33ea596c6bf165938f630980389c7706640cd811b02321cc45674e35833e0664521826916dd2ce60cc819b16e2045c5854a7b8332066c53d4b37833e0664521847308ce2dbc3348b66950306640cd819d1502045c5444301815e050c94f42f7833e063c0cd819d160e2ce459b8a3f150a2cd417b83010f120b74134847318b622f43424b8f966e04545c74e33822a16345c84a8d8332066c0ce8a8d022a2a12718c0b70f4620da717c2cf1c5749340be4e278a0a0b1c07d4e258332066c39b872b0e09388e0cc819b0e5229ee53d8b729c3f08d49aa485d8c520c1c2a68bed0ec6217270ecc790731385e2c88d189c270ef41e08e0d8786137c6384e079c0e3eb425490909c0f129c2558fa49c07085c0d64663847618ac3314dff8efe4abc3c14df7a5fa030a265c4c509960e626f9c419080537c61df8477078137be19c82aa9bd71a8c31a87509bd3100c23a84049bcf18d468c4de1912a1fc26efc4790d35374e08c82849b97207c438828509220a2425180ea9b8f00049494dc58b8a1dfa6dfc4a7237d36ce31585f6885300542144bc588ea1a9c59186a7256e2f1424f4da7895212426cdc4b709da126a6c8c63b0809361e10b91e10362360e3df87f49aff0f4430f472d871e06641c0819d01ea1cb407b4d77833e06746b8c00900651c9e2538c6b0e4d35b626f80f69aa312a48ff4d4983b618826a0c5ef0bd20ebc1d9801909ad34ee0cf81991a4f11340524d13a3ae0a12543c199033a2a1a687c19f0332028a684cc930c6248d267dd29f261a4c221b4c36906d61e8266dc3310eb533660cf819d198f076c01c4cc5856e03d261bc47b186d330e17382df03ad32fe2fc83390c9932f6009822303811eee2c785b30f7532562a58492991f00c401b848510a9322616f81be990f00dc018851f090a0e62343c26908e61a1a642c2dd0a3604143d4c7a9016d320616e870a98f7152c2484c798a4a14741df4c778442087418d4c75894e31c62478c6ba3f60e92377c3610b7a1bbc3c148a7908e229a634c043089a1002631cc1d264a1a6a62cc271179630741de4c51983a1a6c2438034989b0b0c0ec4c498f86212261fc1e7001a4c8c0df81bb03ae0d7416f8022987b0d9c2e2818c986f09bc04c80c2986709c43244c318b8230be1b0877e985b0ef41e08bf78b662fda615c40b074530a62df8d42984b151c94c4c238a8e124260fc00d03ee06fa60ec4830d35304e00681e71825306612281d8982f16541cc4c13837a0ce40df4c118a0a03e2606c5c10f0130162e0936e98070bb407a4c018b6a16ec2504bfd8aca4ada425c6ef10952fde28f881097eb4db437085fe97e7105c1e7839897e3170c22e847701e60efa5f7c5c30b8a19ea5f5c4ad07492fa62488be78f8621da5f1c19f033a00340f3803097c3134c44c84d497ab0c4c09b4bcf8bde067c2f4819d0062003c00584d4979711e433682710d352f1e23f869a978b14745e1c5bb07311c0e3178702976b1dc43784bab89be03fc15b80f8975315942014ba5808618f42014ba38dce4bc25cfc5210e412e7627e86a5093920f6177883c973716343ff92290eba0c240a74b998b1a01445c0c14f16c31fb43ae4b4d8b7a0d84377877e9697)) (q (ReplayFast.packedGroup 6 0x1e540cc819b15820d4c2d2819f147217bc1c7819d14f6388c2bf875711ce23bc47a92cf0ed61b2c390860119461e4c58449fd9bce1aac03d85ef071e067c0cc819b033a046408d8a33126e18343ca87370b460d1c56783250eb2239c47788f5259e1dac36587210c02328c3c98aca916306640cd8b35022a2e32413c7050fc5051e16c80b9028e316a3f1c5ef071e1c840cf819d0f27185471e47058be60e4c34e871111ae1a6a306c5e107021e043bf85338c661f621d5c07b075632721f1d29d106d0eb603d819903361c121d5c19903362e3a054c07b0332066c62b8b5d022e2be203dc0a900f61a9c37540a9815246a217ac03f080502a61c083890332066c09d838f0726368c0cc819b027601ec6f38db1015234540588d990c1a38346bb40b188561d2a054c199033604ec03d8de71b620e3c1c485f30bd20e4c1c0819d009202a417a80b1085e1bac35386a31b26368c6da853307560eb41da801901ea354c15b8d3e875b17bc0cc819b0bd2067425183ad09ae123c43b80f501c620949a643ab8be617a421783ab192e0f8c0cd819d10de123c25580e51aa50f8e1e1879307c636a2299c199033a35b2058c199033604ec054807b1bce36c41c7838907260e040ce88270d4e1a8c6d18db5016235042998d6d0786123c43787930fc636a23c9c6fd0f2514ce25184ab2336354a058c38f0bde01ec6f38199033604ec17a8d9d104e1a8c38f838107120e4c3538da31b62341c0cf818f0bd206746cc84d3081618346458ccd14e22c745bf8aa5074e333c19185a50a66012c1a2851b10860b74058919106f218c412d820a904f01ec31a87e501510bd60cc819b027601ec6f38db10c6a0bd420183fd0002209c3a888b10ee236b437f8d930c56362414b88e3842e342a458c5e10702112c3c148278332067435380f507020e241c783931b46364c6d885ef0332066c2f4819d056e03dc26f83b91a7e0ecc9988d5285eb06640cd813b00f6379c6d884070832366430683a7108a21cc17a86eb8c6a1d3a17ac38f03320e241c98381033a1a9c6d18d6d091d02a60548199033604ec6c6807b1bce36c431a86eb1b320bd46f946eb8c1a1bac20383a7108e36cc6d682f50896364217ac04305e91bae5d282f48c1b0e3c1c483930702128c2538b3b1b450bd600e8d3084a718ac9c340a98332066c09d8d9d0c62094c5398199033604ec6ce86311b1a01ec6f38db10c6a067c1c9838108620bd410880a91b521ce444a860d1b6a37ac3b88dad049610d4729460d833e067437e86490cfa182c663860c815318d41c983810152092c3458648815310c40cf819901522cac69884351b590bd60cc819b027610c43189185033e0664909820b1a6208a405442538332066c09d8d9d1b1a102c6cc92670332066c09d8631033e22843ce82530422484c1058d31045208d405484591b59094e0cd863100f622842038635033e17cc1c9864b0d36094c1f482f5009e27f217ac19f0336294c0268ae484a71e740cc819b0276067c00e8d3104a6082c11484590151094e0cf819b009e014451c8a3d03fe19b451b412f8c4e094a03dc199033604ec6dd85e1070229f45c986330dd601ec458812e80f706640cd813b14fa01ec5c98dbb0bde17841c783811b620bd46da877f0e3e1d546d486fd104e33f23aac633152d0bd65c986cb0332066c09d8db100f636ec53e86330ca2341c2f7838f05ea238c531867504b61a2c3918a650332063c0ce8b6d152a327c6508c9d06a616c43aa922d05ba4972471c199033604ec317819f0ec2364c1828b6d0e7a298404088e31c9e34c48d98c9108a60fc46ce42f58332066c09d8a6517f501ee17a8199033604ec6dd8a7d0dd62e4c31985e1070201ec458c7d90efd1bae5378a9885eb06640cd813b1b762e4c31985e10702067417a8a630efe364c18288b10dd61bfa458cd931b620e3c0cf83891b120ab414b8a5a85eb2e4c53e8199033604ec6dd85e107020bd4458877e953329944ce48b1953206640cd813b0c6618bc8ee91c51b260c144584a99833206743754a6f833e066400281a31b1a028c1198d3085eb19445378199033604ec6d886331a0e17bc1c78c4105ea1c8c54bc68b0ce90bd612d8199031e067454c82ff05ea1cc455d8b971a0a16940408a9702f52a6612d8199031e06745ba8a99195a32ac2d28081069e05ec3aa8a9785ba4932537c199033604ec6d885ef071e1d8439b85a30e5229bc5b98351010205ec3f588fd245a1b2c38f8a96972729f40cc819b027636ec2f083810f02298c0978b93186a32a45378737188132a66d6838f07120e4c1c0823b1a6239446ce85471b46329635284f9094130d60cc819b027636b46da8763186a31065378731188130d60cc819b027636b41c7838907260e0411d8d311ca236742a38a871b452e4e0cc819b027636b43178b931b6a1d8c61a8e4f047646f46988e511b392e4e0cc819b027636c46d68d070bde0e3c0c785f3072606743658d93060a29bc54a8c9f19420d4412d8659046a1d5464d8d8d0d3618040ea8b93110e32725cac0431a4d2c3646b824a952f06640cd813b1b5a341c0c7819d193e2c3454b8ca90b021bf428d8da911b61a2c6524a7d8332066c09d8dbb0332066c09d8d93060a08a45ca46eb8dd21bac07d48b19b62364c37f91cf1b1104be53181990336) (q (ReplayFast.packedGroup 6 0x1e542e480b70f62190447a82da8c830e540cd8027160e0eb4192878903322b241a2819d150a17bc1c7818f0f66138c3ff83790eb20b74355871f075517260cc819b004e2b240cf8a3f07260e0403e808115de093c013819b03322b240cf8a3f01062c9c0408aef00f610dc3ca839506022c1c328866d117222944584437833606640138ac9033e28fc2f08381086e2c9c2e4808115de19c460287810ba71a8c37545c9804e066c1d682f70332171c58383250f122b241a2819d150a253c0c78e2f15f6392c1d582dd1c5510de0cd8027075a0bdc0cc85c7160e0c943c4830115920d140ce8a85033e28fc4a7818f010638bc57d8e4b07560b7471843958336009c583830900f50bde0cd8027160e0eb41928789060206645648345033a2a140cf8a3f129e01ec0c783950e561e540a48b27010616bc7178b0f15f6392c1d541498e4a17841c08199033601ec1d68027160e1cac3ca877f0f0219444a781490cde0bdc36e85fe872b066c0138b07064a1e24180819915920d140ce8a85129e01ec2f7838f031e1d7447388f111e623d462d82cf05ba0b5457d83ab15ee392c3ca85b10ed622443658515165a1c7a180c19b004e2c1c0cc8ac9068a0674542819f147e253c03d85ef031e174c2e7846d08e6119c41a88b1164e191431f83ad15ce05243ae88f318b60b6416782dd15ba2bec1d5861517e9052603d85e10332066c1c087250e5605163ca86690f0102be476930d0209009e03d8027028a052417e80ae8293066403d8027022a1e245c84145833e066403d8027022a291c2f0819b0702098412d8269100a2d544588641028a19ac1804145833201ec0138115075a05d41ca83031c3502be0cc807b004e04544b38323151a063c0cd80af0b92173428785150a3614645c58b8907562dec6ff8b5b0f2a316c7128e40815f066403d8027022a259c546819b015e0b3c16e8b5f0756392c3ca83ad1c66389440088f111ce23d40a285a917161b9c3f18687116105160cf819900f6009c08a8a47031e2244239876b11621b2c3f140af833e066403d8027022a291c1918a8d031e20dc62d926d06f24b3c47992f91c8a05243b480af086e20ec0a2929e886f01ec013811503322d1c5bd819f148e0c8c2f983930b8e10dc34288b10c2e1a6c1d6875d072a19a433588e9170510de03e819900f6009c08a85e1033617cc1c08651086e2e0c22e863707722e2c2d4879506031e043c1821b8d461d3a057c18f004e0c8c936814918b623cc41b92cf0f46067c0cc807b022a291c2f0819b070202bc05a85c70096013440288350c8a0eb4458875d1cc21c941ca86510f0105260cf819900f6009c08a8a470646066c2368473106a22c432283ad100a012c5cd414791e21d7a057c83710761e8c0a480b4804f067454a821b0756146c3c5802714b6067c530819916da01ec0c78147193609a42398301015d051e0cc8b6d13be01ec2f0819b0702051c1a9834f0f2a2fec33588158f021e0c1b4c6a3247d051e0ce8a9504360eac28d878b004e051c52d818f0be60e4c1b486010d36205462d88f3075a209e2c6875e902b067454a821b0756146c3c5814714b6067c530819916da01ec0c7819b04c2096c5e98bfb0c8a19ac1d68c8d0f2a16343af846d0b62194a1b4c879193d086e013814714b6067c530819d00f617bc1c7818f1c92086c68687230c0220fc64d88871c79086e03d8e49004e051c52d819f14c2067454a819916da277c0c7819b1bce18343ca87870436326c13480af18b61734479875f193d086e4ef8826804f051c52d819f14c2067454a819916da277c03d818f03360dcc16782dd05aa02a41d58c471c961e542d880270d7e0eb464c858d0a2a03243af88c111e2012c026889117a620d423986451935009e0ce8a9505ba0eac16c8ba706e217bc1c788871936009c1d64147828e327a0b9c6a70bfd051e0cf8a61028e2f4c0258261033a2a542c688670756146c16e8173018a0da4456417390ce0eac3568c990d5e311c0ce8a9505ba05cc0cf8a61028e2f4c02582610d56296c03d85ef071e0e242f482b509ba06941d4821b1906391440a48678d56067c530814717a609840138c9b0f12296c0ce8a9500f617bc1c7818f0e4639244438613174e320c16c8e4506f105ce355819f14c2051c5e98261004e326c2f7838f191a05cc1d58723110e184c66c8ba682e7067c530846d028e2f4c02582610d56296c0ce8a9503322db403d85ef071e0e242f486af0d5a146c16e8c47193205cc06282b509ba06941cd886682e716343c488ad02e623520a3c6ab14b6067c530819d152a17bc1c78389075a16340a3837104ca09a45d38c9b110e19141d58c8d0d5e146c0268c4703660ad406287a0828f0eb42c6819f14c206645b685e10be6009c64d8645191a11b402681470f46219405a840d00fa020404183e717f63244531c66d08b9051e0cf8a61075a009c64d8645191a013452d819d152a0e3c1c487dd0f6e36dc06282af188d009e2c6878914b6067c530819d152a06645b689df00f617bc1c7818f0336009c23983ab0e4639243008ca3117622f496784e318b6051c1678ba7015220f47258c830f2a14642d8888a94b70cc464f4a538ebe11b4329483f84d211cc41f4a3d8afe1d5a51bc46d009a20e4430840c8f2701ec4fe8de70d5606640cd89430c1a) (ReplayFast.packedGroup 6 0x2a4540807f033e066c51c847304d20b7428d85ef0bd202dc3da84e3261a22ec94f8ca3018a180c26e83a915fd05260cf819b004e01ec059811714720514584847304d216940548a8105ba146c3c5818f02dd05160cf819b004e01ec0598117147216940548a8105ba146c3c585e10332063c1c081e3028a2b4c0a485d7112247343e688f104362b8c13081e5160205c453d8ae70e4a1ca441d8795069e1e043358aea8437078c0cd8a8105ba146c1c7838914f6228c57981b3056a031494f41e5833e066c51c8261009e02e20b8c1e303361914573875d14f50526013807b0166045c0cd814515a6067c51c80a915020b743c5819908da119c2388b0116062bfc322861715c60524130879506a604067118100828b01ec013811703c6067c0cd8a390b4a02a454082dd0a361e2c2f08199031e0e040b88467160629ec0f287250e5205120f2c1170336067c51c818f150216940f1817108da2c0453d864515ce02bc3ae41e38afe29ea0b8c26502df05c47264101833e066c51c818f0b9e11b4580864515ce29ec62d88f30eb902ce054807b004e2a0416e851b0bde067c0cc819b0bd2290c560858101661e5414e8e2308da11cc5b28b6f0c8a20140ba832d009634b445a87a10856317c5b440b3833204045a2819f148602a4013807b0bc20e04059846d08e62cdc5b28b6f0f061e0431f821a81672a040cc819f148609940cd8ac10b020b7428d878b031e390c47985d70a8a02ca080c19912c2067c521807b033617cc1c981011c6a098412d8805169e19145b2846d053a0794335869a8203009c0cc819b158216040cf8a43015201ec54082dd0a361e2c0c781010f2a168c0b78b6303c6388c14e846d08e6119c5b28b6f16ce19145e5880514f62d3c196875d06a24d3a14ec07b004e06640cd87951c46168c560858101522a0428d878b031e224447880b283c706640cf8a43031e180430b829c82df11c40b74101804e06640cd8ac10b0225840cf8a43015201ec54082dd0a361e2c0c7810103c618040f2829d916e2dba0f2c5e107021a2c40a41e38332066c560819f1486063c2f9839303c62dbc34d8b3702dd078e0c781cf88e605be72185d68203066403d8027150202a42f083810b9616842cf8b6716d604040a48b6f02de1e0c3c086e90dd505be0cc819b1582067c52182dd0a3619447308e43117905262f983930cd21a6a080c1990b3e2dac2e589610bc20e0430081010d122dbc34587830f021ba491f4101833215140cd8ac10b0222cc3ff80b3900229ea054c02700f617bc1c7819f0332063c0cd819d0202045c2c08119148625845448b71016605bc41e8723110e2d8c300814916de38d428c878d194622ec7228891059e168c67d80a882df02cc013807b0202045c0cc811916e225842c0819b0be60e4c3558de70c1a1e5453d85a31c460cc43af88e711ea05bc1b68e350eda1854328869a82df1aac080807b004e046408b819916e229ec19885810ebe23bc96788e711ea066c6f389610c1a1e5471185a30166067c52185ef071e05bc1b5876b0d961c84300861502921a245b7416f8d56040403d80270232045c0cc8b7114f60cc42c0875f11e623c40cd8de712c218343ca87870166063c62d816f069a02a20b7c787033206745448961033e290c2f7838f031e0e4c1c08e4518b62d8c1a88619169e1c840e7869d161902ce013807b0202045c0cc811916e2067454489610b02066c5a2816f0d56379c306879514f6388c198875f11da4c340838b690d7e2d5c0638d8501662f3a0b7c07b004e040408c819d0332045c0cf8a4304ca2dc44b085ef071e066c38f8723029205bc05c804b009a20145b286430bfe1b8436f80fa82df06640cf8a43071e17bc39181490c020674544826505b217a43da84e3261a213c45d81070d122da45b7861316c614641e58c6d253d0526239847116de184c5b14101804e01ec2f7838f033e066c17b879305b61c8c0a481e3150228e4080816f08e611c4584861315fd05be0cf819b14722b4c1328371016d04060cf819b14722b4c13282d903322b041c785ef0e4618040c7838902de0e54584878d194620fc45d88bd25f2310c08081e5018a069414e82b515e50e56309939486e3067c0cd8a3915a609941c785ef0e4618040ce84e311761a2471e8b0883c70e3c2f780270f261c8c300807b033e06640cd819d02362af40f18e3d1595078e0cc819d033601ec013811b14fe067c519826505b211cc65188bb117a138c62180b7003a078a0a4c07b004e0bdc1c785ef0f261c8c3008149107a0dc40cf8199033628e45608b0904d211cc65188bb09c601fc05b4371871e17bc01387930e46180403d819f0332066c0ce811b146629fc5658ac308e6328c28c8301917620bc1e442f78332066c59c811b15990b6e01385ef071e1e4c38f4149804e17bc1c7819b02922c2c3c988868293009c03d85ef071e06640cd811b159a27f4443402780f617bc1c7819f0336009c4a78b07147e0b6c132826915ba22c40a483ab110e185438287208293009c16d819b06e20674542851b020a009c16d83ad0336067c51f826115ca01ec58382691162191458f858908da0dbc1bb81991592063c3e2930d0ffe22243ae85af02922c9a0b8c17125d6041216dc3010336009c583807b03322b241a2819f147e0bdc2e38395086e)))) (q (q (ReplayFast.packedGroup 6 0x35144674b69860645fa54ac405152a100a5b3c4ef14dd15961ae8248856b0ad42b24b6590ee21245534b4f89522aea40ac4a9102a2d3a2e5c3a70b96124240ac3c310292d8e11d820e96bf1bd41b08c0c8acb31a4226856496bb12ac2484b3f91420f1c8f38b3e96b70784586cb0d11412d5e69a8d4696ab0c0c57b88219042473a5a7c4a901c12d1e43d84ae968b1524664865d894e1972567cacf23c12cfe8e58b088c1312b43044b3b83c2380a440c8810eb92ce68fc881a966f4c446d94b3584f2063a596c031100600da595c4a9094e3a3a3e6c7cd11e52c9e14a8e8e963f33fc7014aef852e2bba440c8e71102153a587c299147d2c368f38b08961715ac2024b09852a06ba583c0ad00692c16107934904192c0e37d861096030af481d4aff853247ba57dd03d060643f2427c295109d2be68f58492837307dc15281b895ef0c0c106436d89e60db2579c03300620f0c0ed8cd295e30b1c0eb4aef8fee06c2573c62b0fdd2b9625383a095c7360c06842039aae080a56ed1e704052b4e5f380d0959f31241d34acd8a62232a565c42d07312b262da9362958f18c46ba4ac58fee2b0e42391b319aa0e8a560c1b1157b1fdc55dc8471a8a2a9e98d83a4882b00fc20a8399087a1002552c4fb24892a6613b827d00e92a5e20284010b6616442b84a9588921052546c2ad06760392544c6310c5e3dca038c19b033e01c2542ccc306352a06317889694ff0ccc15646878a921a1a53ec15d01c929ee31588a0883f0d5418d4415882a107a538c3d7006529be1ed83be94cb0cdc0b34a61a3ce08a46ad81ae8e6b47742fb88cd108e1cd460a4a5b98f21272529c303148f22848e3879d1a49290e318862b1ed928fe1818284947310146f48bc2946f0b0460181d689bb17642ed84dc946707bc0eb48bd893a22f425049fd83e6075a474c15d01d5236e0ce819b01c522964528f11052a3d52460c475077922f62c784dc917713ac1ec83be83a70adc0e948b7835e177e2ef87f4916b0d943c048b3844a087c18d48b1860618c48e9484ba3ce209442548a5852e0a7c7834899852e212a449c4df2489221e31885f690f318c47a64609a3aa469c44781af074a182435b42f5880e0bd2433c54907dd213e3fb8823109706bc0ed934b050520fe1eb83bc907b0c0c7a748378c5e3e1a41ac30922fd20be31586ea902b1b841df4805852e3d4a400c3d90fc713c41df47c58fee06ba3ccc58f0b2a100a3cac1e11ed51e4e31883f08ed3112c1e04767852e4cd23acc44b25110bd629882f48e0f148c074470589da1272375c5f7108e1b8435e4565985a10121b8c56506e22f1420246e980224caa370c4df19951b7e14b81af23aa206c8e746dd88622e8235ed3530749136e1ee939489b3136c2f184d88d0f4a5c1f7466f8a8e18b46324641860a474a31fc303239d18762258ba0883f107c1cc46198ae2009a306c44b077a0f042008bf70809180e29183ba8baf112c9bb45d384e209222e7c4a709523c422e5c531080e100a2e4c1951c5d171e0cb88da8b0318bc3b3457f807a2bc22bdc631154d15de1e68bf28aeb06845f045458c5a2e120a4c475029112fe35084be828b09a40a244e385c23222268c639248d10de1978b9887db00243cc41b78f1206da1e5c4731cc10f262c68cda875b006426883b48757146c64043958c662caa1b8c63d17510dbe1b0884a86db1a8c5da436b8c620fb21a3c58d10010bde2c6889285b70bbc44342b5808634ea14ec3671b89086e5f18c3e83cb0bc459f41e38a422e8a0e7c1a11131063e23d80c282e310643a5416f8d1618720a4c4770765051623980b50e0e3982080c5770bb215d2059c2c703b102a6135824880ff004c11181bc80f70e341c382aa804f17840cc819b070201ec013807f0232046c05987951c7602a42e385cb0b422b1c56783250eba23bc96781010f02174c3c141018336067c0cc8a330ca219a47308aca815301ec03f82fd0332066c03d80a9004e01fc08c819d023629fc28d878b020205244028321028a23cc0cc819b0eba2b3a0a4c19b033e0664519818f0292175c2368473158a191456541498332066c0a2410180f6009c03f81190332066c08d8101028b15fc567410180f6066c0cc802700fe046c08c8acf015201ec013807f023206640ce819b023629fc16e851b033e28cc3c5818f064a1d7462d88f104d209844488acb100a11b43228ac4816702a403d802700fe04640cc819d0336046c53f82dd0a36067c519878b031e1cdc2d18347159e15fc192875d11e223cc4488c5b08da11cc1308ac515961914402407f804e06640cd807b00fe379c059811712c218343ca85a3033e290c2c086ab01522a0428d878b031e04042368a3711221534478875714f50406013807b0166045c0cc819b00fe379c4b0860d0f2a168c0cf8a430b0202a454082dd0a361e2c5b281010c8a18fc402832d00961e840638b57116a17fc35e8b68820306640cf8a43031e2dbc71a81ce816706640cd807b00fe379c4a1860d0f2a009c56085a5033e28e435580a915020b7428d878b031e02cc0a28b0902020dbc1308ae30c8a2c045298a7a8203066c0c78a81033e28e40cc8ac10b4a05145848353020205ba0a2c26908e605ba059c07b03c6009a03fc07b004e05240598117033615f4580857b160a067c51c81451612) (q (ReplayFast.packedGroup 6 0x6f2931c10901c547ce25d91f2a4c30d3c0bd441f85be107a92ec30325be2bda59cc4ab05322ce46e74be989562fa48f052598c6a379c3a485b70b1e15ba121c2431899494e25180e8991f002c0848c8ea49f038c074859702d148d62c785b70731374e6e98490a4673c7c7b4854d1ef9488691092330a92152c8965233a26e15348915221a07a40cc2a390309a87350c80690030a8e40026a1d2590a9a152c84b4bf197e2170c6a181d8a43f006c0df521ba1da40642a690d89923324487290150a9a4352648cc910a96151c8094c919922407a8f5c79923d548662c883f30ae5484e0668a92987722a461d5211a416432486784ab1f69482e90593331f71482e25684a921c5481e243869aa3fb16640b451fb81aa059a40cc81911fd47d613e80c2a3e71a8424f427186ba09c418d51f18d3e1b1c360852b05d61c828f6c68b0c8d47ae28e8a38a3c711d423c8646a3af00142fd8413080147460a49278a39b03fc07c51cb8b1e14742d98398a383120c3254e5f9cbe0ed28ddc109055546b62408032a353000c23b91a588f600ca8d1c52123371c4c38d518388160fba8c0c359062545fe0ae859a8e371c6c29780f901ee45f61af82c8a2ef170c07e517385be0b943614ead86260d5407e4e6385660c4c1ac8138918314842de88c10731219e46e923310cd39862de87509cbf0edc5fb849e9ca716e407b4e518006109c1db4c17876a0ecc28e8c169c9f0f54992861a9c9b08cc11d90e09c97068c0034c8b8512322a724c44d161517261a585c8993f011464f45c78f1a171a722c62f26e5390e0d1924699570f9c65543718c7a0dc2549c7891525188e31786228373005c0dc4e418346306a3c7c62f0f1d04a6007812896eb01145ba4b0b808a2c2a71ec53105e604fa301c52d0c0538ee17482ac9c6b0a240744e3383421f62718d1591c5f1a7c31a87e49c57176c2b74e25866a0c42711c3dd0c41387e41192a49c3749540f981d513fa112c22693029c27068c6ff43f984520adc1fc4dff8c7a31ba6f9c63121390fe618183f8960f002c5834dc5842e31ca2e5c8771092172a6ddc62f041d36de22683bc9b6b41dc00e8f3a856b010c15a4db18d16186a471c62b11c5322e31e8c8a9b5b0a646ab4c8b8d3e322a6d4c5311b4d2dd631e8b74961718f45854da39f0e18a47b94d9d8ffe1d7a388c69d0e221b026ccc69d179747145e582849b2707e403f4d91a102189c8434d8d803a3cb26c4d0a10c4e426a655ccab0c5a417a6c2c6290c5a447a6c1c6350c6e44226bbc5bd0ef9327e31b8c9e8b031d8c2c04d638d16187a6adc62d1141341e3618c1f1a0d355e25691be9a9f2ed46e74d4185c20b2269dc3670f0534c631684329a5b18b46ba4d2b8c562e62694c62918c9322e36386c30f32322a693c037006609e40fe4d2589e229ba548c6271521348e34f923e9723129c5c88b649a3b08443254d178e8e1d3c1ad83109a2b076c99b4d0da4a647da5facbf51bcd3416254844d18d2101420385311a09342e3158e1e9a1311241e04d078a4e1c82682d1fd1b4d32a64128ca899ff0c1c63d91eb23bd33f62988de699f715bc0134cdb860a151c43a4cd9860a4634694870299ab0a5414188251725334e6a28da6999f102c7564ad395a6369a59ccb3901a13336317862b22d52dc62f78b70999318bc318914e96e317a42698b70998f20945b24cad9e52189c7914cab8c52189c8244ca9894e2d9264fc43d08920e6420e85590805327620582171a111b161448b030d892a9e2538aa69937198439e4c99852e315a3c8c1c9050510ce2a387910865186630c83c31ac5325e3168547241131ae2cb84d48c33129c635865c862b0e042f48389062a1862648c54921bd323608980b2960b0c145824c8b8a4e1352644c44d1741320e93d870a95c72b8c0d74c81a17e00747a94c6d803a3d3262fc5bd0f01177e2ef8b0898af212c4504bdd889a461c5ee48fb91f60ffa624c44d07812d7e5af86f0988f00747834a91a3ba233454841bb97c606ea621d22d02fa1e9e3d388fe988312a47094c3f8c7a491a61ac01d1e3930b68ad84591ee1304e00e8f68950b137c46f41bb982636ac0f381bb03ae06fc135835d1509306622c9254980b0c1480f4bfb889a49525fac74717e70d6c3c14be7803a3dda5f0d0bd17a700747a74bd18d8e1b045cfc2eb173d105631e8414975341b45cbc01d1e6502ce5cb80b317522e842e18d428c1b18ec3064bcf8c7a05ca5e5c2890d8d2f0e2038c68976b206c44791be97532e845cb80a101652e9e28288de974b007485d4ba3846a34725cdd18d047646443c7467186ca19c4606457b8c620c0c2a48d2b09be0f04218857b26ae4872160c2c114652e6618191c7070722840e58382972f0b1c282939503ae00bc07d4b9389522d92565c01d1e2910962128aca959f0a7c256840b159d2e3e10b8b8e9723479c4128898971f102c5618d16971b18c45294b8b847645f25c4c457088a0e625c2cac30bed2cfe14a8b3e97071164709484f969e213a5bfc629086a46f227fc4ff16f711541e047ed8fda0d1a5bac56b08052dce315881496e306741c4819b071e0ab40734b6f8c56294a54ac0bb00e5105654a85610aae1052122c305050d00b646f8459048a30646a7802d27152db669184df077e0f041e1843117a12dae1ee8d62919f) (ReplayFast.packedGroup 6 0x35c62fd8d6f8b2a193203dc1a100f535963dc814d1316044c1ac934085bb0b740824b1f9092479c4219191042e2c7a0b1c3c11be216d41cc4061800204240718061067a058a6b0c005245d35560bf80f69aa7085c0d84d49a512462427d8ae1100216d45648df10aaa0e62690c10901ed07be0f581ef06350f7e23a83df07652b2624e8ac9094100ee751803b1e51346e353923e998b0f7401a4c9f8a8e46f2643d053060a409263bc0e301ca0a2425192d8989718f415a48c198961272013c0271181312e0138e5e982f009c60b44c7804e131a138c02704e12fde01391ea9473009c51c4be3804e48d25eac0272395107e013841e978b009c70e4b89804e4a72212c02708492dc60138c9e96ab009c5c44415804e10521b8c02706e11836013860c9167009c45944cb804e132a5a5c02718ed2bf60138c8695eb009c5fb4af3804e2f122bbc0270aed008e013802295c3009c57e4ad1804e2b8255fc02715a12a1e0138abe9023009c40847cb804e1f2a442c0271109202601392848beb009c2fa4399804e0e6218dc02706351d1626f8c148c87112c321472d804e10641db83af00020f4430686438c8e193413b8c1c8c0b11345a545f38c52376a2f4c6351c85178620c8b4b00020eca2bfc4190adb18dc32344cd8422494218ac53106290e4e31886048713085c9748e02870318bc10643158816324a0f4c62d1895067e10b8b54833b002c725419b8bf219320ccc6370c9901de3e991f680e30a5c45b4065895231c2013c1e900ca009c2bf8d1a804f15b40388be300ca009c0f4819903360e241c083111bf637d46e181390816085c00084cc80e30194013819903360e241c0831115ea04e2032c39300e207a4032856d1be901c62b3856b062901960f4839300e2346c2988199033a37ec2058c9310b621cc03280f709be2a1c03b8dc3042e133203bc39b1c022bcc6b084a9091901960f4839300e217a42f9839b085e01940cc819b000204dc3a2864c80e314c40cf819903360e241c0803d026e202403883131c0200442b58d6100ca37ec25480770c62101c8d54071833e066c038864300e50e4e0f48a871c0217842f4857117aa14c40cc8393033a1cb407b80f51b92137c15b8e15092621bc4648e1b1c0a30547178e1083d32a1c0f44b59842e470a57ac3890702011418845df852a177a3a2c38907021d141894a5d800200ca46dc419076521360d192148bdf000c01941e983d2348439644d7801603920f4ca5d033606740f48b710032039446d84a3051206640ce80f501ee0adc1c7c4df25b107a652e85ef0bd2135c42681e91aa62f8c6bd8389071e0abc0cf819d1aaa0a5c57a84a7025235920f4cd7b07120e3c1578199033a1cb407a80f71b920adc26f81e31b0207a46aa829717220a0c6b2881d119230546b988b707a235220f4cd810332066c0f4848f0926129c2988d650272006c0228065038107a60cc819b10de21dc4648825182a0a1c6b982f303d204dc00081be909b213414a829917c6375a426ca5d033e06640ce884d01ea03dc15b84df0506208c6a2848f095204a4714484d8332067407a884d01ed2bd60cc819b15ea2d6408b811523dd29760cc819d198a1cb42b68a5d1a4338bc18a4a5d9c4217bc1c7819f03360e242f4819d1c8e134c5b88d6f055e373c14c84ad10462bd452e8847074e0e9402683c31ae234825b8c5ef0bd2134c0cd819d01ca005c5b8456d833a067c0944315862a06640cd8389070215b41898045026d0c562f083149ba31a8c6874dc9833206747134b53886a08ec5a94dc18c62082a032c06517c72f8c3964d378d4e343a67dc6330dfd15b62f083890bd20e04189856d004d2f562f083890bd20e0467d48098332066c1c4838110122f52687c6350dfd01b6315927680cb01941c98389044e067c0cd8d0f00e6001401e806d0c6a17fc03685e10bd21a9c2b7857e9a1f0e4c1c48009044d018e031820a862f000c2ff406d8bc217a42b9831680cb0e4c1c4822700ca01b4725838f033e0e4c0ce803300620f740fe4cfb862233ea3fcd28b095a1fe2321c2230c850c5e01385ef0bc206641c485f307020c5a579c5ef033617a40ce88db01ca0aa4269464380da190c203842115e5190e1cd85f30bd20f9c217806d00ca392c321457f8bde17840cc83890be60e04013857f06210c5e2bf83168c8717a42f9839b07ce10bc032806d0c8a190c1118211080e0e046e88d0f015219dc2188dc91b82395c69b4d0f8bd217cc1cd83e7085e01940cf8199014a101c2f985e907360f9c2178065042210c468782290cfd37460cf819907260e0412580a3042237246e88e551a6d372610884cc95e708446e484cd833e067457944c7898e13341cc46b9909221144238825113e17dc142872f0d714aae0788036a54b165426b529da53a07641b1831aa4cf006c0fa9267007130de61b8038a54714ac978529d83ae09b40ec529b8a4614a424e529986fe0df430984830e424a5e39185330d354a561849293860a3ff2947c35f01f14a1e1d984d491070fa42be854f9072220c2a742098c6208220c7c18f10060eea180c607060211ba941c1230319058e0b1800b249d4a064938006a4ff0cf4113527d84ea089a93dc961000d47f603491fc905320a43875271873a48828fac48723e935b60bf8d6ca4d70d7c6a0526784ea))) (q (ReplayFast.packedGroup 6 0x36c1e4814713b6282408c873105d10f260028a7d1a3216444ad813d0bc617644a18425168d0ba60028a7d1a3216444ad813d0bc617642128ea2828f24841978d190b2217f406d88830d820bac2ec857903420f240a382e905560dec27287310e56259c50f8345022a1dfc0a786e30fae284497385ab02f113960d085fd01b6220c36082eb0792051c17482ab06f624841978a7d1a3216444ad85d90af2277c4b087290b4a045c4f3814f0efe1f5c36586e310fa2774245850909cd0ba644186ab05d1051e44186ab028e0ba60628a92828f0f24490800514fa34642c8895b027a17f406d88830d820bac35582e90bb215e40d082ab06f6063427288e5065e051c001800502a22d040649280828f0cbc0a344e58bb2001453e8d190b22256c09e81a10bfa036c44186c105d60aac1bd818d12420cbc35582e90af203bc47284e51cb5051e3ef814689cb06842fe80db11061b0417582ab06f601ec1e48921065e1e240028a7d1a3216444ad813d16462d044ef89dd0e5215342a5850913ce22fc77243c992420cbc0028a7d1a3216444ad813d0bfa036c44186c105d61aac17485d90af206841e488e711e221f43ef814f02a2031406482ab06f613944ef811512ce06345a388e58006001447244e58006001408c8117250249ec07789dd0b3e122c28484e4924334642c885fd164629f444186ab05d2036c4cb898f132624824adc00512b5264e174899714fa24ec1988d190b22264c2fe80db11061b0417586ab0af200142fd81a10e4a385c3a383c906660d6c47882ab06221f7c0628d650271248600289211316256e1998e629243264c49d800505e60464398813d079240bc82988e711e20be424592e70fbe26443dc80c9124203bc4ad85a502f134661748d80968f2d0476a83031d452d0618483051d2d29f617485991b01220e17485fb110616643264a19823222242538c868fdb283c4ed87b90e621fb2441c1a101b6220c15848bf800a17ec29884050bca17643c084530cd2030c0c689e112162584239804b117d222608c9063060a40aa441c00319c1218e822904f0a8e418a342c94b073a251a259c98f00a227d21d5c00300610d06025804d13190ba61a0833901b6000c0d082b124860e341748a7d044d0d0619c80db0bfa068436082eb055612cc298834122fe0c8a1a0c3390bc617640d08341084a089a1a0c3410c8a036c0d083390bfa1b0417582ab096603141d585e30bb2109434246bf800600d2342c27304d609d40c986ab0af2000c5498a0f144224743c684731112285c34283b900691a164d7891d144200142fd86771406029c042865b1ced0d063228599096614c435583390bc617640d08425083a49f4113837f04aa09ac1a044b38d0a12cc2cc8591129d12ce0d083390bfa036c36082eb0556031435583ab0af2000c002832302ba01cc072894b128e00ac25989448d0b068419c85fd01b61b0417582ab018a1aac1d58579000600140a080e50d0a2874507859113f60c8c039802b13e612ce288839d0f8e12cc43d8862864717ec0d083228d0b2a4c1d5c3390bb215e42fd81a1009249f4113837f04aa0e3403d826b04ee0ab406286ab0c8e16642c8841d06820eac50c8a1d122e26a419881b708e61d7c08988ef06224b3c70b86850ca219643c08a1e87570ce40249249034249f4113837f04aa09ac13b838d055a1aac2fd86470b32164420e83410326036c03d800301ca17f459180c50af200141d581b71306283c48e89af144211cc3c686bf13a207144418139111203bc50b48898b3e122c2848b471111220e2fe8b23034617ec1888e1719211afe4d7891d000a03c40768a17014604e44b4848b01023c7a1d5c5fd1646000c00285fb0226046408b831124f6385c0768b40868317942ec894f12aa240449e89511b9211cc51e88ef0f464b3c34286510cb6252422e807d016d036e2fd81a10b2a036c0248d7106720c8e3238277044d036e2c78dc30b2e16542fd80050f32000c0d080db0c9a191c35584cf0d7e37bc19c827706fa0b2c17382e905be089c0398323129e255448f89531b92146c0578a3c86471aac2f285d90af217f400285fb03260c941d589fb143a28943c5851b06460c44189811302721c944418746864727444c18a1d032615e40d180050bf6068468c813d13ca2d046a18c9106460d040a781dd24790eae35585d90af217ec198875f11da23c493287df029e044c1888d191682273c50d83ab0d961b3c3bf8a1e9683044c0d181191922272c0e48972864b000c002892f126a0cc43af88f10fbe053c089811906224a0206dc1a10562036c062858f0b2e16542fd80050f32000c32686470672490c13b837d05960bac1138073064a373c5a0892f126a0bdc3ef88f1068e1c9439883132501373e50d8a2505ee1f7c47883470e4a1cc418989e29683064c2f285d90af217f400285fb0f16146c5a089fb143a373c39287470e9e0c4408981391107220c6eb8a029b9f0c4c4f283230f412d065a082f6864b17942ec85790bfa00142fd894f12aa251c48f89530f12065428d8dc91b9e23b43ae832512860c44189811302721d1c44189491baf025c334845c9107168423088829b9f146c71f4dc98e4a1cc418989428cdb068c336824a9b8717f40d092c523e60ac26c0c5fb0c9935ee2a485470fda05326b9c7250625) (q (ReplayFast.packedGroup 6 0x25e20a9c0db03ba077c0f08153057e271c0668a0e857f064c06d857903461e24198875f11ce23bc479887d259e316c19f8231065a0afc14a82bb137a26cc064892501e20b8c07689bf0592257c2d585090d9613a215fc5fd0d8e068c2fd9117057e092c1748c32865b266406689a485d3068c135824a857f1944345868313860334505415383c2077c0ee80db0bfa1b1c0d185fb127e25544a581a706560a543c482511276383c88b88f3262a316c87c833f046212a449e910f04d6092c59191ec828f036c00180eb0bfa1b1c05d85e30bb2068c00281a11af23f2c6be810f03ba077c0a3893f12aa252c0d3828f04a224ec4798c5b067e08c417c893d128602a41358335044e109454a414781b617f436381e11fe2077c0ee8d7d1f9635e42bc81a1028e271c50781a7051e265c0a9814d0fb61f7c9868379020e0cfc15d823105f224d44e889af13ca0b8c13583351166089a0a9c1130606279419a831124760d5c4e881c5135d051e6be8d79036e2a4c1988303042e1d7c4798c5b0462081c40591c523be136c7fb410f8342260c49c81471526044c1818049042e25cc4b5833506220dfc11340bb81b602ec4b789831272043c4bc80cd0d662082087c0db017625bc4c1832b127217942ec8579034600142fd87990b2a163c4ba897d021e1d7c47887df02a60a5486090bb099612ec85c90bd081615240a741538af2036c05d896f13060cac087875f11e21f7c2c7897d1272068c0a3872b0f7219747d9410f8b1e16540d18005053e14f414b810f201e0ba40a940bb81b60cb405d829f138e24fc38c858f0aca27040898119057e26d238cc6ab018a036c2f181a3137a1ab406489c5124a0bc40f2871f262a2e74908456581b6271c2fe81a3000a17ec2ca858f13823604415858f0b2a036c49f8005066a0afc09c9181086f036c4dc89c7066215e4392830d086e0d1c4c488f106461f7c024814e81770cb406d85e50bb217f40d180050bf602ec2b284a30f3216542c78883034e0a54860900f21761b0c265813d02721934323863121720bcc19a835904ee0834189831b101a1d1c38c88470d360e94334879a9107036c2bc85fd034600142fd89c7127e2704198875f11e21f7c0a78049042e2624191833510571d3c4da813d0e62407a2b2c0c501b617f40d186c72036430414a89bd0aca2c8c21392108acb036c2fe86c70006068c1db859b0aaa484205dc32d018a036c2f185d90bfa068c08980bb052a0c0c49f89b502860acc15f86c7137a3b0421284290b36154c90842bf856617f42fd85950b1e1d1c1ad831105370cd432640bb81b615e42fe8003034600142fd8de52182378c36386c309761e642ca858f217a42ec32686470a9209dc4a78a1d13820ca40a1829b018e1d7c75a892f11ce23cc03982f1105602ec459833f18b60afc12c89cf0aca26a2196c0db03460cb429e88210e5643042678fb2904317f400181a30d8e03ac7de472b860614f40d180050bf6128c3cc85950c9a084432e8fbd1f6e12ec3188fb915ee1524902465d8b1e17ec00287990a7a17942ec81a3099e131c25e90cf21c6436c2a4894f143a3274549453d81b6000c0d185fb0a7a193410884e51f6603ac0d18fb301b617942ec8579000a17ec3cc858f2176131c25e8631217242f45a2865d0a92102c438894f143a27048c8832902a2188c5b044e58422036c181829709ca26d40248178865b036c2fe81a3000a17ec196810f02a614f419183350e56163c3a7813d203e403c182829713691cae35580db0006068c07583b70b363e3c7d98fb50aaa0a5c90589bc8a7b1aac06d85fd0006068c2ca8b23084e03ac9088fb3052e26f20a9c0db0bf6054c10b8989132e1acc6b7898e82a7036c00181a30bf63a0c326859501d5043e02480db0bc6176400181a3000a17ec21280790c8e0844112827709ca403c7d9815301c6163c08744e581b615e414b89c7127e0cc40a887df11e20d1c182862f07932084106432d8bc6176400180050bf60cb42128079042208941e48a990c8d0f2606d85fd034600142fd83c91f7a3e3c36387990b1e3edc09e863123290f2606d80030346001407180eb099e163c80d810f827204f41ac810f06350cb606d85fd034600142fd83c91f7a3e3c36385950b1e0cb21e4c0db0006068c00285fb01d6133c2ca858f20360cb632682e9827a05e619a8322828f260c0db893881b729f468c85fb1106051c70b83330bfa036c00181a10d820bac67082aa828f0ba419683091a32164406d817905d20cb43988a0914fa253c0a3800512b604f449085fd1646220c35581a1190e109c0db84a9042e3ffa196ca7d1a321644490895b028e001409e85fd1646277c20e81a1042e350a174c921028e001453e8d190b22256c09e85fd16460684174832d13be085c20e8d42865b068410b8303210d0ba60d082e882f3051c0028a7d1a3216444ad813d124206844aa89e5143a04640bc8a270e6e0ba610b900c82f3036c5078d190b2228740028a7d12b604f42fe8b2313ca255408c8c870916285c44186c105d617640d086e3169a1dfc14e837b237603d20a3c00514fa34642c8895b027a24842fe8b2301b6220c36085d90af2051c4aa8a0f13ca28741968119029e321c17487d70a7a122c39b92e7142e289c371877f053a0cfc0bc8968828f29f468c859112b6) (ReplayFast.packedGroup 6 0x7f417782ed0d86038c0a8c151052a0a7c88b41519fe20a5c7e340cb8f1202ec057832901b615e42fe86150c2e1b0c06589f102f2077c47688ef11e24c3443287df046227e42ca8a0d0c8a03344ca821702a108c63ef8329032615e42348891046210340a787c70a8628342c78a1a8463013448d802912660b5496141df8bf609441a38a0d0e4a16542c78a1b0e620a6c4f14179815e0ca405d81db0bca15e42e8850b0a22146450a8a0d12662f542ca8a1b13f200a448d8179068e1c9439889e31b020cd40a64179809a23bc47887a310ca1f7c05c840d029e09843188119072d032e19485790006001445186af03be23c428b851b0a261f7c49489eb0b2a27a40148073121a01343db82951da102be05d80db0af224fc0bc8955015e180430a861712a6251428b81de815f02ec0bc80cb0b1e253c06d893f12aa0cac118827b0af2068c0d081fd06fa0b2c17782ed1b92254c48f875d0a3602ba065c95504f6036c49f85e30af217f40d181a10d8e252c16d825112a623b416b8513261a077c30081fd05da247c065929e846309ec06d893f0af2068c0d0838503fa180430a861712a6251428b895503bf0b5c45186af105105e606d893f0176178c2ec85fd000a17ec0d089550c8e19242ca8b230b22107421282730d8e252c4a782270d660cd43a7813d1286218c39883032241052e7e782971ff1051e18c89df0a9a152c7ee410f852a0a7c0669105224240ac2a68a088177036c2fd80bb028e16542c7810f0296271c49f896f0662064c0ee81df03c205e4118829b85360532118c0db138e1e242bc85fd034617ec39287470eba0d6c47788f3259e316c1188999049619443358683138505e606d893f06fe0e1c0a681538622044c21b414b821e051c2c785950bf600143cc80bb0af2052c0ee81df03c219342f285d90af217f400180050bf60cd4191814d009201cc392874704ea0d6c18d83110c8e044c09c8153052a0a5c1478179029e2a4c3eb87db13f628744349265057e1a6c69d86cb0e2a1c2451242bf8ca219ac33489af057e280a0bcc5fb0c8e17942ec857912aa251c4a7875d11ce23b4434926502f21a6c328866b0cd224f44a482bf84660bfa0bcc68b1a761b2c38a870912a5054e2fd86470bca15e40d1815312aa251c4a7878906561d743ff81790d16092c49e82350462382493641798d36440433483e91291054e2fd864703260ca40a787df245223c41a389fb143a054c345866922020fa450141538346092c4d782350462382c936414b8bfa17ec4c189390656052c6c08335029a1c943a3875d06b623c418887df0226053a0a6c0051cc5052e024821702f225aa087c1470b1e02ec06d85fd000a17ec3a7813d029625bc4c1893912e625f408c8731205e0a5414b810e829717ec2ca864d03be07742c780db0af2054c0a589c7127e26d4198814d05f20afa0a5c1530b2a163c0ee81df02960784002813d0bf617f43a787990bb210e44f2894313be275c19584bb052e132c7c89023205e12f42a390248997250c0018005022e49ec0c684cb038e2672265c9d71286000c00285fb05d20254039890b009a191c3458ecc8977064c3c485e50af2000c002875f152606dc4798049009a045c62d890b24f608c442a8095133910e6002858f027a17ec2fe874f0af20c7c15f829706060c1483184cf1f3d0afe002813d0bf617f43a782bf08721e240a6894f0e621d7470c934e829b1e240c9926d0ffe48a41a38309029910e64aa8a1d032604643dc8d952479054e2ca858f03ba077c0a58005027a17ec2fe874f0f32036c0a989c712aa279450e8295053e0464811902f1112151c25d902482a7077c0ee80050b1e04f42ca80db0af21e240a98193066210e44da89c102321cc41a3902f11e60be462d44398f1207840ef81dd03460a5414f875f11ce23bc4798869259e316c11882bf13be275c4ce82e9015209ac328807d0d06278433689d905ff168417ec46107d210e215fc2fd05fe40ba0a9c0050b1e04f42fd879901b624fc4a1894f052a0a7c3989109205e44842a484bb2225052e2fd85fd0e9e036c2bc833f06f60c8c024814b02a61e2415f893f1286253c1958295053e1cc470c934f0ebd0afe3c480db0af2064c198926d0ffe48a43af8347029e0a7c18489b482a7001409e80db0af2271c4aa89e5143a0ca414a81930232365491e814e8297001409e85fb0bfa1d3c06d8153138e25544f28a1d065204640a58dbd060a36520a9c005027a036c2bc8789115a24fc4a1894f06561cc43ae88f318b638641818db8828f02ec06d8579000617ec075814702a60afc507894b12f226f40ee81df03c2069c14b8fc7131e132c3f68a090b22191c34584e984a63f22265c19306621e2419a832d022605343ef88f106f20d1c19f8d72865b48ec18889cd06ae07144d242bf82a6051c06d800301d617f415f8e511f82129c7e2849f0aaa154c1598fcf0632279435989b4857f054c0a380db0bfa1b1c05d85e30af20a5c4e3893f12de0cc435689c5039226cc0f192f10dca26fc36589c90a1216a414b8d11042e13a40a887e110fd054e0a380db0bfa1b1c05d85e3053e271c49f896f137a1ab406484ab095a271449281e505e24c5438f8b9d21e6054c0e48d4682a7178c2ec85fb0422085c32684251db1051e05d80db028e054c4b78939019a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17f43638429057e02e450786af141a252c0c9832b0f1201242f185790bf60cd432382db12f20b4c19681130ab6053c18987df067e0d5c1bc822b1349077e05c804d0346068483382991f41058605c804d0bfa127c2aa85530566057c4f286b313b5057e0d082d482b3036c00180cb01d609442fe86c7017201342f185fb034205642c8926f057e283c4a584b30f120cac35781930646191c506837b070a0cd416d872313b625e4300868b05a60ba44d2834304b20f8a0acc0db0006032c07585fd0d8e02e402685790342166c203815902be283c4a5832b083a109c0b08fa91af63e9a0b0c0b9009a068414c907d20f641e43188b6c82bf01340d082fe82b328743598a08819717f406d86c70172013400185fb034216641db815920f2424414c80cb1f4905662fe8593093e000c2cc83b701b61b1c02681a103be057c15f89f51412102c0ac82511d5d05662fd80050b261664201804d0bfa06840b0815905ad094605c804d03423a0414c8ea682bf17ec2cc80cb84a2057c06541df8bf600142c98599080617f406d86c7017201340d0907b213a0a64323864d1f4e09dc128927e8173013406d85fd000600142fd81a101721b1c4de81df0b32164c1db84031382127c15f815702be0b5e68b8d4283bf036c05c89bd0bfa1b1c0268003034203ac0ef82d7064a49bc2a982be864b02e406d800301d626f42fe86c7009a068419242d781b6000c07589bd0bfa1b1c02681a105660b5c192c49f0b360bfe21382be85af013400181a124de155415f41df81b6000c05c80eb137a17f4363804d034226d40ef926f057e154c2aa82d5a52a0a8a15fce072116429c2568fa88547068484383032019077e06d89b5127e271c02685fd000a17ec0d089c1027a1d3c08c8731201902e602680db0bfa00142fd81a10b1e165c05c89b503be04f43a78303060a403205cc0db0b2e24fc2ca858f0bf602e214dc5fd000a17ec0d0813d0e9e350a128c0db000623a2118c01d1e95077e4da893f138e17f400285fb138204f43a781190e6240ba0eec29f1d09054e2a6830913bd032e191864c8173054c326404d81b615e42fe8003000a17ec0d0804d0282165c2cc85930d8e0edc24f84030c8e193413b821124fe01240ae806702b2032c4de89c1017207740ef84a91fc615247cd41dfa252152481c41dda21e452c827863124b902e6026859901b615e40a085970b2617f436385fb0c9a08440d0864704ee49fc024815d00ce056406589b9121211b400183b70346127c4de9211138e178c35689c505b625bc0ee81e101721ecc43087c7081e26dc25384ad0c263fa2065c5fb000a100c2fe849f00060edc065829f052e3f147e08fc31f2215242538a08819717ec00284030bfa127c0bc81ab0196443c14a8fec8197152406541ab9f360a5481541799fc60a5488240cb943a28244fb891706561d7c23688ef10ca1034207863109523f2c7cd8af7060602ee40680af8fa6047a026c04d015e02ec06d85fd034617ec0d080cb0b2a163c323864d04f6054c0bc86c305de18540fe41538bfa17ec19a814d0e8e0d6c0a9417981b6013405785fb0196165405d864d0422163c4e080050f32271c0ed85fd136a1d3c09e81190e622224824902f0c621fbc0d540cb815e036c02689c70176178c2fe81a30bf606843638e51137a05e413981df044e043c1bd838503fa032c32389b905b6185c34589c5136e092c356839d1332433c11a913c8197036c2fe8b230b22107406541df81b626f42fe86c7138e178c2ec85fb00921094323813105b6077a0bcc0db009a26f42fe80af0d8e271c05d85e30bf619244c4817905b6085c0efc925138a03243568a92821f0684139810e82f3036c02680bb005e26dc2f18029121211c44de85fd015e1b1c4e383310af217ec324898905b6085c10989c501721ab46ce87b2828f0684087c335044d032e4e085fd000a17ec4da874f027a2864910404d815e02ec06d85e30bb217f400285fb0342013432386490b2a1644212841d04e6089c363833501961d3c09e810e8263000c002802900e5032e06d85e30bb217f400180050bf6068432386490b2a2c8c2c88425083a09cc11380eb066a1d3c09e814b0632051c4f289db13be1acc431404d815e02ec06d85fd0006068c00281a104f6032c09882ed005e07f44f980290c02185448e8a250d8611c428b8179052a0a7c0668a0f0b2a27ec039804d1da105e616b891d065215e40bc870f11a248a43db82a313f619144cb41798f1624741948579000600142fd82970d62283c3cc85950b1e27ec0398a1d009a3a1476488d5097a14ec7654131815e032c05d827b0652036c2bc800303460684071893505aa031c0bc81fd0c021854512851b02624a7c3d0868b25f2085c46c89970e1e191427284e90a7905e605780cb126a031c16a800301b6038c05d85fd03460e1417082ef13a22894361851b02f23f2c7de82bd0f4a4bec38541798a36031c16a83290af217ec3588a0f0b2a193419180490f41032e05d827b015e036c2fe8003034617ec0d080cb0c0207f41be838505de0bb436180e303be08c435786b3141a16542c7864d02f2373a118c1a1152606dc7e58049042e044c18182270622262a0efc5790bf60a7c06380cd125616542c7864d064a05e60248322819702ec13d80db0bfa000c0d181a10196) (ReplayFast.packedGroup 6 0xd343698e2d24e923a63c385a90da649d2473c51f0a4236c2472c5bd1159236623f839891ab0a7c8df81e115ba2312448c3990bb6177455f86a711211046208839891a31a7c36348bf8d8232fc36448ad8d3e18d43a348a387fa2f541e0489189ee1282444c43d24f1220e27a84b90731037e06f91be910313cc281839890ff110420048698946126a431c4e9184e0cdc0b548618c5a327a42ac4df1b99057e22a815e908b01341df8df116920e6235ec7bf108a1af2429c59709a50fe60eb83f903a920ae0ad831a905316cc2b948278c5e2962410c42103312066240864a8fdf1a9c91747ed82da137c07e47e1808629023eec4f90fb712843ebc49d0eb70f046f885b50b1e2f12257c75b18ce12ba20ac03f0829107e199841e8f7316d423a83988f6f14ac38f47b5801e0f7e92293150e96495428e85950b760f7c1cc4283894e31d414b83a516ca2114412889f05061b4435b470585322ed499a44b790e2216468f43b786f60e1c1244149896e1c1200ac81326ee16d4210801511b605241db852524de0e623d9c297042e34423d4c6fd271d1e9610b8dc08ecb08d4429473f85be0b241bd82ac898f102c68141299be20e640ab84d680bf0ea4084812924ce120402f80c3098e140400c81091a4200cc0c380bd098d155e2ab873f0732120c33945418b3a1dfc2a0876519411e8662682c306c603d23ccc10901d2039466187988f372a34074479986760ab23afc387071a0ab239ec00b02120394074815502460ab416f80f48e6334945b8472f81be1ada395d36701c91c8e5fb849e8e330f046f888088e2b19ec1e08761262d1c3e68782268dcb1dc431c86748877118c21d46b38b6202343308c428d6348b440c823e8d5f0d2c2d7817c849f0dec1c3824e8d5b16d422e468386ca1dfa336c4b9257d0ffe1ff8001076d19766ee8d7f05de48c491c45d38c6647b22d5c501182d16866b0860c86ef147c1cc4373a6d60dcc1bb859b8f524a7a2ccc7b50f464c344458373020915e6177831a8acb1a84261849c86630cc441345598326163432983468a8709ec30b8c1c8a7b184c65d453b8e2e0e621a2c34502f5145e0c88467010616bc3de451387322d54148419b83361b02274cdc7251913962ca84cb88fa0e6225dc52f05e21c7a21dc5a7087512ce7268f4288db0a2492944619bd213ec224849b0f322f1221cc73d041e1d8411487c8886f151c3188305184a124443891912342326c10744298a5611dc1cc440f9346280432c8a04881b000c0188485006d0f8e79591d31e8d0bfe026800305de0b9417882ff0bba2bf407c42ff85e20b9407c83e305e20b9417f43e385e20b941bcc52101f10d0e2808398865b16f43a3432992da069c4c342ff809a0bfc1cc432581f20bfe2df80f483bf068c17081de85af09ec02681a30342148c17683990d2207f216ac1a31a810aee3c68267106103560d080d505550a6e07e80f706aa4d6a148c50107810a362e9867284b3147c280825187ae0e62112c04d077e13c45aa41df86c20b220b0c26d0491057e221839882b3068c07b935d01f9053e2fe849d0b66127a0a6c5fd09ea0f042da84a0826308cc11a8144822f06840d1804d0006001401482ed021a07f41cc827308ea01d206dc5fd03421b0415840cb800600144ef811724f5031e23e847f0c3502e6947818c809b17ec0638595009a036c326404d818e163c0658131029a054c063858f23e612f42fd80050f3202e402681a120f63e9c14c909c829b031c2c780cb23e612f42fe85fb0e9e02e402681a1210e3ec414c90b6827b279c330899c8263031c2c780cb23e612f40028597027a02e402681a11ffa402414c8f8c81b717ec00280c70f32165c2ca858f017217942ec85790bfa000c19a814d0c8e0c8c3928747009201cc1ad8311022604e406d8dd7026225244aa894707d2168419588808263036c0638595017215e4194814f0fba1f7c43288f1068e27ec50183e908c2103206dc0c70b2e163c05c8579143a253c1958b80819717ec00280c70f32165c2c7804d0bfa04f43a7829b02be277a063c04d01b617f400181a10d8e032c07580c70262394415f41318172068406d8003019603ac2fe86c7009a05647d680c7019a127c2aa85530566057c4a140c7818e08440b081a101b6032c2fe86c7009a05644a585e5000a17ec3268591164610b420e8a09214e3abc84e854900964024489813904fa05fc06140c782c202e40d080db0006032c07585fd0d8e01340ac8fad1296031c4958a0f21060a440d190730af2263c3af8e510c8a23c4848859b13ea1f7c0988eaf0286102c8048559213904c64a58049044a04c40a7897902260c0c19689da82c301342fe80db0d8e05645078161131e06848418003019603ac7d680b9051a0a446ec8dd5034641cc2bc85fb0ebe191c20e88f30b222c8c2168df314120a6c179814718e6095415d8c5a82c317ec5a1415982c2032c0ef8159085a166a0efc0db0006032c07581a1009a05842fe86c702b210a415f80b90a62077c4ed825102be155c12c907d20f641e4318920884b30a641818f8c84a302e40d0804d02c2036c00180cb01d617f4363815908520afc507832b0af2252c0248113029e1f7c47881df13b614c41a3872f060a41f44658fa283bf000c002816102b2032c2c8807901b603ac0ef81a1009a)) (q (ReplayFast.packedGroup 6 0x2a6c0cb826a861f09d4061831b00860bde1b380aa85571f940ca8c7f05560bdc1b382c901f10bde17b8cb314d232bc65b8c0716f21e342c6830e85ef161c06482f714da33046588c0916fa1e24187c34f0a2d0bde3c682f714aa299c5228465069e023453581950b4e1ef217bc26705b22d44239859a855728ec58b8b11162a2c64589826b88e6088e2d38124843f09ac1118a4917662ebc5d88bad0b1a087a111c2ab044611c43c483310ab223bc96783cb177e169c5dc42ab949a292c17b8a4e84d72b5c56a8a3515b22b6c56f85a708c6065c34b4223977a2f045dd8bc90b0e087e2d385c6843b28bc5148a2d14560bdc51840e5804e47c4468869f0d820bc417587210c6a191c10e874f07e6004e468807b06721a7c36082eb062e178c111801300de0394155421d836e1a7c36088d105d6009c39085db173e0d6c3c185d111ad06de34f86c100f6009c8f882f1036e09cc13a8038836f1a7c46886c105d601ec31a8027173e1d2417883390636107c48b412d825a31fa013c6350c8e234403d83390d3e1b0438981b7004e0874212870e843b234434f86c105d601ec31a86470e2606dc013833906361dd43a4830f115a157c2d98776836f104c20e83990ac21dcc456402780f60dfc34f86c10e2618d43238027084e108c1cc87730e9222b42b18e24804f1a7c36087130c6a191c013874f0e92385c2db87b90dc620441dd41258a121a5a013c07b04d61b9413a8273043e0dfc34f86c10d9618d432388d106720bac355821d024a05b42ff84af009a0314188842f022611d423e81b70dce009c07a80d50d6506de0b680050146284c4d389ed13fe24544bd865b0c0e02047bf4125843a18d4323807b043e0dfc46883390d3e1b0417586350d5617fc257804d018a0c44217811326be11f42ad81b7065e1b8c4b2812512990cbe08986ab115a0cbc09687568ab7013450b8969004e0cba10ec69f0d821c4c31a84df0fbe08742ff804d0e310876468807b06721a7c36082eb043a0aac062935f022609ac38986350d96191c35588ad065e156c09687b90bfe1d5c359c7ff036e280c51386b3135d1ffe4ab893d0d6625223abc969036e24da2c2c5850ead1a5e3c485850d2d1f7e03d837f1c49178e2f185eb085d1dde175869f0636107c1ad88ad0df21c842f18e2a8e3709dc34d469790721ffc3ab45cd8bb216445fa453b86ca008a28ac53b0d350cbe31a869f0e9222b42c885b9026615ba0f6c5910b660e6203dd2510c6a192423f869f0d82234428a88ad0b2201ec38b8613073207b42dc85b301f90c5e1d68ca7055501ee9288515115a164446886350d3e1d24199807b0912192423f86c105d60c5c25785cd065d145692886350c9211fc34f86c111a214542c885b70732148438985ff0ba3068c38d4515a4a218d4324847f05d61a7c6f3833306b60c6c34b868f0a2a2fd438984b080f7494431a864908fe1a7c36088d105d617fc026807b115a379c1ad833306361a5c347851507321c4c5fa45158bb61dda03dc69f0c6a17fc02681a300f6137c18b92510c9211fc36088d105d614543a48333095e1734188923b06b203f22e6c563025a0e6429780e4865f11fc188832f126a0d5c3e4451589be1a7c31a92510c9211fc36085b723360e62197c5910b6a496a17bc5a708c61e242ac407ba4a218d4324847f0d3e1b0446882eb05ee01ec2c8832f073216dc3a48333095d0cbe31a869f0d82234435587250a0e14bc2908515067617fc503832f125a03244a6451591a21a7c36082f705d612be9be82aa80f70bac31a869f115a379c1ad8333063601ec2ff42f7a4a218d4324847f0d3e1b0446882eb054e12bc28382f7115a379c1ad831b0d2e1ddc258c399009a17fa17bc4af0a0e234415380c524a218d4324847f0d3e1b042c883990b660bdc50385fe85ef11fc2838591073215842d985b90ac61ee42e885cd0d3e1aac39285110a2a24bc3ab88ed11de23c443d87a30fbe12c41cd842f00920bdc49991fb23fa2a3c5458aab145e020c13080b4926725342ff492f85d632e450b92470a7912be46882a7018a24bc06292510c6a192423f869f0d821aac39289330b220e6429084ae926b1a6c1bf83109267234415380c50c6a192434f86c105d61aac39288ad1bce0d6c18d868f0f061b8c257492fa4a218d4324847f0d3e1b0446882eb0bb624bc456877b0eee1a5c18d492f8c6a1a7c35587250b6612be2ff832f940e285c4c8832f0b0a12ba0f6c6350d3e07b42b185b70e920ccc91d41ed85d6176c4568de706c21dcc20f936d05921a5c0f6861e8aab10f41cc43e187c2329c2948032897b155425e849a9257002c946492992120a6414b8e80924b010c30648078c4e2d8c11d8c3b100d24864238d45154d247e2a58d0d18f51c0601f87008027004400982aa92371cdc332476f8212297237fc6a511ad0bbe369876e85b709ec17782db0e421a7437f491786b203ea2c5c1d903f916261fe8401008a15c22c1c5830b1216142c38b208b13160c58e858d19a1160e2c185890b162cc237fc6330dfe235c0d181fc8eef1dcc3bb8721071a1a6a359c34f0d65222e297852b006d219613d81fc8f8f118c3c385ad0f8d0bc629782f10e411f1e2c18511111621943e34913802e06f2486cfc51f96129c7e0476f869a1dba484ceaf164e3b42479c5a90f0e) (q (ReplayFast.packedGroup 6 0x20e09280730bf61094323407386ea01342fe81a3000a17ec0418645024a043c0a38277073209ac052867700e602a20a3c277028d09d603d851f05d1049603d85fd0bf616cc196410f84ee0d0404182e90006051c01a81a10106191403d85fd034617ec176810f04e604943a4822703fa0dec1b9861a828f020c02685fd0bf609d4240814706450d06041827705d201342fe80030bf600cc01b8481021e0c8e092839885d301ec02685fd0bf611f457a832d073109de041864500f61484291851f0c36000c0d0822300660e1493e408383420dd403d804d0bfa00142fd834104ee0c8c0a3927f06f60e14092874f0e920ba4041848723ea0e6405585230cd20dbc07a42e98cd60ba2041c5fb0bfa1d243a7812500f601340028083080209ac334839909de1e0a041c375000a028c09b807b009a000c0d181a10ade13f416487830d1a1a2c1cc858b0a462cb2040c08312c6244404089a287cb3e0c7b08c751eed0f2e4b0890b010226721bac07b009a000c2fd85bf06ea0f2c1f291f507e6120432343e586ea01ec2df804d081a108c1f2807a8847013403d85bf06ea11ec20f43f38732148c1f9441f89e20e62207c90d095612b4879440d81820e621f9c0c304f22bf21e5c375012e01ec1e583e58a3e0ef21e5c37500f616fc02680bd07310dd603d80ef06ea17ba1cac07b009a17ec00992510c92147446c437580f616fc026851f073211f4241834086e71b8c3c14361888a0ef203dcdf1009a01ec1acca6f07310d1e0d1917c80f701ec2fe85fb0b7217143a341dd925224240ee8ea6865f068471d4051865e01444c643418bf6191a19cc1a306be4d6a19ac35f05a90b660d1836305b10cc6139864a80a30cbc028893a865f0cc4025832e866324040278946865f243c028c34100a224120a2c04f02890c5e00182ed00650c3e17082e308190bae2f5871f05d504460d185fb08f6044433b426d84da19dc180c4750c950bf617e857d24810bc622380050bf6029c243867685d71a441f2861a85b309b412540858ca61d72041c08312ba02144814083811a020c48342ab85fe068c0d0861510c90a6e0018487090600d203dcdf100f509ae2fd91e2822309bc124407b80f603f206dc11101b5099e0d180050496093413780a48447000c0d181a11a4d01ee911807b06c201340d182c901ee1dcc0b1413382660e6210ec2230346087479e4223834608cc11d90be843f001405e80a2843b08d47a941b782720c420c9c9e70d9a278a0b1c10d073104ce08680f680f701ec07e4115890e19ca03dc07b0bfa17ec07b82e3004e1d4407b83bf0a5a01340b140278346009a083c1a30535040e0d1843f0882093207dc52f01ed01ee93485fd009a17ec3a380f70a5e01ec3dc83c081cb103c3a986610cb6288a03dc5fb24d20bfc2fe87490df20d5403d864c81ab068453f40cb888e0e6203dc33511660c8a033c0cb023204544b340138d3e234431a86c105d601ec19c801304ee0c6c06a835b115a019c2da84790bfe068c02691a3073101be3b688b90b522592033c01311a201ec13b869f0d820bac19c831b01aa107c1ac80e500de121c18b835b115a18d403986450d5617fc25787c90e1e013406292070092019c28a87110b0616cc07d8945129624f44a489571282253434284630a22198447940fb83262a4c50789f3140627ec3e38a2681cb234403d83390d3e1b04175801304ee0c6c06a835b0c6a01cc30987c91839035631a869f0e9204943ba877901aa1c5c34a84b081ab1a6c2f5872080e70d941ab874880df1a7c36088d105d601ec19c80130c8a348c0028003064601cc06a80f480271a7c31a80130bfd01ae2dc835902660632011c5bd17e5004e31a86470d3e1b0400987170e2203940db88d100f601bc07d860106720bac35580050346041c257861f018a11f41cc859d024a008c1ca806b014e03240818a03144224744e889af010a04b60e2865b1e8901ae0d0806b24f904963a785b70e91040e392812d11de4b3c081891119462802081c725025a23bc96788ed261a040c0928267043904964a88a131232282c0c984670249040e19c8c7f01aa2a1c12a821d1262284c16c8102843b1194344412d947a16141988a09025a252a037c7170c0218d4323833905d61a7c35585f50bfe12bc92480c5009201ac212806f0ef61d24011821f152624f44808949043a254210fca03144224744d7821d810a17b2072c69f009a235c07241b788ea1ee440488ac81f71a7c36080130e2e18d407d85ff020f18d4323804d0c3e11f457a88e5073103ee00986010d3e18d435587250bfe25dc4bd898312f225fc23285a7024a16141ba88ef259e1a22072c6350d3e1732064d301004f0d54164402386ae008a009c6350c8e234403d83390d3e1b0417586ab0e4a009c39082f1173e47c42f585db0a0e06dc29d80e5002610845858c7f061e0324924821f0ca234ec3c1836101f5032663f826b043a065411182ab0602041c2d384630d2e032453b41079652041c67140c9832a169c34b8b3d1872161c064808506e50c065998cf1020f041c3e68346855729d45978ceb19d2337423887890555088e16c937b08dd087610e847104462a0c5588ab3155e2aa43c682ab8b4e1562111c471032e0aac55b8ab504462ab2155c471060109ae63f82ab043a2a745518a9f1542) (ReplayFast.packedGroup 6 0x30920a7c27305f5051e00783e0825b14ac94c40b586a602d2092c00f0375046e31b872c822b010c30241118b6a4862087c00d037503ae35287dc81ab171469d40bb8d3e2fd2054ca7b0f3a01b203dcc5903a901d697a8007006600fc9b44073852a3cd2034c63121bd01461b1835d01e9012e18180bb041d00ae015807b009616cc472404b805601cc1ca402b809600ac1ba806900a21dc40ef80f480a30dd40258069028e00ac03d837500960144034812500ea148407a836d004d01d602680050bf60e6404080d5034601d2040c447022a02a2034c051009600ac1ba807b009a068c00285fb0a4601a401480a9024a0b5c33a807586ae0582034c04b005601cc1ba807b009a16f43bc877100d20e62028c07b01d6014428f852306ea012c015807501ea068c0d082e111ce07f2028c051009a02041cc40eb86ea0144025802b00e601ec02687790ee20b5403480ea80eb09e42f740698bf601a4349826c80d30b5460181a303420bac0fe404b824a01ec025851f009a01cc2fd839908fa4702025c02b00d21a3c03a804b00560dd403d804d0bf603ac065c5bb0b7a19ca03ac06906fe032c0154069805601ec02680690a4601d41bd81250732032e0018035053602f4088407580f601a4291802b009a17ec065831b0ef2043c1cc85bb00e9043e01587790101035633a84790cf5032e0858068810300ac03985fb0d1a0c04339407580a20d5c33d406980ea012e03d8003255500ae040804b071a0df401582e305c20e1403d81e300e601342fd80cb00d2192c34d86210f964952034c1a304960dd403d804d0006001406a80ab018637dc57e806915ea06dc02840d5809a000c3e580368197012c01582e305c20eaa063c21704a50206025830f0055012e03d802b0dde01cc02681a301020dfc164850301e213cc1cc80030bf61a64025864b08fa00ca040c02b0bfa17ec040831b06aa1d2205ac5b102f902060d1802b06f60b2403d8503009a13cc1cc84fd01e217f42fd87470e920c342b78081090211f42f74081834600ac164807b0a060134279839901e200142fd84010f9611ec2f7407586ea03d2015c04d00f600ac03a85bb00e60dd407585fb08f2192a03cc10902d501d61ba807b005616ec026847501d500ae039837500f601340d180050bf600ac1268267014a0d5c02880eb0097121c40c402b80e60dd400281a1015600ac089807900ea031c4c3895d1346266c4838191069616bc233826102f61fa497387a3016a012c49e80f50102266419382cd1062352c69e82971a71031e03c802b16160dd403980c705e6001405580cb021d031e00280ab021e046c09b80c7010203d2063c9b503fe2622040c33b065d01d603d804d0102014403a4083846a3d82040c375005601e4089830d018e0b2c17f808101060352065c0cb000a02ac10e8a4323a50206179800506ea02ac0158b0b00f2290c040810f2325020606382ff00f200ac0028375015601cc08d898712ba268c4cd8081135a0ca419385af0f160bb42e489228237087414b80ca81ab00141ba80ab00e626644dd895f136626244e2810f03220d2c2d782570f16498497382151061031e03c802b022600141ba80ab00e6068c06a8a8704f209f4063811b0196043c14b89c3137626cc096896e821f068c0d0810f1e69032e0d180cb1f05046e4c3895d1346266c4cc896d135606441a585af059a0c9c15d92e702f5031e0d08f2d043a0ca44cc408180e6261c12a825f04c62a1c4b689ab03f6481a03cc375010201ec026812500e900ae1ba807b009a00ac0288079010201d603a83bc80f301e40158051000a0dd4055807300f601340d080c71e5a087478c898712ba267408d8217135239b49bb87bb0ade0ef42418ad0818f00ac0028375015601cc063814f04ea261c4ae89a3133616bc1a581910642068c0d083031e2e3c54699817b0572084c926427583460c0c11a8f16829f26744ec865f046a068c0d083e2818f06847918f351f060c0c14b8285131626748e2820123b9020e19780f480f301cc3a640758a3e12141cc405180f617f42fd85b31cc100ae1ba807300f617ec0158083018e049432580050156000c0d0807500f247d404080511cda39e47348e67116239c203ac04d0006001419b8a65062205a41be807501aa121c1cc851d0e0d031e092802b06ea01ec02680eb0342120423e847f01ca0d6c1b98311018e1afc1c383850b15020e1ba807b000a17ec20084050e82020c072847f03d900ae01583bc81d70e64041c52301e900ae039837500560e1c19b827504ed00ae03d851f06ea01cc026831106fa0dfc06a8083005603ac1d484e5029a134a075c37500e609dc06b80f480570014039804d000603ac0748169029e00ac03a414f878600141ba80ab00f6137c2fe806915ea10ac040849f07c9020e28f80050156137c02685fb02ce09dc203847d15ea4bfc1cc8a39029e0ba4041808085d33c8c5218f6d10ce3dda13bc0050156000c03c88030102014473b4083805603d2039c0730106030403d804d024a107a041c07b0006020c291851f0065051e17080f480c718c4031410f846a3caa065c2351e8d02a6052845b0195020e039804d000600140928399010611fc54c84830d1a1a54054831718a102a6041800300e600140268125073211fc0d181a115321a3434a81fd18a1)))) (q (q (ReplayFast.packedGroup 6 0x9344d444c1805601342da8572829b00ac02684c1029a15cc26844c180560404159902309820c8c4ef4259809a0ef412c83c089a317f48c444c180b20c2481142fb8a8e153481240598056016476a84d105f64ddc2da881285f700ac81782fb0982444a268c02b205e0bec88980591daa01342b8881309832b1c88444b98bfa4a6c27683df817203da17dc1a30056431402685fd0bf600747ac814d23120ad42b940598056130487e874b0056130487e902f080e00ac25c81a3218a068484380030bf60f7c88c801d16763d643fb87f3056a1ebc8d991912212016431882fb1925130601581a3218a130400e8f59009a34945aa84ca898313040d1802b218a0684843804d0bf600747ac8c691a4a44245aa8631158649543fb8b3b2231130601581a3218a00142fd840b2212100400e844d1eb112e60d08217210d02ee45685c1017512d6253872e896711e424185e0893b0c1c142434188820d021d7c23b046a3d02113c3af044d121e32882350965112e24380a687fb18ec2008403087e09f21e7c02b0fdd0f367268f76875f12d41e783ae844f0f3444483fd0892089a1e6c3b90bf2127425a84b9077e0f346848398876b006426083b4887b16442ca849a883b0e64290852716ed105e260849a87ff128424d86a109b90ee61ff84f509d60f6421e83b911060eba1ffd27909ea13ac1ec888304fa0ffa1fec88904fa0ff21b7c7e106de2e52209c80d0f5e4672208c02b18dd0f6620b8410875b07841904381808a07b431b804516e210020f6c637083a104c0f68a3886331a5491b4255860a201a124c04310fd089e3368398836708440cdc6630cfa492a096cdf107b20efa08dc3d30759032e00e90d280cb112c1e084f10a020ef430e80cb09060e6426f860d008a175c0a7851109ae18ec20e83fd114614c42c9811b19c20194096849310e21f3c8c8864d0a5608440cd83812079066e8fb85571dc504b67ed85571f25019626b844b078213c428083bd0c3a032c24183990c7610741fe859311463384298868f124a175c8fa84df0c1a011400283c3029e1444393812d0336089c03284d0825b137c347848919f6043c3268249025a095414481b3006203fc2ad8af90ac63e447cf83190509158e51f85571f9d156e2548ad289a33fe42ab8f9a84ab1b24354422789061b243268255044d066e22583c109e214041de861d0196120c1cc863b083a228c34784d10bae2e7c2ad819b117e089a2adc4d708960f042788501077a18740658483073218ec20e83fd0b26228c67082b08aaf152c3178309192a2f5c4388761232219ec1fbc2290f1d06463178b1e829f112c0a783bd0ed2147c31d83fd0a0214ea0a7c7590a22135c31d89250c1a01141fb85570c9a043c108814f037e0a240c845598a2a1ce20c8c19117c2497431781f79efa007487241919e3e007480a414f8aae18ec288860d008a1d643b485b30ae20fdc326864708960ef428f84d1021e33ec2c7819103ee053c36485588aaf1834002863b0bfe14443ac85570ab3187435445578a22183402287590ed216cc2b8858f0bca112c1de851f07ee00fc002863b0c8e1934347822704aa22fa2a8c01d20d9032e288844b0c7619dc33980cb0d0509263bf82490cf509f62ae827c8a77107420983988a572bec28bc309060a408228ac8c9112a337a288c44b077a1da428f863b0b4214441fe841d0995144622583bd0ed2147c31d85610aad14261208a370635140e7a58233217113ce75784a71d51132e1de83c10a02132a277d0c909cb00747ae44d780021832268c44b0c761a2c0658647082610741de83d987b20e62065c63b01961da225bca7b0963085c8f3879d1a010b960f182e50f6e0efa257c7a9263233b21bcc71f09760de2246c3b5254a0eca139c2730af112162a484b7091911f68698547219111ce00e8e7288df00747374465895a2352231c10909ad11464908886888f33944678c14888b0a24207c00b081a31e4269859724c506760ce81db081d10ae4908db2884f23243a2442382121dbc01b8279011e07f41be82e72506038a207c1d502120242206c00b265509be0848e35035d0246000803700620244137880287e72d3461883c086e301141b843e5924217da1f1c02b09a10f8614b863118ad0eae251932a8753380c67c87a4872b102c318838f1586076c40681d504521e921c7c63108162b147014375a6ca038a1b9c00914bd0dbe24081ec86db142c47443638d8e19342518e5c86b718cc58d41ef83de075201ed351008200f47354357886a08ec90e434b8dfa17521a0c45107310cee1848806865f0074862432d98da42ea194c01d1e410c9e00e90bc86470c8c889854d21fd0c8e2a4854b22110c8615e85de862314149064071857a01c2187c62f0c6244b2186c8931995080e1018b5c860300b45b7912685f7046410642eb9b2e0912174cdd301a50b6e14a8d8685af0e3c92242bb880e1a1a14dc01d1ebd020e14d80831e7d0a6e119823b219909f62a8839884ef00ac95742758d861b1c293936c84db1bf43408c1484c714145d08d21021209862e180b884bf02749a24255870a0e1c29e8613252d092e73982171e65084e007920d07a647442d5420f86a21ac20efc1950b3106ee92c8012836f1aac20741918d160b6a0bdc4ab0e0905ae3168e58817718d405d41618c5a) (ReplayFast.packedGroup 6 0x17f42608ac903da04c44ef40db8a52036a076c1a3034241d411a90b2817b1e2c14b828f190502de05291cc814f019c00180a7012e0d7c07680b705aa00c205bc02b056602944ee8003000a029c07692810a1e019c050899d06be30344f383510b52025c485825b0b8601f402685fd0d962d7c21489d508e202dc3d881df11ea21f43b584e7091214d42b889de814f029407b810d00ce01345aa40a5814a16cc2ed85fb009a001451c80a709ee07b2053c02b056602942de89e700ce01f400280030b7e49ec05a87eb11fa16ec053899d04ce0d744e583530b66277c2ce8059057a04443b540a580ce01342788399017a00ac159813d014e2674033804d0006001405282d901de2bf209ec04d09e2040e1358398814f019c02680050452029c07980ab0f960892053c22900ce00ac15980a7124e148c077804d000a02ac10f85bb0731029e01582b313960d24114806700b201342fe81a101fe065416780f5064a061462f89e70f0e13c41cc80a7020615cc15e81c513be25cc2d1813109fa1bcc6a18235045648b447f8c5b063a0854139898a826300ac098823522e2153482e4131846a456a081c02b0566279c1148067009a068c053857313be486c09e865913b211e44f040a7800a17ec12484410902029a046c05900560c0c643406780ce023402681030262098407b41318b76107a081c06723520232033c08d00ce170c1e6406780ce04c4046802b009a17f40d1824d0ce2040c22783990a4614bc1ac40678262019c046816302a600740a2415380560acc02681a3133a0f2c119823b08f6406417d844f04b2277c1cc90150a4614a40a9416380ce023402c802b056601340d18f291e2e0c144ce82351e46113c21f82fb073209644ef85230a523c7c0a9c9dd0916276a098c067011a00ac15981a302a6058c4ce81671e2e08d40988f2282cf054c01582b302c6267404683cb046611ec0f684050941058e015806707d5054e04681a3026209320a2c0590056068c602413188aa110c2504067811a016401582b3009a17f400181a30606054c0b184c10942277c23d847708ea27541d989d70806019c4a1813107960edc0b380d7093e49c44ed413180560acc02c830302c6023426089df02a6128423d847913c211dc00184750766275c20181310ca2001493d85a500ce250c2be890b04d21e340cb845f009a17f40a2898b067a059c0b480d70092127c4ed92ed244212949194131921600ac0d1824d133a0f2c041828d081615340988f488807054c1e6c0ed01de21120b1c08d009a054c2fe8163253615520b1c153009a12540b1415380b20c0c046802b056601340d180050bf6176c2dd85b50b8610144ee89df00ce250c0a9844f080609344ce83cd0916276c06b84d5083605921e6c1a3090e0f320a9c02b05660164181808d0b6a277c20281ed0972054c2a58c128973023420281ed00560acc02c83030b6a277c00e8f730a9248ca250c04d02c50bee2da82fa892b00ac02680050bf617742b88de8880b17f460043eb80b2068c1828f290523007480f408d8522023402683bd0c06094217dc02b009a17f42b8929b07310a360d183af1ed909c601582b313be1db4088c72913c9023601582b30006068c00285fb02220234138828d0cf60fac4ec927b133a04f41fe89df243600ac159823305f50ff6015804d0b7215ca146c1a30bf60934028828c87d709c408885fb07d619ec1ce4271805630f407b8b4d01e90236088802b0bf605b407b80f5043a2d34138867b011a0e741f5c0590056068c18183052092407c7948235086a268a1cec05900560c0c182905e84e3068c2fd824d076e45d41388672811b00ac15989d90bf6267433d813d011a0bee7918f6d02a63e1a10ec02b009a20a20f6c02b0202016415981a31922277c0a6c30318090446015804d000a17ec20281110ae22a5c72941118bf600142028401009a000c2ae8111073220448d641118bf60014202855d09710166015804d000a17ec0a682fb00b208a40f6821d0222100433b867b08fe16dc1cc84b90ae1044602c81ed043a0bec0a6802b009a00142da81110ae212e41fe41ed829a17ec15a405987d600140a685fb00b210040f682fb07d6013401585b309da15c202cc02b0566016417d83eb009a16cc2b8899d073a05321f5c02b056601644ce82fb029a01342fe83c10b6a040c2b88a5b07310d66378815880b301641e0805900560bec2da85fd009a1f5c2b8405985f6053402c802b009a17f400185b30ae21254460851707d604443e58359073b040c1ce43eb80560bec0a6804d0b6615c48eb839d89da0e621acc9a1134a0e744cf42fb829a016401582b305f60d621b0c52f01e90d662fd8005080a00ac02685fd03460ad43b48449077e08741268429135226745af87370efa26c217dc14d000a17ec6f4805900560acc02681a3056a183444082fa84b317f400285fb0e4612820a6c05900560acc2fe82590982053456485fd093e1474015804d034632945aa815f05f735dc10e824d136226a439b899c829b0964260814d00b201340d182fb06b21f2c1f58361088613421f5c059029a0bec12c84c1009a0d643e589ef00560acc4ef84d7086218bc0018c170732145c28e8a09073a0faa1acc4d7009a37c41ac44d784b213040a680590bfa068c2dd84a105f6115c22a84d1843a)) (q (ReplayFast.packedGroup 6 0x1932072c0db0d4215943f28f950c4a2cfa06dd01309f6000c0f080db208a0a5c0d787f123aa0efc44a88970786189430885ff0dfa1a9482340db83c21a842b28f950bbe0c8415b90470dea1be45ce8df123121c4c5f1406780ce0ef205fc4fb0fb502f6552903e816f0c146dd40b58c4e04bc53088a081571a846a440a5a44e12ec31040978a0a2e84131809d1a4102566e68d2106be097c1e0408d89f6043c6e68d2106be0b24040c2a5183d01e60ed87a880e70e640af883e80df000c1b94059847646ba026c29515c500d62948525006500ae05f81eb006100a627d849a800b380c8ea8a808007000c1eb80348007000c1e0804d000a148c1a14005800600a400280f3078100a60028029009a060c20f80f8800b00a4015800500de04e409f833700b101be02680f7006a16cc1bb405986260d5407a403580060ef2013c0731e1d000e01a8059004e0134001806f0b7614848d2839880df0efc01ac027009a1f2c01a842880b30134013852f00b216ec0814059804e14bc026826b073200d60378035066e00a400281830b6a04e201ac0290056060c756806e804f34940468029009a009c0c1839908f617bc35f82ed011a0134014802703060e6423c861b08f611d435f81a3034207f42fd8330804f0234026802700b201bc1cc847b01021afa013c08d005201340018005004e01bc09b839908f211ec30d8035011a01340d181a103fa088c1c3811700f1009e046802b009a068c0d080270b760e6423c847b0c361afc0fe837f070e0c4a013c04d0bfa03f401386f104d62022046c029009a17f43e584771a4a20241cc86f10306041c037408188f60c5a037c029000a16d42e1813e80cf13ac5aa405980560df41c283128053020403380290142013402c87cb01ee14b45aa405980ce0894014c3bd012e02d401481e124aa0252014c0a500ce00140148187170d00a6052802900de176c02684ca805325dc0528081016a00a4033807d00b206841bd837d06fe091c1ae818b06ca0e744b88959011a09fc15e82b90d5e30744b787e70c02184c156926513021aac384406f92ea00142fd840112ee02942ce80810052019c03e805900560be4181830520920fa44be821d07fa16dc1338959130a19441a287a700dd029e9a680e8814b01341de8d2504a1025e014805900560684181929305450256014805900560c0c1829058811b25fc4c2865712ed02060148067000a17ec04a808d015619dc040839d016e0392046c06708ae00ac04b80a5009a15c44d48029012e02940468067009a2d5463c89a5091613c44d340a580ce00ac02685fd0bf60ad45aa84eb1591025e05a802900ce116411a839c812b025405e83c0812b029c033845900ce029404b8095017a01341cc810d009a00ac2fe8b5f01f20d1c1c6812d1bbd02f6033804d014a025c20f40b5805201641818144814f019c0528097000a02ac053804d0732147c11240a7809a04ca04bc067000a020422b80aa812b019c04b81870556019c052804d00060252052c00508f2112a04bc067009a00140558b550a4203ea04ac88b073100a601480a5174e019a014c0a500ce016401582b3009a17f42fd81a100520a744f38095133a2fbc178867b06a20e6422980970a0e130448589df032e096c05389cb01e60d1c4ee8ac905960bfc16f8d4313c6064c05e89b4814f00ac1598029053a279c05285fb012a19ec03384530982277c2d1899d012e242c12d8197009a2fbc17883990a0e0d4433a87870ca201640d181a1014e0af415c81c5245a25cc47c88ff055609ec9328c5b13c61c343858601052607f417389b4814f00ac1598029053a279c05285fb012a19ec03384530982277c2d1899d012e242c12d82f117de194403e804d041e07b4367841d13c5025601582b30052019c05089d9012a242c233807d000600140538339068e0cd494082ff12e6278c1328c84814f00ac159802900ce02844ec829d13ce0294328807d009a272c05380b507322d244ea84f113ba0bbc435843a816b00ac1598029053a279c1a680670142276404a890b08ce065c2d680a50bf619cc3c3865100fa0014241847f13aa10044eb83fd13be15f417e836d0a3227740778926814f00a4040c18700cd00a601582b30102279c01486830b7a0562014c02b056602044f38005000649ec0528067009a267405580a3043e114c22d86691012130461789e10a0e277c12e85a500560acc4e5899d069e0294328806700fa0164001800502fa1f9c3f4930d102e08fc15c81c512e600a408292808103001403380810156029422c80668103001401582b3000649ec033807d0346029c04089cb016a1f9c986835d02b20b2407882ff2502278c28d82dc8103001401582b3000649ec1a985b10ec20294328806700fa01342fd86d30d9e02d44ee89e30fd6148447e8081073216cc13840a7800a00ac159800324f60d4c2d880a50ca2019c03e8c42814b029405383c0816f00ac0028781116a0bda053c0a500ce00ac02685fd014e02dc5af86f90ce217046068367043e0d841cc40b7814e02948bb802b0566029c4e580db016e013408180a50a5e03e206dc02b067e0d3460689e6816f00ac15980a713c602dc49380a513ba272c36882d10a1a019c02c804d01fa028404b899d1216065c076811104b602f41a080db13690446052802b0566) (q (ReplayFast.packedGroup 6 0x18c400e8ced231a3c5426f885923324adc18a8e92811b02f4092808d1ffe404481d805f032640e40798629206e04c40ed807120410236046805f0326058a046c05f0266064c046813d2036406480781a101f504f6318813c8267017c0c9808d0265049609280bc8343076c09841938006346c34f81bb06aa45cc1644125824a2b848128167209e0b9414b8e4f248a0f7492a80f10a0236c422e83ed209a238c74d406780ce0efa092cae1200502f605e81250326402c80e903b20ae40b40cb816720c1065e0f080fa8327064c80b8ffb2022403c0cb81672035065e25382971b7e2aec46141959b7e406a0c9c193206a3ffc0f0902100e2059c81c419380be036c0c5c6310e7222840b387fb23ce20940c581e1003a2cec0d68185266e07fc8ef4185800606120c5d0270ece415206dc63102ce036a092c125030f41440b9c6a7017d049605e812482d307fc0e64125800618d40928173202904960b3805f024a18d40b48631112e47540c382bd052e22bc0d791e91f32076c82584fb0061061e001889723aa409c00e8b3b030b3c648cc8e9682d3000c0b9904e824b000c31a8173200502f602f8167017a049481d816388a241820a2c01d1e4d049605e816700be04940a290391ffe404481b9021057a1d9c40e88c9248a0f7426f93591b61051602f8167017a04940a24153998e1d9a0a2c05f026618c409e9019201e406c141814501f504f68ee8897238a469c0a984a70ece17c481483c3027a076c6b14153a0b6007460c8f24828b076c0b441339ff6401c8048631003a1d0c5428f14824b18a404690391ffe4044079d1dd238a1d9c810408d8c52036c8ee91c501e61ce43fd91dd238a18d411a82530422023481584a7181e101c32640f3a01e406c14b80f32449036e1f29008817b02f45709050817b059c02f80bd01b503f6114871481b72b8482683dd1b62358c0fd8378817b18a40018ae1202a400c8278253204a085c15e88af003a3a6c7cb81331e3d023699a81a7266d017e02f80db058e02f402f8125011903d625582991a9d023682380db056e02f402f808d206203d482080fd208a111c26f82c30782408c0068e4b012a097c7ca80f701fe2ce207ac0bd0436017a06dc0bd233e017a05ec213200240c406d8003017a18940a987d92089036e818900101ea03f48229047011a0b9406d90411242230c0a28dbe81b7023406d81db02c5036e06d862b017905f6251801282d30f0c6b140fd817a017c3178e2f209103d6800903102d2076c02f81d901fa408c04680f501fe04247ca84a9009903d607a8c2901f103f605e805f005a03f20b4c1d700bd02f605e810f00bd02f610980bc82cf000c69140bd817a40c20b1c0fb20450566450889701c2479c44684a30d8a06ba0a9c08d00be24843fb88231132408a0a2c297204504f64508c0f23ce101c0d6821106b503ee253829715761f1205ec0bd01f6400209bc4a30819041e0f9810681f722848f381af0512408c5868f9500160eac07d412f83aa075c11482b7025e359c54841338022465a098cd63254605ba05ec08d017a0f9482240bd83b6017c05e904903aa08a48c983052045041e1ee8d62817b38bc02fc05f062202f201bc00f245600dc086848c80bf02f4083808d2026411c81181770e9616543da904107a6017c7ca817b208a131409884df07762d5461a4131817a041c0469013208e408c0bb84a307a60af496c848f051221bc90f87fb03b64cdc00e8f1d1a9a08d4821405f80061d2c0bb805f2551041e00190472026408c15e9001017a041c82081e10bbe3e54954811187a60442083c7b5017b404c81880bd012e3e5404684a9157617dc00e8f1d174e03f204bc003012e4aa205ed013206202f4001800d208e408c15e808d000e04b48208107208a129c38284471f2a137c04a4107800600340468007208e041c7ca84a90262137c00e8f1d11be20bc8214131801a0af40468ccb25b2123c144886f10ee06fc3fd882503b64cdc10291de825b00340fc92551b264c74662809323e9041e1548061039d02f6823901320460af4818808d200202f482284a7052e0b5c0964105852a12a496c40bd800640c480090472026408c15e808d017a41040f085df116e3e54144800b2552042407484a3099e1324082810707860f5c07083a518e20e6442084df16f61fec44a9043266e195430741078ede041c9154105820a38346e640bd857a02f434f8703209104b6001808d20624004820901303c2040c1e184a711aa3e5408bd2a902231dbc9158105020f09e417081fc820b000c954800b1b9a4a842808422820717c4453933c81fb18ac82140bd8006491492a83dd0bfe137c31291dd119a1b6437d861b0cce18d405e40fb8dd60232079c7430da212d2047c0030bfd016e6e68d2106be0b241528061037100c6001800b1a4204249548dcd06be00c439f82c9011e038c1c6805b165903be144932a81b705bc82140bda0862a4482440b5a67a37840d7408da07e02349669030811b02d408780b5017a40fc80980db20820394822808d208e2e743ad8ca4811b408c365808d1f2a12b438240e58d421f5c0e840db89f640fa05ad023017a40fc820900109f60394822829701b60f0421880eb0fb6411c2fc86a7209202d48218d25005a090c5bd8073031a10f407e8d21056e3e546a380ed8422) (ReplayFast.packedGroup 6 0x315c55d84b105120a54251826282b318c4450879d02b240a412f905e82b318c42fb8ac3081622843ce87391152056462b8abb05120a54251825f04c73a8c3748f9e82b318c40ac405d8c6217dc6a28ac308162aec254805d1d46096c7cf41ab815600ec02f8e2f0c6204062fb89210bee2b0c205902b1d3e2aec62b84a305121ba40d540db81563ffc244805f01b640346a1862d1ab617dc8ee879d2366351447091831b4e3a4c7c6801104461e4c78a8431086a401c94a8438814b0f7405240ab815602ce059803a815700ec02f80ab200604048298d5b0f3a409412fc62d160904060b3904f0c62477445091c523ce226481240ab815605cc080803b00be4194316900b205a315c14b829520c23e7435084c317a2159211cc62d11421e7439c88a904762e2c5bf8435123504060b980ab0076017c0808239207a40d43169021017e13ec94486a1086240e48de86fd052e14c4434872e8473058c02f422f8012001a0f8c0c114e10406802900d1ab61e747fe862d0c9e08a40ec81d5017e0adc0ed86a1095e4022076c553258902ae07680ab0076017c5529033020241448299025190e07c41f982b7032e0a2c14782b31b4a36841618541045e413434586330eaa19cc11484310726101c2e9422f8c5a1d8c44e8a9117ca1ce48c98ac30a722324117823908121b5c286883a83e318b45ec81d8838b057c26541978c5a0c140cb82b70502206c40f91d5232206bc67c864e832f18b40eb81d903b608a40d792030c9d05be0f98e2282b340bc5a98f1881db02ac01d805f02b22b84819904f204a0a5c31880ed209a1a2c31a92a710021c7c0b781db0c8e06bc2038ac481db18c481282970c6a29ec2fb91e7158606c420380ec82b338bc01d40aba00602ac01d8159020e401a0acc05f007622ec8058ae1201a18b40978a7b0e7207c43ce88a90e3e2d4c7278f151176352427d88d30a264a542fc8617087a347410640ab8156400a01dc21300be05640e2901f0c5a00ec808825f0a8e065c34e90110316151c80c8db316fe05ac6a2840b1b4e3a5401e8f8f0022001a12fc0eb2029065e904901a830f332c539840709460ec20acc159062200ea0acc03b00be0714131826702b2061c7ff903d206a408481c862d03c22c3414b826a830f017c0c38269205e41640cb906282b30714133803b00be1a740ac8fff207a40d4810862d03c2225c586888d1f26097c9ca826507862c0a0acc03b0d3a098c0e2826700be09c4134805f20b2078434e93950786062c655815884e3122402f900d1a863ff43168c6523ba128c9498bca830f122402f900d1a86061c804426b8bee0f1c7c98d45056e215423542698dba2182133c4db007509965d0850516bd098e0e2803b00be18c40759053204a321c1c1870284c307845d1425f974e098a12ec013094646346079191080e1334106425b8022088a001c0031bfd09660018a5e80eb000c03a425180061bfa124c003125508fe0018862847b000c3cf422b800613a2112c00313a5088e0019196843f000c97a421d8006491a10dc003179d08560018c3e841f000c299420980064aa20fec003183507ee0018cf483f3000c63041ed80064a3206cc00301b107ae001927283bf000c11e41cd800645ea003c003000d071601d81b980060da20d1c3d3022d062e00188d6828b128c06f403b842600ea079cd63258236c2046d20318f900ee02f808d007640ec81e8fff202203cc0a290350c5a151c44b91d51ab6209481081e118ca2c2499a84a31f260a242064145838a40f2079c03b207640440468fff2066017c81e862d154a40d40f080bf09f60efc35083c30f5240e201dc08d00be03cc01d800320ca151c316901d23ba17dc43991b31b4e460c7ce8ea10022465c0a2403b811a03cc02f803b1a62407a02ec8610862461c235403b83160234079805f00ba00ec31685470bee46cc8c191dd10e6369c44b888d234e47540d183c30746101c0dc81e123d206b43078289042219f40e681590bf2192a0dcc1b9204d068e0d183be839b040c0708e9f1f36128c374403ba0b2078402f902f06423e7c31880030bee00749548ac3081600ea08bc003022d017602f805d038b18b40d0d1dd10e606820dcc30523c9068e26f846a8343224c235405d80be18c4001805f114220948179335052a3e7c92a92a9086201740c9c01d0075062e04680f30912017c7fd8d430006403431691dd0bee21cc8d98da723063e347498011232e2b2a0c3c62d241103ce04680f32016414402f90650c5a40745529057205a078445091e723d22c2414b8f9d09f61594830413d8816303a079c08d00be18c409e80f3024a4052079c63101e6058c82581e1003a22842fb93751e3e479c74d81ad042219e42038ac282c718c409240f3a01a03cc3818ffc827b023402f813d202a407c7fd8631017a406c320900e827b017c31885f7154a007478f8ac3081604ce74d813180064662092c5f723664a2427d8431077e1e4c1e1853101c2128c01440f3857a3ff205ec6a1017d023605e808d01e640447ff903503c240ec15b805f0c62059c257903881e703cc092805f0c62059c1f29060824b03cc04680bd00be036c15b805f02ce062c80d9017094e18c439a40f3830e023405e805f02ce03cc31a82b7011e1a9c8128209209d03ce15b8ffb2006401400181672012))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c011874e84cf44c476c82170eca20346a2816704de09864589132843b009c01d8105012608745708631060622c48f2863502ce099a10ec10515c24954218803702623064049910d1d9608d420582170cfd05f68f3879d113504160be8027020a00ea0e4c8df09f62e9c8a6417d804e024c57090fe8127024c013821d0075024e013803b01260416181803718322f341ee81311dd2085c1298167272a4564130915a81f70a0455d8b6510461f0c0be80fb03924892049c027006e00ec082820924aa0f74049876e820b1ed41658c190a92041487b9255026208d421882a51d8d041631885490262041420582d523fe12a47e441059d0a12a408242d58c62085c8c191b50ec90b2e7e190f109520b2c5c19102859718ac149c4a90619046e1118ed6820b0f7492284df090902960fe8ed6806f00740828027006e00ec08d80a503f6071c1888e7a8237009c01b803b020a007414982bd014a07ec31883c7038e0b3c14b82cb023639e2052c027020a007405287b502090b2e0fd8e64820b009c01b803b05260074165810503fa071c7374105804e00dc01d8293003a0b2c08281fd038e483c7394105804e00dc01d8293003a0b2c3188105038e0b3c161828903fa18c40e18e6505a3045c0058109078606a60d480e8820b07f408242c391420b0c1e342cf852a2c340e483c6820b071c92282ad09be14147328e7b057a04120e3c2170c6222849ba879d038e3702165cf5b05963dac167920f1ed10b3e1678b3b0fee211c6a28167154e3dba165c2cb15c23da2165cf5b05960b3e0fe8e708597085c1298f6d04ee3dbc3d981c901f50b0e8f381c9035d0aee3fb82b9908e35141d383a5091e12442cf857d0a1611a42a742ad841249541ee82a38ede2cd491542938526009c01b803b003a3d4443c81e126ea0a8a155cde725a64942152c21700c50a4e013803700760a4c152868b079e18d400e8f4f04ee0f8c7aa865d1e96129c323840710f2303a152c01d1ea618a4450879d046a1e94151c1fd1cd9066e10884071816066a149c02718d909be879924509be237201bc173006d080e1c3875f249d02e6353918909f604240a9855f0171054e27d8d2081db1a9c07640ef856e1fb201bc037004e00747b481671e9e22c47bc40c1801249549228cc50b76030422e40718e96080c0bb4037804e01c400e8153006e02c42a480ef1ebe18c40f082931ec6232c4508c651e12479c251801104dd03be2a4863105460a9400488a118ca479c25185cf01de47a2152d2091f010a8e3188ab9002500de013801d02a63dac0f080371eb63d341818bcd1eda09dc07d8f6e82a7054c10ec63116d5054e31a8411043a3d3401b8f6f1ee23d6c2538152814b070c7b58f4d03c20f4c08b93951e160c847b840718426029201bc1b91ee23d340b38f6f00e2076c01b420389460aea0ddc2f3029f1a7c0dd40a5829e13940a7846f029e009c089801d1eb615240528f5f03c20a4c7b18203051a3c22149c01304ee128c6948f60814b18d42088f4b043a3d8c14b8f6517d201c478481db01490a3e071885301d1053e0a78113004e0a360238208829f009c00e814f1e1a39cc7b48acf02ce3de20a7c01d004e053c7368e711cca0a542a48da710da21dc8ea88250519053e00e814f003a3d347858295095247843df87c10fea208c146c791035d053e2a4840b1aa21524900814f1e210a0625484a71fc5074e14a82e882fb3f8c0bc91e0829f05f48ff40278436053c013863d003a0ad4799414f989601bc01381d30ad62c2c5ba8af3003a092c0a78b711eee200412f8f7483a7074c013801d04363c7a013c06f004d09ae0329036804f312c140802704d62dd40228209080e007479782731e0612a459b4281851609ae1358acb004f312c1358027051a0a02145cb7505162c2a146c045001d0a2e22483d90aee1f8a013c02708de085c032801d04a63d82013c26b051e0a341458b750412101c00e80271cca18342548b371ced009e00e821704a61834787802709523172145c26b05150a36135828d051f0114140c065003a0a04733428d841208c4135828b16ea101c62384a9074e211c6d9801d0c1a3d4a145c01d1cce1834140c21704a63c8a135cc4b04d509e61ed881084d7074c135801d04e7019479a426b9a5609aa138c4a300260afa135cc4b03a63632134c08326aa3d92133c21d22d9099600e8e6c821b13c408683de83a701bc625806503a618f4109801d082209947b080c71cdd099600e826512421fdc6d98e77042e20140d84265803a3e0c0638e7884c70a5c18191d884c30af43d9425f8c5609820e9c1d302e6312c11a91af003a20f2046c62b042e02340d8425d83b64dd20e9c065189605cc5f341c5808608220d5c0132035061e14b88e2828b12a409e403787a600da099c1331e3d040611481d2801f003c00340db87a648341de84df0862061a059c297028900ee10980b30076036a055c69f00bb06ec179825c807702ac01d805f00ba0404698903c82b310b40e241018c6238bc81c8c992041017605581ab0076017c02e902d20ca0c140cb8547193a0a2414a8ea11f3a00441118f2716fe41741608109048600ac415405d8c62017412f81590202090c0b58861080e10c41de83c107861404070877f031a128c97987c9146e14f445f850884bf18c481785f71142) (ReplayFast.packedGroup 6 0x824753907904e204f2038c02301da420431881311d4e01c483c840b0be503b6318863911be11646a68ba709be0f0c84282770ab2420a026c02301da42a45cb802320fa009c02690a5046a18a49aa803b008205fc0988eab001e422c2058bcd1c7a46c2076c0230a0a2e849ca843107864834845806708163aac0988b9680cf46dc1b5404d80462e5c01188df09be01345d390a8809b008c83e8631057a33b413b90a6806f20948ef4023809a008c01380fd00ce451c3538103006e462427d856911be1f7401d91511a164552033c03700ce0924033863101fa040c0268023006e009c01d830302221a9c0764111812e47948b3406781fa0134011803700ce04442b4935f03fa0372088c1fd038e3bc2033c0fd020601340118037004e00ec18188b102221a9c16c8ff100ce462427d84bf0a6232747ea411182ce459207ec0fd0d4e06bc0888037036e03b60768149112213ec09c41b7806e1a9c0818027231213ec3ee856911be3f9401d8d0b1fc103f601b804d004e06bc0888fdd0206096c77281e1042e2cec12f87f122921fec46481b70c72116415e80fd266d06be0b9811103c2040c0268037004e18c40d791e50e7222843fd817d03fe4cda0d7c1af007601040e682091fdd0736282826f272906be318811306060e5c10b82a5012e096c77b4111835e040c0f08b090fea47141d68295009a00dc0138ae7036e13ec9a38110836f45345d39148835f0b6408141a38c4a023a088ca3f0075037606e823e820705cc0888103009a008c01b910b221a07845d38d4d22220f0c31887a904ee443a088c027022200ec907804d004600dc0d1910a822305cc088804d006e068e12f811b842e0b2a088c103004600dc08886a7231214c417782d5259a43d2088c03700460134081823502223fa40988ef1043a101c205874b225d044611a81c304b63bc43d2880d108e08240888117225e0f0c6154103809a00dc013810321fe4d0c88141038206009c08d803682732d541eb83ba8237031412f4103804e008c88040fb85e633f2026c2130099019e0988e8c809b017401b804d01f6040c0f080670c6217dc4508b0d058646cc0be8289052e08440988e871dbe002c08482ab002607b41ba406781f6013402e8023006e070c31882d7059e17dc4508289052e211c0be8131042218c41688e8f0d3e019a081c04d004600dc08181311db5040e02e80fb006e013416b82890c620b3c098802303860b4474640fb809a00dc01380fb02063b5c004811a820701740f08023006e009c0e1813102723a24104811700820f0c01d809706060b845e6810305ca09dc775413983c20a54254832114a2203c77640fb809a008c01b8027027101360e381a303c2017401b8027035e085c59d93750fe21fdc3f987f50ff646448e281b70606081499b804d174e44aa026c037004e00ec0208d4503c2017410480fb0952013424780ff1ad906de14381cb040d03ee392827701f606da0d7c1a300ba00dc01387251676031c3fb87f51c6e38e489387c11a8a47140d78fe10952074c15c41af804e002c0f6803b012e4b548ad41a38046009c8928023004e01740639151006e008c0138d4d174e0f0c8aa828304ee454a09cc1311dcd01760dc805d004600dc01381a3006e07343188023038e3b340f0889723aa06bc09c816703b9068e3929107220207340f08ec91c06360c3f880c72206237c22c8d4d04ee137c1e18515220904e601181c30345017602e8037004e43c40e3829281a7128c25580132251017609c8023006e009c254805d01a618c4282939517420f0c21883a510862164475803b04df07b40128d5481a744049ca81e107860e84062c21704cd017609c84a9004600dc013826f01a60bbc098805c81770f0c05d83ba80bb18c425480c5091200dc0138ed311aa319476885310d3e004c11f805c85df04c476640d38c62102c10b80d284df12a48808267157a2cea09cc26f006e009c09c8ac7049200ea176c1e126e90ba66ba803a827309bc01180371f8e07843189375027109be01390f1006e009c7e1826f04cd0b960988ee885c304c4776426f818e008c01b80272206440410b8d4d041207841e18d6115ca1a7c882422b851236fa0dbcfd11fc635ac6b48281052e09ba046c90d036e12a48874023804600dc124808c81bb07b406e822a811b00dc011808d26be15a4098823f8456165c11f408d811a008c01b82dd8082003a137c2bb0361029e005817f0212029c950408d811a00dc1248022811b023413781c7006e0a9416582d9852a0b5e31882c2859704c4765426f811a071c137863100460b0c0fe8167125109be01b826f052704c4763426f806e04e43188292827304c474240d3874e05f4424408d806e008c0138041011a04e4133829501a604c4772426782623b2209cc22f1d11034e052804104ce12a40988c19157636cc774408d811a3f448788295183209ba046c0d31fba43fc60c82950119034e10b817f01a6094c16540d3842e010413381b109521fdc3e08d4501a605046d4813885970b2c14a8c1922050b2e60c8fe0854b04c4745408d811a4522137c08d224d099e1178e89183202347f0421d842e104c3d240238f6a008a082cec907224412049d1b306d5019e31a83628047009c01d8105012600dc10e8c1907ba491409882670d4e019c27c85530c6a)) (q (ReplayFast.packedGroup 6 0x54c032801902e6428401d830709f62dec1ef80bd213a0efc1e192892112063490b82b7050e208c4238beb02123e9a05ac4fb01d602f41df9289097a057c5a48c790a5a366c690873f024e039a035c03709f60efc1e180bd003201ac0b980b500ca0c140cf40b580ca0902035c2a5003200dc075806509f64a241df8173017e2a945bd83c300d6458c2fc9157052e02d40ed8d2500e6075421e813b0c8d067e075826f003a436c8e78823108e2fac0188fb680d7019405e9160806f00dc06c800109f601aa06cc00109f602fc6f888d3251217e422481490ace079413e406b817e37c4944806b08ba00a42e180d907fd01c642381ae80d712641e08df10d5900de038806b190201ac0388037033e3cb479e8259018e39b216ac01d20cd067e0358071006e05cc00e832f0c4e08945cd900e80d701c401b817300d6067c139801d20e1067e0cf8f2b044a03ac78a8d0b1e71067e0cf801d044a03ac7fd907505234b2c19d419f803a41da035c071006e05cc035819f1e8a3e1c0758ded1f09067e148801d033e089480c419f89f6096475f862f042e067c92e90eb052a15947dd4291803a43b2035c071006e05cc14882d5044a09640358f171cd6085c53d879d0c450b567a4822501d608d47948f8b0c564d52148c29105a3189c182839e852301c401b8173044a0a0c14842af8c5e4e12155c28320190a963178cd883d718bc0f54071806e01c4003429d8c5612da141c30300b101c627d88d3251249141fa80710ad909d614c825b97d612b435c41eb842e34bc15b8e4482070a547db4037820600640f5810300320cb401b81030032096c7a08f6d018e39c212dc019020605cc12d426f803a431a0f5c1531e6100de0818019065a040c0b9801904de3d047b98f6d03d6189c075803b11423dc4183803684df006412dc2410c5e006400e8255a1b20ebc3764241803a437a11fc01d1eb5064664c8f6e82070064081817301d6064484d907b1e62428484f81ffa5120c142188806832303ac00c81ff09f60efc1e08df1078610c4356849b0946064411f8f5a83230e944238db322ba0644774423fa24e44ac12a912c83ff3b2488491030c4e12da081c1eb09f60f046f8810283f7189c66c41d39e82008c7984153803a41aa092c29920e5035e7d082971f79032608784fb02a608fc6e6403189f6054c6e6856524d600c205cccd91d650066075801880d70c145e64019803202e40e1806b017a4b340fd80b903fe00640e183e7024a3d847b38f651e963d8c3b182bd06963d7c06b928901923c6a092c1fb017207fc09240c98862217205cc0eb259a07ec1e7818b0d4218cc1f38a8909f64a241df820508620f0c0fd8897024a29cc4468f651ec63d7c20386fd03a501ae35384fb23124d1c2af83df253602e403592cd117901ae31a8ae10d4e032403540b989f64d1c05c40c9819209d2035c6a700d508fe271917c83ff0f9c0ff421d8c5218b485a4205a512200427d868b02be10f432341ff8c5a368a0fdc01d003107be18d824103dd06365f885c304860632088c3090221079629683de83af102c5c241b783b2075415b81db095d025614b80de803305cc075801880cf10c408840198032025403380bd11a64a241e184310c62049496690fb21fa43e437e87a9112e46f40ed888f0a62075c0ea8029056e08a4251834b0a8a1ad2033c10f00cd025600c8163021e01e405e92cd212a0f848a140798c5a336200cc0eb02e600645528095017a058c0db80790dfa18c4944843111a60f0c05f85f90e7229cc44a840703a7182c33e8646836f084c8684095a1d218b40068007017a4b3486584fb017e234c94483c30862340c203840b1d7a23dc65e807f012a03e61738cbf055d01ae27d9189242e4d1c61e806b0e9100660b980eb003243bc07c92cd21a103e631681248033058c00c862d259a434a00cc067114220940b18aa5017a06dc08b801900f20ac437e80f8836f4b348344117a59a42e207cc4fb052e489415b921701f20a740f28c530da6313a03cd2cd219d006627d807900320ed420b8885078101e6867811700620f0c03c41af871600a20ccc30519dd04b6006812d000d02361cd808c821b176c086419787aa0c620a8c36f18d1052e14f860882931184944413b88f2298a09cc419033100ae004802a8047069401141118c5e10e2064c2df0191040e356845d17e20442072c62d0c5243b2038c54300f5019e1f3807109f6040c1e0843100ce00ec1fc813901ca491485740e583b60c0c27d80e5154a1b7c8b7413997da1b5442d8229238a0baa033c4fb078210c41df83c3259a04e4552908d00ce07f4667413989f60efc1e092cd08620f0c3188aa5027244ec26381fd1df504e627d80e507820f9c09c8b7b1a4a01cc25e8151032d04e627d8df10d5a11740c1811182a60ffa081c4fb00e20f9c081803b154a41bc874928901ca10c4181854d17da1b5442d87d1238a04848e780871e8d040e27d80710c622a9483790e9060a058c86581fb097e3af408190e681af352435284fb1be24a2491c86ad08ba00a40c183ff242e03dc17180d705920d5409d4103842e0f2207ec295029503b610b91da80e30f9c038803b0c624a242188aa517fe4462038c4fb0c62234c94483c3086207f492292cd1d9a131c87a400f8c620134011802700e200ec0208131001e) (q (ReplayFast.packedGroup 6 0x49141ee925500d627f2015cac7005502f6119878e805702f401580191e9e043c193407f808e025c212807e8193137c02d40c180c2082205ec02b014718c4044c00d22f101e665e8046805700ac03c8ac70032444c3168f4f06462dfc8ee910d11c246348de91910862044203cc0790056028c56380191752022405e862d0a9a0c1c5d0939508620f0c1f891b910ae216c8d387d1238a23841d2811f093a473c909873a8113006405e862d060e02247a191e51ef50226183854d0c5a022205ec01903ed028e015857b014502be45981590c9902268ee91bd0fa2022409040a380323324529409da48a0f7492a810713fa07cc94880f1018230da03cc02b00f202740518d2d1ecd028e6ba862d0195027600c84ee80f300ac563801921e6006403c9136805706e401583dd1002027413b80f2813b00ac92a92450a0211740b3819680630b54796402b958e0064018809d221618c400c907d004642f4717910f0c6a3494160889703ae052c7658fc5021203243d0802b0635027600c809d214601345c6906c813b00c404e8023015e008c00c80bd1162028a064c00902121e6c0ad84d30b1e16541998cbf0e9d028e160824303de18c400c8b3f18ae075c7f6828901463bd2057c0af003202f645890e2815f00641f08b6f22d1027600c809d21460134717906c813b09dc04e40a38212056a04ec0230226006471790e10c5202aa018c0190052422c8798e2f04c100a6864802321150066014801901d613ec04e801f0146017c00c8173013a00a427d88df014600c40068127015e02f488480f9220502f60939178815f45e485d4031803203ac0b980bd013a00a427d88df248a028c9668031013e02bc064910720f6441488084651f850326064909f22b6457c8b182970c4e0b0a064c0c902a603743139151075a3f8206ecfe7075a455a064c2bd024a4792057d0df2176039418381032391028e27d8c490031027e89590c7224a43c484483ad1fa100a60b18019259a13ec07580290386007c46f8173013e40846c290fd0a9a179a04fc01909f603ac01481c3003e4b340b9809f001a18c429591790143479481d401f82fe01040f68d55176e042c00f82c906ba028a04fc01909f6237c0758029248a05cc966813107ce00ec318852b0322225c8f291d522722cec770402982c600a204ec4fb077e0f0400c809d000e07e401281d5014203da04ec4fb077e0f0400c809d013e03dc01781d48053006409892cd02e603ac014800d021e18c40f680c921a6045c75b8fb50a56404499081430a9a02ba014c63100524b3427d801901d605cc09888df21fa42e487b90fb20f23b1c12e812e80534b3427d801911be02f40988029219a3adc8348187219d00a627d83c1003210c4966813102e618c48de8531005203742958a468323423c685909280d318bc034418d8c5618bc1878065228101ae0f9929101e201aa0a9c21d1b1104ee20592b281cb039409d4103820641aa09dd0d90c4e437a092c3070275035e06b829502490526318862f2211039e1d28515108102660fa9338812318c409340718c6e0ad2035c099007100de0068dab03ce024400340198032019403584fb02922ff40758153006e01c47908f271e5232b478b8f191e461d8c15e834b1e4a0744298830517c901c600c806500d603ac0a984fb17fa01c47c28f451ea637b47c34071803201ac01b815309f62ff40388f3d01f23d6201bc12d006d01c600c806b01d6054c27d8bfd01ce189c18391c723ba0adc3e8921702da0484298928900e2462c1fa864311a5039e7a48d0b1f1501ae00c80e700d503e61848bcc80d703ac035815301f200640a4818d00320524032801d203a407c0ff90188293159c0228071a3160522035c0eb02a601ac038801d218501c600c806500d603e40a9801d217e0a44862406b80d603e40a98303003200740c8862f00e10366043812080e3006401b84fb01b20f041df800726420f0c1fd80708323019402c90ec80d7054c07c801900ca03ac035801d21a60a44866418d803a403a0afc00d044903e610d8019803203e40af80eb1ee1057e07c80191e9a054c7a081731ee60c1454491e481f34b3401b812d02bd01fe65e80f900fd057e00e80370032057c0c6815321ba1a9467d418d803205cc0a990d921be189c12a90ba82bf00640b98153218e435c85d90df003202f486d8037060a18bc540918d234e4644106821109f60efc1e187a917d6076c4898fb682a7043c01b413ba2c222bc7f341278c5e18ac8ae4037a59a00da073c3b9044e0efc1e084490aed02fe18191ae816b0c245c5406b803a434201bc019006e01940358f4d174a006401b806500d641ec05a8173221218bc45084b11c823b2205ac019006e01940358251220e00ec0b980bd22124414184862f016a041c88040b597b206da035c03700ca00640358f5b1e6202fc07381d31ee613ec1df80bd016a0f0c7b78f0b114a096a073c019006e01940358f3102e602f45448190817f006401b806500d63cc432880e71e824a2405f80bd01d630b42fc8f6f057a0a5c45b82050f29039e01b8065007600640358f31251205cc05e818d1ee63dbc90b8307052e0adc45b8a8903b64ad2035c03700ca0064035908909f60efc0b980bd0786428484e80e7024e02d413a8fa6824f00640328173054a4282073c01900ca) (ReplayFast.packedGroup 6 0x42439e824309a616542cb80d903dd02be01780ae819346840338792815f00ac087803b003203e431880af2126423406480eb014503d631986490c9a1a34203842f07de165442d86c9238a367a075c63119b238bc84a40e78582042412181ef02aa0a9c07140c98412043c057908d212618c400c918d19b2464484a86351c5e42440db82291b82349439e82111ade134a057c1fd015e18c40428b3f1d0d02be08781fd0c62032405780851db5032631880851dc102be0fe82090c62021466c8ee31c5e3b7c059873c8147028c84840ab803202ac087802b007607f40578eab018b18c40eb40af8156043c015803b0c622e3c00c81fd015e39cc5c2918d080e302c06280c91de5036665f80e28193006466c8c991df209dc77a40c5847210d405481b31df102be00c81fd0082082459f81d71d1502ae015810f00760064845863100322cfc7e981df010a3b62051c2bf1f4a022614c80de810b22848f3879d0751015681d9035207203d47c9402fa72a2bc4163802f182100b63fc8fea8057084c016802b011242ec042809b20f602ac016802b011242ec02a90f1013641ec04281130032028c1918c650952025c7e140a38bee24840519104815737440a44089991a021602a802b005a441c87880892176026c83d812d2202021431281490c56440c6739105094e31b46a6845911be0f0c26f80e6810b00b4015805521e2026c83d812d220200648ee87d110e602148848323061231ec6d3811f094603ac7e140858bee211c8ee889f1bf237f408987250146441425386fd24121d0c6df85f10d6a14fc29b84e1078a0cac04240a38032339c88181bb1799026e0118149114200740be80c51e990226016802b220e03e48808089021e41ea044c02b005a43c402a801901120524315910304ee441425389210dfa230c35b8289053e103c7e14089805600b48788055022600648ee88a10bee1f443ce84b11242099c8828f4d01564424191830901b21e3a043ccd51fcd01fe15b8854808f0c1c48f402d8056044c0438625005a011c044809b0d56028c0068007015e2d9c079808f024e2e9c27f807e815f0034003812d00aa129c315802b015e03240658d4d11be0f0c26f81350be1032e00e8f70819332a496a40af8386044c8a8915b057a05ec22380c91fc1028e043802d0056011c044809b00aa32a4051409b8c5618bc312802b01fa026c0798e330195026e315862f00aa1894015809b015e049c8b182bd003a4b54544881d104a11644648b930e2a3f9c12380811696073a04dc00d000e01540e1802b22b2457c15e801d25aa3dbc40e882508b223245c987151fc6091c04d808105924a8207ec10b0316426a079c6a3034502be3128cb4811301540158087005a011c00c8113034a008c09382b303160c0c317808922c61a7404b80fd056213641408c44811318bc0118127003a4b54544881b183204c48ea915716763bba023c18d0c56008c893908907c6339c096912b2252449415e801d25aa3d6c40e842711bd00b6043862500aa00ac089808901e60c0c315808f0222129c016806920d61a8c006812d21ba001c86b86fd008e0a2414c81c100c23eda023cdaf050900b66928113021e0b0484d802d048602bc02389210412208c5878fa682231894047862f0216043c088410ba1421a7c6f940f380aa03cc0158625011e042c088c0690d3e436a085cd250c4a18ac31780550056044c160809d005a090c08580af008e3bbc1048fe709520b6a085cd25011e015401581130d3e02bc775804704123f8c0bc82811b0d027671881268113189408990c701ca0c043f2818d060618ac34f86a3224e44a4895809d052e473c892881b0dfa223c35b82c11a4a090c25580af051a3f42043cb99010e00ac529808920d503e6035809c81cb431c0879088810f2e6404380e481e72484411863e810f021c0d280550056294c7a081311d72085c57b925d101a0a2408181371575021e01580550606069452991dd0fa247142fb9193050a2aec043810309460474075c14108c503960158a53218d028e0158113161e4b5405140cb8c5e4582051cfa7012e427a02ac019005643fc02a80e521aa028c0659097025a451c312801919920c0c67383e32296453400e91df1ed220746a6845911be0f0c26f85148197006407280cb21a9028e00c802b21fe015407290d50146022484b40e594a618940478019021e425c66483030d3e452c8ed82170582090c69280af1dc9032e0118cc881470064011914f060e479400c801d03923da202ac02b0032452487f862b0032452402a90d5231a46445b4405580322dbc8a4402b842600aa026c04d0046428a015cac7005601546a683c3014600648798631027600641654055958e028c00c910d0056032c31482cb081646c400c80a3221a0394065802b021e42f4165800d000e0c8c20582350c52044c2fb91930f5e211c179811918560e9c0a7805507860234056876e80bb18a46c2908100ba42fa072c6311aea028c00c910d20fa00ac0729255086201ac85e8023046a1b5488940e581460064886907d221618a4051802b0032046c44b91d5231a464400c81ad04be082c0ed8cf72179032e05190f70c5200646ba90f281472b1c05180ca81bb29e40e58702819700ac5c68019026218c4181918d2326471c8c881cb15ee41b410b8eba80d7)))) (q (q (ReplayFast.packedGroup 6 0x12606991bf225100f6015800900be006489190d5212e07f47728049229200f48a683e303d6453a01ec009003200ac02f909700924524083914703fa3b9410b818b009a002c7ee829516ae212c66488c50d3e00f2026c0190012425c015805f03fa3b940249149020e00648a3909703d6453c34f914b052e212c46291bf1aae128c3cc8fdc809300640fe829d1dc900f66ab914a806b18c406d40299a6a1eca004c2130052031401e800d000e04b40048035009a00ac004803d006a04b40068048809b07f4020801d1ce9012674e8223065100d601e800d000e0024015803501ba064c0fe8041003a39f201ac0490052002401e801d009a0034003804103fa18c445088250bee374473d93350512070410882531cee00d46738b2b157500d600688a1104a4cd414481c1057a18d4003804103fa47744668019021202040718b4b0256014438a800d23ca4cd417982891bce06fc074828f166a00d2026c02900560024024803d009a18c42fb8055169e39fa02ac019001a001c0e1802b012e016c75084df057a479422382f3029e3a7a026c01d0c6217dc0068223009a2d3c780404d801a088c08680070386025c084805b1e4e07c426f8501057a0e640ae8c76807b012401480090056015401e803b038e102c318813d114205ac25184a9003a209479d80a71f6100f602a802b001200a4024803d0c62007401d804d059e037474882491cf9015601580090052012401e803b018a008c318804d83860074734804104123a042548ccb039a137c00f404980520024015804d0092031400c800d000e3a6c02084728093006402481fd003a04ca026c0290012015402680c500cd01ce0f0838e80cf006406e8ef8809b0064011804d1d564954205843106d6217c3ce801d1e66306485282350eca2144108867d0c6a192202ac02b007b07f401d4029801200f4014805500e6002401e802900aa18c40e181fd00ce0c14049808300f2007404a801f09be4b6c0f482bd0862495489c40959eca39bc15e8dc481270064845912f1db2491410b820d101614148e291df2269019e3188019226e44ec9229255003a137c2188f671156306429885052282309c8a2823505e6497a02ac093001a019c02a81ed060a18c443091e5003a10c45d08f6480ab00340f6805480cf003403340938c62025402082090125025606e80548127037484a8b5b1fb5020e26d81cd053501e684a81a12119015600e8f66805300f40048055005201ce006812d003a07b47af4029804642340dc924509be00640e180290046424c15e8167212234fc7d281df01d5015601e800900aa37440068631003a477439c91c5119a1fec44a807303da3d92039c1c3057a4cd414481bf03b64cdc0f6808319ce09b47b14067803200740f68f5c80ab06e431880230032070c01491dd003a21cc7978041041209c498f801e807b00240158019206618c401e92210a5640f402a809717423e4c21888cb02c21e4c81c84a31b32216a02ac631014100f601d8dd10c6240ec15e803b001a02e400c903323ca0f1c1798289029e07040608054801300ac0558095001201e4062809303fa06e47628547007a032475f8c97041e3b0201ec3050a8e2d9c0fe800b041200f45bf8ebf09fe01cc10781571d82372c25391912342019c0b04093803206e48728305003207f475d840b0c62461405b820d0422085c836800d0382001c1448041050a3d0c411808b012501e603c80d103fa03143188ec319b63b12075c00b03da0ab2068c1fd018a18c42fb816712423b0203cc01903fa031475d40098c620254055802b00324054004901d007601e474a80eb1ba2407a03cc019012a00ac055800900760034003901d202a012401e8dd1203e025c7c784a9022d002600c90150c62046c0048e950816303c25184a70355002600c90150c6202e480b803b23ba227c3df8009044608bc08c8f8f00f212a41448ccb01a22eac1e3411ba02a32440a68875203d046601d807905120aa40ca40f582120a2414740b9825a00ea04ac0ab0056404404a81b901723ed400c90c908fa434c18280c9219a083c867921115fd03261828631003210dc25192110d3a2f2c42d880b0f2602dc21886610782137c5eb40b98372002c0f68f3f16ce0064864847d21a60c141ab90cd09fe01cc0ab8dcb2322216406440af842e02a204ac0ab21a20064864802b202218c404a9069001a04b486580af0172059c23e90d3060a07f40f68f3f06ae43340c581170946046414486bb050a03d440f82110f2d0466692812d183e1c84364411782c2308c0458871232202da05ccfb5219e484404440af825a003431890d1010202bc0e781670422434c72282b7254206045a540af8412432c00c90cf1a4a0424147828901be0f1c25182b708c6048c95040958c6202bc7da8295012a434c1828285103e07f48c88bdb1d6d025631890d1003243240b390cf2422025418690ca815f18c40ef8eb7042e02bc0b390d301670c148e140af801607b410481df034a434486782ad0e7a02cc86540ab815602bc015810f0076045c0fe810f0c6204640eb80b8823318c40eb86310bee38bc2798aba822f18c45c7884f0056043c01d81fd022e046466c8e90823318c4085411798ae042c71781dc8217002c62b85f701fb0a241d58aba81d7151c20591b92632357a06ccd250582) (q (ReplayFast.packedGroup 6 0x12a4834403180ce007c02480311b6a0c141688bcd1e550126020804900d241f47d1881520f101a666c90ab212a2dcc7d8406785ba01c484b8fa7211212a485080639576227202fd0ab212a3ec402ec44d1881016e5b7900280af03bc090405596de3c52026c54b23ed0126022884c808318bc31590b4806f03540ba402b9fb6077c77140219cde085c014400987ce002200fc021003e003c01b90bb0056017c0068007008231b201bc10f0043008400f800f013641ea010c01f001e41ec85d8213003e003c878802b00be07f4010800b1f86007c0078ec9006e006400f800f21fe12a46fc8dfd00561c9471782b90fee0412010c00f0056017c0fe801f001e3b24010803782924e12010c01f001e43c46fc8dfd003243fc01587251c5e44142538d2505763b2410b8105036203d47e1400f8426003c0068021003e00ac0038037009207f402080c504c90126010801f005600740628184806f00340039021008208c2007c02b003e00ec01081fd006e003c922925509be10c402680550092491426f82a101d63e8a024d2550862102c1b588570f56491426f83dd042e0e3c024805703b62c1a02acea7004607a476a404da4aa10c40e190791d8e008c10b90fd0a8e018c2818235183243da007c631006e07f400c804d00aa102c02d907f02d6421c0078d8c80b7102c011807302d6446202ac63103fa3a9c0118ed50a8e00742fb8e6d1a8a01046d3805184123a12026d0f520f20bb4763404980460a840f48fce806f006487981fd003241f401191130c5a075c76540218426008400f802b006e01240fe810f018a3ad2024c10f201d00de08790b8804300ac01d804d0082001c01b8d4d08b200843c24037805600ec0268041041207f401b801f0092007c0358051018a18c47668e85095219bc76a81670bd23b440ee80df1da5014600f86310526021483c404d8c6200ac01d81fd006e007c028804d217237946f18f3d20ce3ad410b838f08162b0c3fb880d03621e9410682d3045a08dc18f8831105a05ac185404d83fa013401780c5020e18c40fe85f7170a101c1608d25048607bc390892115763b4425188be80a300ac01d81fd006e007c02890b91e7a419c75a90bf042e102c72a4051803e013406286311d9e39b421a886101522ba48c6819b1da901363189079010a3b1a024d0b900ba3ad40a28fb2806f007c00c90bd21e6043c00c801f006e3b2c01581fd204900de00c801f072a41f200fc213001200ac02f8005003e04b40068007008200dc024804d00a2032c00e8f0b09522aec2fb8dd11511014615e801d1e163dac0bd8f6f0e0601446738f7280a30af400e8f6d148608d453d932f0ffa3452026c0370056002402f8005003e01240068007008207f402880cb003a04240128c1107860adc02680f3151101460068007008207f400c82bd0e0600747b981091a4a00941e1804d0c4a32d47b7828f1242387a026c3c708da0382024c02b0012017c002800d000e010411f801e806f00ac004805f000a00340038041003e0064609401f800a04b400681a50012007c01b810f218e435c7db84a917262aec3ce88251b66436403c90dd07c6437c0348198807b12ac044403780120014015805f006e431c0068007008200f41ed83c3003e042402490dd0a0a304469082b7058a060c941812901c6128c1448abb231d0126863812d21ae003400c804900ce436a024c00d034a1aac1548111035100de004802b00be00140fe8109006d00f60fe800d000e0104012c2a30779007e00c810f21a90016109802b0012017c01e8005003a3cc400f81cd213d007e0048005211200ac02f803d009a0074798804104123e9c25481c30d960af400f84df091e4b6469f886f10ee0a2484e88c9104a1b6412286fb036a4282002c0090056017c01e804d004a07f400e805100aa001402484db00463f7c8ab82950c5e0b0a024ceed1ee245540638c1922b5001602a802303c201240e68eed000a458a02ac023057a1c0c0434051801607b4024c023003a03747b94025807a0024015805f009244ac00e8f5b00820092024c009007a00ac02f804d003a01241248f5a809b006484b802303fa453c6648ee5060a0e2406381e12292451c60c8c12804b009426d9124804b08247e881e10bbe0adc9ca8c11004a001a024c0091fa20a5401e8023225a070c36582bd266a027c40e8823248a23246a284df0db6124c39b873323c900f6015800900be00f40248051218e41ac86e81fd1d72085c02690db010607f475c8217001607b47a080a9041e4362028c05b00a207f45c8802f1dda457c0f58e2f22c5012601e802b0012017c02490c700aa41aa041cfb7020612a4560405583fa3ae410b804d21b6059c86f80690165012601e800901f20124072909900aa3e9c2548abb00f3230c2fb8dad0221015600c80e501f242640058d2502120154355806792420a3c461822a80ab044484e8cd91c5e4282024c03d0056002402f8049109e2e440fe80551d123f8c0f58e2f1fcd0156024803d021600ac004805f0412002c024803d172200643128055011e036400580e6809303e401e8009224a019c7e88295167e212c312830f118a023c34f804880cf002407c91250056017c10480a503d644b47179129052e212c46284970e79016e017909e80ab18ac04e4051805e44aa026c92115dd) (ReplayFast.packedGroup 6 0x8c2003c00f000d01b689180652261001e00b80070043087c00f40079ba20084003801d00d33da431580651eed001e4508825002e00740038f7b1ed2011496a8f1e8043005c0968021003e0894032821f000e084c04b810d00da0a241548073003a4cd440d881f104a223c8c88a7b00d236fc7c14073803a3c9c6958f848043007c00b80070426087c0328225012e0434036828900e64cd4412801d004101ce81d913f05063d92036c109002e018407480e30b2e15d2035c0810212005c0e08cbd01c603a41108b4b249e165c269851d030203da034cf7f16d23c82033cc8f0379018e00c806a80bf015c836403580fa00d2002c1a50009015e03980048093015c02480051e56016e013801e80af012479d80051e5603747964049800a00642a88035800a007401a8031005e41c201ac04902ce0074002803520d60194838823b20ce00dc05f8ffa806b007400290730c6200d483484a700ae41a409e8ea480af0f9c0ef86190075012600e800520ee0124835806520e20b448334049800a007402440558c620ba2020c57f09660272014c62b106d00463158066800b007c00880050052421c79680651b224204018803717363ff2014c0050082007c02b803700aa019400c802900b64292014c0650052401c04384df02120f0422483de8053019411d8029056e0764519824f17124a8202bc01f00ca0104005800500223cec85a82250555015602a8272808300140088031003e019485a804119b100b63e891c5005900a631786f6800b0014014801100ae3d647a6862f003210cc7a7405780323d3c7ac80651ea6015c00a8f4b047a3c1c254801900c63d3a02bcf59055e39b2014c02b0051012e10880a88053007c0088005005201941578ecf047646bc5a38d2500732dc41c083c08053001400880291daa00ae037801e8053085c00f80650152447a002c2a50009008653d8f60800b001400880091ee601947c3862b16de29ec59f8f291e26077c2588e7c800b0014008802b004200e4152801900ca45ac4278ff5047a3bfc10b800b044a417c181802901fa344a01cc2a500ca012c2bf9140805700841688019005601bc01c80af1df100e6315884f00de294c45084b1010a3a4401bc045041100ae0fd8065009618ac5238b3f11421e7403682170afe00ac295402d90e60c1c2a58c9500ae0a1a010d24503e627f41ee80f10072187c03791f4802300440108213003e41e40329081003201e483e40219c5e003c00c8011005a43fc00c8f4f00ca443453d879d00da085c0108eca805b00b4017c065003d00b6008802d1eaa3d4c109842b1e9500b600f801100d2084c025802d00de00bc88d8ecf1242085c3fb85f7035a067404d402f8c5636cc450892109623b42016d0f7015e02a476382110842492a014c2170fee20344118e03040e0a1c0ed81008043349420a4011800a00b40108e2f003201947bb862b1e663de4014825900222cfc7864029803201947bb862b1e6639cc1258028804300b4010802f1c5e3cbc032805f1e6900be0328f3505160152010c065005a084c0378e2f005e18ac010862b172212dc73c402180423d8a017cf6117223e0a016c213000a0064032802f005a01ec852402d805e019400c806f006e44c47798217005a38bc8b4402d812a08945ba800b080e00b204ac263209900de0178e2f00de027c00c80af1de900be01b80691c5e019400c8095211e42c485684a71576230c01790b3014646fc22280a0812b00c41048045012a2dbc2158ffe812b2dbc80440379c5e01bc0328037014a2e4476e87b3012a0adc179830303b228cc81b824f0ad601145c4813e814b01bc032913d1dfa213c10b8ff30412002c022810905820094101879b07862cb425181db074100de3158c99047646bc037806505e60c0c052856b1616011409f8b7116ce00da052c0af1d3d028e14c8cd6814300c47d540778a6201da028c04300de014204fc62b1931027609c871b0afd026e3158fc91d9e0e4488d4095a27a03b476e40938c5643da047c031214902260e2801e810f32544638871056e46441fb81d8810b12c475140838a960c242c040678c5e447a024cd3120ed00c63288030808f12a43708c488063006400f80310c7a009c10982b507ce011c0339067049a41b4024862b0476020c63280fb2325020e15884d901ae2f7a023c01f008e41f403dcb6f20061cc45854047803e011c83c80799b6624847179082808f18ac03480471b6609c455d40478c7a0ad4797908d04762dbc8d78fff05e61ce4585856b115210c433287611c5e37ac023406982de491470981e313f9019e0e980271e55017e2158f36809701ec13d8c62808f028c84940318032011c84380311ffa41f42a58d911f46007c0258f2d02e202d483c8cd31019012e5ee801e808f007c03c805f00ce012c0b88ba9010601bc023806880972dbc03c40478952011c0258e6881073e940258f2e80cf01e402f82831e75017e00f8115089a010c03c80410606017c5b78083045e2e8403390a923ca41b2033c54b00ce02146858fae810b12a40238cff1d61020e8348ba10321017e00f821300bd01e6018900d00e63c5494a805880e701c400f406b8012425a025c54b0c4e02d411d880d1016012c6a291c50922033424e40699f420074781406790ea41d2018c031001f0f9c00740499f42))) (q (ReplayFast.packedGroup 6 0x406c18190c080830064871863d043e1f8400b8531242201d200dc6510036007c0268040803b007c02580690001004600e8010807b007401e4091803a470a03bc01d00ed023600e8bda811700740be4089803a0b0a043c01d01c1021600e9192810700748bc4081803a482203ec01d181d01ee00e91d280eb00746324073803a332a036c01d23b901ae00e918c80cf0074679405b803a1cea029c01d0419014600e91c68097014400f84890ca2012c31b933b013219245e3869b1bbe17942ee858880a30064871404f844a4052022c0a9000100fe14b8d52806700744504009803a4aca000cf3d000200247a040018066011478b8001007e00748bc8f3c807f00fc019c03302e23cfa01fc01d007e39ac79e8049008a3c5c1818b58807f05c401f8f3e809b0f4446d4047957600d201fc03f006708240194035803a17da019c01d1e0a17dc00c8b4f1e85008e00380230091009e2518013242100860038026803b008400e800700b5007600c801d005e024200ec0210c5618bc019801d00ca450408a8f86806718bc3158625003a01946668f87008601ac104806680430084018c10f00ad0086010801e804b0dc414590c880430194312862b0c5e18c487690d90032438401890cd004200940988043043e3afc104800d1f7641c410b85cb23ce011a012c62b0c5e43b400c90e100624334010863121b218941268f4500de3afc0128fbb0066000400685cb006a479c10b8047872206c464590ea806718ac31790ed0c62436400c90e1006243340108f45004a3eec0378ebf044a406408681430066176422484d502ca2c940458aec80670894086853b0066123c26f83df01fe1af40674033844a01bc438886d0f5a47e48d380cf074a03fc1e1807500661794056928702ca014c1008aec804b01bc1048037021a011c43691a7074a0f0c01240478212002c247849109be14c469083df0b8a17644568072806318ac318817121b1008625184a7004100a600c800921a9008600990ea8023004400f806f04ca007c0148031008e0144008c011004100c60108019001e43fc032910d018e3b2c00e88331e9d00a60148231026200a4118802900423b1c17690f517f6007a014c0b1004200a400f8065003a39b40638f528053045400f4021800e01240179081011200c2008c8a1042e05f2003c01f0e0200a4008801f0c6e38cc0038167009a3f3400e8020809b004400f86371c66059c0b8800d003a013c0368021803e00340328019009a08d40108f591e9e020c0af8f1880db0064888806b1ead013e00e801f043e3d2a026c21f1ea50046008801f0e02001c014800d003a087c7834011803e019400c87010c6e001c0e18029009a04b426c8011042a01b4046807b00fa01ac0af824d010218ac11a8253181e332c108804f09be02640c78a568103447488d91151ea61bf41198c21021a1c7203ec019000e0234032910d0c56303c5e18bd280f70064765806b04c901b6003801f0e0200a400c804d00ca18dc049801d00f50046003801f0e0200a400c804d00ca18dc008801d00f60234607840718d23d3c7ac815f00d901ee00c90f321f23d2c56687e080ef303c17a8c6480db18bc032801d231a464440a8f61106a3c6a034c00d043d0136006888907a604540bb848d028e14a493380c28053084c00f804d042a18f40148065000e057c034862b1dba3f5c81b913f0606007496a8f61104601dc3f04069803e0854006815f0c7a019400e806906064c843e9806d089a1f8463485310ac209e409083bb02da13c40a8406d838609a2034cc4b1e35013600f802900ca003c006801d044a14ac0268edd1cde3a64685807a809b08940c680650032001c03493210fa601b4685807d174211347b38f09009a3d72036c019228201b40268fd680fb44d48a2804d1fb101a61358f1b046a113462a8ba1160100a600f800f005208540068019025a089410f8065000e0204315807d003a01a47878f851efe12a496a817b10463e0c3e0869f0026341c14491e11ced01f600e807c81030034003801d22f2087c78f8f011e4e3c8425482bd02f631948e380fb1e4900a600f800d044a087c03282b3001a070c1268019000e0204317862b199a019c0148eff20be12a40a18233021a0c0c5fc8c6b15d5020600e917901ba3ca203ec21f044a3c8a03dcc891dc101ae0218d048073200401c40678c5e18ac7fa40078032001a030c0170449001e030801f002e01ec00f8061000e005c10f801d01ba3df2030c0670552073c00f8209008a0182033c0070426019c0c6821300ce01ac00f8017043e08c2035c067003e001c00b8213043e0824022852b23ba464c1198f67005a3c6a033c06b0c4a007c109823d00cd01ae00f806b002e087c0038209008a477445088730f3a01f4253801d1eb231ec78c407da2423d5405e902a80d7005c00f821f000e084c11e820902120114035874309be0f7c2ec85db00e7134c395406ba3ba00747c4802d1e49019e00b821f041201ac03392490c9247d43b780650a85001e69b8073000e005c00f807b803a087c7a7407380e6001c03d8017004101ee03d862b003a21e40328f5280f737440b3807b003a01e478c407b8386044c2fb801d1a8a3d54672808109be37340848d21059206241ef4079806e007a039c00f000e005c1098073043e43c2039c0070426) (q (ReplayFast.packedGroup 5 0x69c0b480508013000c00080050112072c13f8084800f000401c8002800b0044000c0310002000e1098003021e000c002801f000e42e40048065219a003410f802280130c14181802721a500160018005000e00bc0048015008d001600180050013003400c8007217a0064003801f00d601b48c891c500ce013a002c003003e001c00280351a8a002463d800b201e01cc03f87028017018400140098006007c0028017044a01ac8c88007094e002c0e78211008a014a002c0470006007c25484a70e02001c7418d5d1ab201ac8c88fb3060a209c3818a7900a60b3412b83490432495a001c057000a41a400f801900be000c0244005800a004403180190092010c00880250412023a002c049001e00140389088800b012400f800380da21cc021844d1b6e0f0c004840711f63122000c01f0c6e00f4000802b1d6a085c03280a9217d00060008003060a0072001c065000200cc3ce808d006e016403880048003006400090bd202a0c0c014806521c201640488005042e20cc75d4001834a0004009801b000605c401d401b8002011401580411d69004e00080132172403c022854b006601ac048808100ea1f548d082170952047c549805a802700040d2801300760194022901900660b443ce8005011a20cc74a40138002000e016806c800300bc001801f003642e403290bf0c7a004c0058081094e14c403b87e100023ad2009c06500260854251807500e6021c29884df0175006e0178003003e008431e830300f6002c00984a30122084410b88210c9a006c75b4021805e000c02690111b1e362c01a82b9002b128c253804a8007007c001800b0042403c00a80331d2a479c01f40218006002c010830300f5008600a8eb5042e0194010404d834a0f9c02a403d856a0012000c0af00010086010803d189602a4002404b8026002a00ec01d005d01161828309201d00f600890be800b00140004039811600ca01bc1fd1d7d00be00f801921ca084c869802f09523efc0158ec5006e00e483b801921ca00f47df84a9005d00f6862821700f2407c1818090805f00640174039a03e003404190c4805f011c8724027803a4042012c06500c5008e02c8000803b00740118031004a0004013804903fa3ad4057802f217d009e0068225003d0096012801f16162d9c5b84025803e0064018804500f2009c5ba840700fa00c403c8167001601140128fb521a200f401c90ca808b0a2c00f401b880e01f2005c00b005e43aa005c01f001605c4867400b803641cc00f806f1d82085c022801f0032438c10f800b00ba3ef2020c21701210076724801e8037007400d801f0082000402c801f02be) (ReplayFast.packedGroup 0 0xc002800100661ff400380890012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38971 : (runProg 6 (evenMask 217) (s38971,get4 s38971 0) p38971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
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
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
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
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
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
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h68 h73 h75 h85 h89 h99 h114 h115 h118 h126
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38971 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3512,Z7403,(R u65 Z20 65)⟩,⟨(R u21 Z1046 21),Z4634,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1920 u97 97),(R Z5540 u126 126),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2628,(R Z6506 u89 89),Z2628,Z2628⟩⟩,⟨⟨Z308,Z3733,(R Z7518 u89 89),Z308⟩,⟨(R (R Z1275 u9 9) u17 17),Z4910,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2071 112),(R Z5707 u126 126),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2847,Z6903,Z2847,Z2847⟩⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z3978,(R Z7706 u89 89),(R (R Z586 u4 4) u11 11)⟩,⟨Z1482,Z5139,Z1482,Z1482⟩,⟨(R u99 (R u75 Z2233 75) 99),Z5870,(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,⟨Z3056,Z7038,Z3056,Z3056⟩⟩,⟨⟨(R u75 Z762 75),Z4302,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1646 96),Z5280,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2352 48),Z6226,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3261,Z7160,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3559,(R Z7434 u89 89),(R u68 Z180 68)⟩,⟨(R u118 Z1139 118),(R Z4714 u126 126),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1960 118),Z5569,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6542,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z346,Z3774,Z7545,Z346⟩,⟨Z1330,Z5017,Z1330,Z1330⟩,⟨(R (R Z2135 u73 73) u97 97),Z5746,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2927 113),Z6944,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4062,(R Z7731 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),(R Z5163 u126 126),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),Z6074,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3103,Z7076,Z3103,Z3103⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4386,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5337,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2403 48),Z6321,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,Z7202,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3633,Z7462,(R u65 Z231 65)⟩,⟨Z1181,Z4767,Z1181,Z1181⟩,⟨Z2007,(R Z5586 u126 126),Z2007,Z2007⟩,⟨(R u118 Z2764 118),Z6628,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u68 Z392 68),Z3847,(R Z7585 u89 89),(R u68 Z392 68)⟩,⟨(R u75 Z1394 75),Z5062,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2171,(R Z5784 u126 126),Z2171,Z2171⟩,⟨(R (R Z2993 u114 114) u126 126),Z6968,(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩⟩,⟨⟨Z671,Z4142,Z7765,Z671⟩,⟨(R u32 Z1573 32),Z5191,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2309,Z6130,Z2309,Z2309⟩,⟨Z3147,Z7099,Z3147,Z3147⟩⟩,⟨⟨(R Z934 u114 114),Z4450,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z5406 u126 126),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2435 112),Z6350,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3418,(R Z7238 u89 89),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z281,Z3672,Z7486,Z281⟩,⟨(R u32 Z1215 32),Z4854,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),Z5679,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2807,Z6710,Z2807,Z2807⟩⟩,⟨⟨Z505,Z3870,Z7614,Z505⟩,⟨(R u96 Z1444 96),Z5087,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2192,Z5831,Z2192,Z2192⟩,⟨Z3029,Z6999,Z3029,Z3029⟩⟩,⟨⟨Z717,Z4210,Z7816,Z717⟩,⟨(R u96 Z1605 96),Z5254,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2335,(R Z6190 u89 89),Z2335,Z2335⟩,⟨Z3211,Z7133,Z3211,Z3211⟩⟩,⟨⟨Z993,Z4538,Z993,Z993⟩,⟨(R u68 Z1859 68),Z5518,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2476 112),Z6400,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3458,Z7268,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3521,Z7408,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u21 (R Z1064 u17 17) 21),Z4654,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1925,Z5547,Z1925,Z1925⟩,⟨Z2648,(R Z6517 u89 89),Z2648,Z2648⟩⟩,⟨⟨(R u3 Z318 3),Z3758,Z7523,(R u3 Z318 3)⟩,⟨Z1307,Z4926,Z1307,Z1307⟩,⟨Z2083,Z5716,Z2083,Z2083⟩,⟨(R Z2866 u54 54),Z6909,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z3998,(R Z7711 u89 89),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u21 Z1486 21),Z5144,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2243 48),Z5930,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3074,Z7043,Z3074,Z3074⟩⟩,⟨⟨(R u75 Z769 75),Z4318,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1650 96),Z5293,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2362 48),Z6294,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7171,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3566,(R Z7440 u89 89),(R u68 Z184 68)⟩,⟨Z1148,Z4733,Z1148,Z1148⟩,⟨Z1968,Z5574,Z1968,Z1968⟩,⟨(R u49 Z2693 49),Z6558,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z351 u67 67),Z3820,Z7550,(R Z351 u67 67)⟩,⟨Z1353,Z5029,Z1353,Z1353⟩,⟨Z2145,(R Z5750 u126 126),Z2145,Z2145⟩,⟨(R Z2942 u89 89),Z6949,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z652,Z4082,Z7745,Z652⟩,⟨(R u32 Z1531 32),Z5168,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),Z6092,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3108,Z7081,Z3108,Z3108⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4402,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1749,(R Z5371 u126 126),Z1749,Z1749⟩,⟨(R u48 Z2407 48),Z6326,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,Z7208,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z247,Z3641,Z7467,Z247⟩,⟨(R Z1195 u85 85),Z4789,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u99 Z2014 99),Z5605,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R (R u118 (R Z2782 u114 114) 118) u126 126),Z6644,(R (R u118 (R Z2782 u114 114) 118) u126 126),(R (R u118 (R Z2782 u114 114) 118) u126 126)⟩⟩,⟨⟨Z472,Z3852,Z7590,Z472⟩,⟨(R Z1408 u89 89),Z5068,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2178,(R Z5788 u126 126),Z2178,Z2178⟩,⟨(R (R Z2998 u114 114) u126 126),(R Z6984 u89 89),(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩⟩,⟨⟨Z680,Z4158,Z7799,Z680⟩,⟨(R u32 Z1577 32),Z5211,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2313,Z6156,Z2313,Z2313⟩,⟨(R Z3153 u126 126),Z7106,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u3 Z944 3),Z4466,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R Z1843 u4 4) u35 35),(R Z5413 u126 126),(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R u48 Z2457 48),Z6370,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,(R Z7244 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z288,Z3680,Z7491,Z288⟩,⟨(R u32 Z1221 32),Z4861,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z5689,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2821,Z6887,Z2821,Z2821⟩⟩,⟨⟨(R Z509 u73 73),Z3874,Z7622,(R Z509 u73 73)⟩,⟨(R u96 Z1451 96),Z5101,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2214 u11 11) u35 35),Z5839,(R (R Z2214 u11 11) u35 35),(R (R Z2214 u11 11) u35 35)⟩,⟨Z3037,Z7012,Z3037,Z3037⟩⟩,⟨⟨Z721,(R Z4246 u126 126),Z7827,Z721⟩,⟨(R u32 Z1627 32),Z5261,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2340,Z6201,Z2340,Z2340⟩,⟨Z3228,Z7145,Z3228,Z3228⟩⟩,⟨⟨Z1019,Z4554,Z1019,Z1019⟩,⟨Z1873,Z5524,Z1873,Z1873⟩,⟨(R u112 Z2480 112),Z6420,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3464,Z7272,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3528,Z7413,(R u65 Z66 65)⟩,⟨Z1095,Z4674,Z1095,Z1095⟩,⟨Z1951,Z5559,Z1951,Z1951⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6522 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z329,Z3762,Z7528,Z329⟩,⟨Z1313,Z4980,Z1313,Z1313⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5727,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2872,Z6916,Z2872,Z2872⟩⟩,⟨⟨(R u68 Z606 68),Z4018,(R Z7716 u89 89),(R u68 Z606 68)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5149,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2253 48),Z6032,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3080,Z7050,Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4346,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),(R Z5305 u126 126),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2376 112),Z6300,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7191 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3614,Z7445,(R u68 (R Z188 u67 67) 68)⟩,⟨(R u21 Z1159 21),(R Z4749 u126 126),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1977,Z5578,Z1977,Z1977⟩,⟨(R u49 (R u21 Z2700 21) 49),Z6568,(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩⟩,⟨⟨Z357,Z3826,Z7561,Z357⟩,⟨(R Z1357 u89 89),Z5038,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2161,Z5764,Z2161,Z2161⟩,⟨Z2962,Z6957,Z2962,Z2962⟩⟩,⟨⟨Z659,Z4106,Z7750,Z659⟩,⟨(R u32 Z1535 32),(R Z5176 u126 126),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨Z3115,Z7087,Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4418,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1760 u97 97),Z5378,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2411 48),Z6338,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3392,Z7214,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z267,Z3656,Z7472,Z267⟩,⟨Z1199,Z4798,Z1199,Z1199⟩,⟨Z2018,Z5649,Z2018,Z2018⟩,⟨Z2787,Z6664,Z2787,Z2787⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3859,Z7595,(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5072,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2182,(R Z5800 u126 126),Z2182,Z2182⟩,⟨Z3009,(R Z6989 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z697,Z4174,Z7804,Z697⟩,⟨(R u32 Z1581 32),Z5225,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2326,Z6168,Z2326,Z2326⟩,⟨Z3157,(R Z7122 u89 89),Z3157,Z3157⟩⟩,⟨⟨(R Z983 u67 67),(R Z4506 u126 126),(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R u99 Z1847 99),Z5453,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u48 Z2465 48),Z6386,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3446,Z7249,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z294,Z3701,Z7497,Z294⟩,⟨(R u96 Z1236 96),Z4869,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z5698,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2833,Z6893,Z2833,Z2833⟩⟩,⟨⟨(R u75 Z548 75),Z3878,(R Z7689 u89 89),(R u75 Z548 75)⟩,⟨(R u96 Z1458 96),Z5114,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u99 (R u75 Z2224 75) 99),(R Z5858 u126 126),(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,⟨(R Z3046 u115 115),Z7016,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z739,Z4266,Z7851,Z739⟩,⟨(R u32 Z1636 32),Z5265,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2344,Z6208,Z2344,Z2344⟩,⟨Z3248,Z7150,Z3248,Z3248⟩⟩,⟨⟨Z1024,Z4578,Z1024,Z1024⟩,⟨(R (R Z1897 u5 5) u33 33),Z5529,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u112 Z2484 112),Z6444,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3489,Z7280,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3543,Z7419,(R u65 Z70 65)⟩,⟨(R u21 Z1103 21),Z4694,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u118 Z1956 118),(R Z5564 u126 126),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2674,(R Z6529 u89 89),Z2674,Z2674⟩⟩,⟨⟨Z336,Z3767,Z7540,Z336⟩,⟨Z1317,Z5011,Z1317,Z1317⟩,⟨Z2121,Z5733,Z2121,Z2121⟩,⟨(R u118 Z2882 118),Z6936,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z628,Z4034,(R Z7722 u89 89),Z628⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5155 u126 126),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),Z6052,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3093,(R Z7071 u89 89),Z3093,Z3093⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4370,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z5330,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),Z6310,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3324,Z7196,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3618,Z7450,(R u68 (R Z192 u67 67) 68)⟩,⟨(R u21 Z1163 21),Z4757,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2001,(R Z5582 u126 126),Z2001,Z2001⟩,⟨(R u113 Z2718 113),Z6615,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z379 u4 4),Z3830,(R Z7578 u89 89),(R Z379 u4 4)⟩,⟨Z1362,Z5053,Z1362,Z1362⟩,⟨Z2167,(R Z5777 u126 126),Z2167,Z2167⟩,⟨(R (R Z2971 u50 50) u57 57),Z6963,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z666 u73 73),Z4126,Z7757,(R Z666 u73 73)⟩,⟨(R u96 Z1556 96),(R Z5185 u126 126),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2303,Z6115,Z2303,Z2303⟩,⟨Z3125,Z7093,Z3125,Z3125⟩⟩,⟨⟨Z930,Z4434,Z930,Z930⟩,⟨(R u99 Z1796 99),Z5393,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2431 112),Z6345,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3397,Z7220,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3665,Z7478,(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z4825,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u99 Z2022 99),Z5660,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2796,Z6696,Z2796,Z2796⟩⟩,⟨⟨Z500,Z3863,Z7608,Z500⟩,⟨(R u32 Z1430 32),Z5081,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2186,Z5815,Z2186,Z2186⟩,⟨(R (R Z3023 u51 51) u57 57),Z6994,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z706,Z4190,Z7812,Z706⟩,⟨(R u96 Z1601 96),Z5240,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2330,Z6181,Z2330,Z2330⟩,⟨(R Z3180 u54 54),(R Z7127 u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4522,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u99 Z1852 99),Z5505,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u112 Z2472 112),Z6391,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3452,Z7255,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z298,Z3708,(R Z7512 u89 89),Z298⟩,⟨(R u96 Z1244 96),Z4900,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),(R Z5703 u126 126),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2838 u115 115),Z6898,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3883,(R Z7694 u89 89),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u21 Z1477 21),Z5127,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u99 Z2229 99),Z5865,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3051 u115 115),Z7021,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z747 u11 11),Z4286,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1642 32),Z5270,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2348,Z6221,Z2348,Z2348⟩,⟨Z3252,Z7155,Z3252,Z3252⟩⟩,⟨⟨(R u68 Z1031 68),Z4610,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1907,Z5535,Z1907,Z1907⟩,⟨(R u113 Z2515 113),(R Z6501 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,Z7291,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3515,Z7404,(R u65 Z22 65)⟩,⟨(R u21 Z1051 21),(R Z4642 u126 126),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1922 u97 97),Z5541,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2645,(R Z6508 u89 89),Z2645,Z2645⟩⟩,⟨⟨Z309,Z3735,(R Z7519 u89 89),Z309⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4914,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),Z5712,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2862 u54 54),Z6904,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R Z588 u11 11),Z3982,(R Z7708 u89 89),(R Z588 u11 11)⟩,⟨(R u21 Z1483 21),Z5140,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u75 Z2234 75),(R Z5871 u126 126),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3066,Z7039,Z3066,Z3066⟩⟩,⟨⟨(R u75 Z763 75),(R Z4306 u126 126),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1647 96),Z5287,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2359 48),Z6228,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3262,Z7167,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3560,(R Z7436 u89 89),(R u68 Z181 68)⟩,⟨(R u118 Z1140 118),Z4718,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1962 118),(R Z5570 u126 126),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2679 u115 115),Z6544,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R Z347 u67 67),Z3793,Z7546,(R Z347 u67 67)⟩,⟨Z1333,(R Z5019 u126 126),Z1333,Z1333⟩,⟨Z2136,Z5747,Z2136,Z2136⟩,⟨(R u113 Z2930 113),Z6945,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z646,Z4066,Z7741,Z646⟩,⟨(R u32 Z1522 32),Z5164,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z6076,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3104,Z7078,Z3104,Z3104⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4390,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5339,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z6322,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,(R Z7204 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3635,Z7464,(R u65 Z233 65)⟩,⟨Z1192,Z4773,Z1192,Z1192⟩,⟨(R u99 Z2009 99),Z5597,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨(R u118 Z2770 118),Z6632,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z403,Z3848,(R Z7586 u89 89),Z403⟩,⟨(R u75 Z1403 75),Z5063,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2172,Z5785,Z2172,Z2172⟩,⟨(R (R Z2994 u114 114) u126 126),Z6969,(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩⟩,⟨⟨Z676,Z4146,Z7767,Z676⟩,⟨(R u32 Z1574 32),(R Z5192 u126 126),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2310,Z6132,Z2310,Z2310⟩,⟨Z3150,Z7100,Z3150,Z3150⟩⟩,⟨⟨Z936,Z4454,Z936,Z936⟩,⟨Z1818,(R Z5410 u126 126),Z1818,Z1818⟩,⟨(R u112 Z2436 112),(R Z6358 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3420,(R Z7240 u89 89),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z282,Z3674,Z7487,Z282⟩,⟨(R u32 Z1216 32),(R Z4857 u126 126),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),Z5683,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2810 u51 51),Z6712,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z506 u73 73),Z3871,Z7615,(R Z506 u73 73)⟩,⟨(R u96 Z1445 96),Z5091,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2201,(R Z5833 u126 126),Z2201,Z2201⟩,⟨Z3031,Z7000,Z3031,Z3031⟩⟩,⟨⟨Z718,Z4222,Z7817,Z718⟩,⟨(R u96 Z1606 96),Z5258,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2337,(R Z6192 u89 89),Z2337,Z2337⟩,⟨Z3222,Z7134,Z3222,Z3222⟩⟩,⟨⟨(R Z1014 u4 4),Z4542,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u68 Z1860 68),Z5520,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2477 112),(R Z6405 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3460,Z7269,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3522,Z7409,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4658,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1931,Z5548,Z1931,Z1931⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6519 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u3 Z319 3),Z3759,Z7524,(R u3 Z319 3)⟩,⟨Z1309,Z4931,Z1309,Z1309⟩,⟨Z2084,Z5718,Z2084,Z2084⟩,⟨(R u118 Z2867 118),Z6910,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4006,(R Z7712 u89 89),(R u75 (R u68 Z599 68) 75)⟩,⟨Z1489,Z5145,Z1489,Z1489⟩,⟨(R u48 Z2247 48),Z5942,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3075,Z7045,Z3075,Z3075⟩⟩,⟨⟨Z770,Z4326,Z770,Z770⟩,⟨(R u96 Z1651 96),Z5298,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2363 48),Z6297,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7172,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3572,(R Z7441 u89 89),(R u68 Z185 68)⟩,⟨(R u21 Z1149 21),Z4741,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u118 Z1969 118),(R Z5575 u126 126),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 (R u21 Z2694 21) 49),Z6560,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩⟩,⟨⟨(R Z352 u67 67),Z3821,Z7551,(R Z352 u67 67)⟩,⟨(R Z1354 u89 89),Z5030,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2146,Z5751,Z2146,Z2146⟩,⟨Z2946,Z6952,Z2946,Z2946⟩⟩,⟨⟨Z653,Z4094,Z7746,Z653⟩,⟨(R u32 Z1532 32),Z5171,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),Z6096,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3109,Z7082,Z3109,Z3109⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4406,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1751,Z5372,Z1751,Z1751⟩,⟨(R u48 Z2408 48),Z6328,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3372,Z7211,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z261,Z3652,Z7468,Z261⟩,⟨(R Z1196 u85 85),Z4791,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u99 Z2015 99),(R Z5606 u126 126),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6648,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z475,Z3854,Z7591,Z475⟩,⟨Z1413,Z5069,Z1413,Z1413⟩,⟨Z2179,Z5795,Z2179,Z2179⟩,⟨Z2999,(R Z6985 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z692,Z4162,Z7800,Z692⟩,⟨(R u32 Z1578 32),Z5217,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2314,Z6159,Z2314,Z2314⟩,⟨(R Z3154 u126 126),(R Z7118 u89 89),(R Z3154 u126 126),(R Z3154 u126 126)⟩⟩,⟨⟨(R u3 Z953 3),Z4470,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R Z1844 u4 4),Z5414,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2458 48),Z6372,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,(R Z7245 u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z289,Z3684,Z7493,Z289⟩,⟨(R u96 Z1229 96),Z4862,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z5690,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2822,Z6888,Z2822,Z2822⟩⟩,⟨⟨(R Z510 u73 73),Z3875,Z7627,(R Z510 u73 73)⟩,⟨(R u96 Z1452 96),Z5104,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u99 Z2217 99),(R Z5848 u126 126),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3038,Z7013,Z3038,Z3038⟩⟩,⟨⟨Z723,Z4254,Z7829,Z723⟩,⟨(R u32 Z1628 32),Z5262,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2341,Z6203,Z2341,Z2341⟩,⟨Z3234,Z7146,Z3234,Z3234⟩⟩,⟨⟨(R u68 Z1021 68),Z4562,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1892 u33 33),Z5525,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u112 Z2481 112),Z6428,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3465,Z7274,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3531,Z7415,(R u65 Z67 65)⟩,⟨(R u21 Z1096 21),Z4678,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u118 Z1953 118),Z5561,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2671,(R Z6524 u89 89),Z2671,Z2671⟩⟩,⟨⟨Z330,Z3763,Z7529,Z330⟩,⟨Z1314,Z5001,Z1314,Z1314⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5728,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2876,Z6932,Z2876,Z2876⟩⟩,⟨⟨Z618,Z4022,(R Z7717 u89 89),Z618⟩,⟨(R (R Z1514 u85 85) u89 89),Z5150,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2254 48),Z6036,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3081,Z7052,Z3081,Z3081⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4350,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z5306,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2378 112),(R Z6306 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7192,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3615,Z7446,(R u68 (R Z189 u67 67) 68)⟩,⟨(R u21 Z1160 21),Z4751,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1991,(R Z5579 u126 126),Z1991,Z1991⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6604,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z375 u4 4),Z3827,Z7562,(R Z375 u4 4)⟩,⟨(R Z1358 u89 89),(R Z5040 u126 126),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2162,Z5770,Z2162,Z2162⟩,⟨Z2965,Z6958,Z2965,Z2965⟩⟩,⟨⟨Z660,Z4110,Z7751,Z660⟩,⟨(R u96 Z1546 96),Z5179,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2300,Z6111,Z2300,Z2300⟩,⟨Z3119,Z7088,Z3119,Z3119⟩⟩,⟨⟨Z920,Z4422,Z920,Z920⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z5380 u126 126),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2428 112),Z6340,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3393,(R Z7216 u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3658,Z7473,(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1200 u85 85),Z4808,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2019,Z5651,Z2019,Z2019⟩,⟨Z2789,Z6668,Z2789,Z2789⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3860,Z7596,(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z5077,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2183,Z5801,Z2183,Z2183⟩,⟨Z3018,(R Z6990 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z702,Z4178,Z7805,Z702⟩,⟨(R u32 Z1582 32),Z5227,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2327,Z6174,Z2327,Z2327⟩,⟨Z3164,(R Z7124 u89 89),Z3164,Z3164⟩⟩,⟨⟨(R Z984 u115 115),Z4510,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u99 (R u68 Z1848 68) 99),Z5459,(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,⟨(R u48 Z2468 48),Z6388,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3447,Z7250,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z295,Z3703,Z7498,Z295⟩,⟨(R u96 Z1238 96),Z4875,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),(R Z5700 u126 126),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2834 u115 115),Z6894,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R u75 Z557 75),Z3879,(R Z7690 u89 89),(R u75 Z557 75)⟩,⟨Z1466,Z5116,Z1466,Z1466⟩,⟨(R u75 Z2225 75),Z5859,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3047 u115 115),Z7018,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z740,Z4270,Z740,Z740⟩,⟨(R u32 Z1638 32),(R Z5266 u126 126),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2345,Z6210,Z2345,Z2345⟩,⟨Z3249,Z7151,Z3249,Z3249⟩⟩,⟨⟨(R u68 Z1025 68),(R Z4582 u126 126),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1899,(R Z5530 u126 126),Z1899,Z1899⟩,⟨(R u112 Z2485 112),Z6448,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3491,Z7287,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3553,Z7420,(R u65 Z71 65)⟩,⟨(R Z1121 u54 54),Z4698,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1957,Z5565,Z1957,Z1957⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6530 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z340,Z3769,Z7542,Z340⟩,⟨Z1321,Z5013,Z1321,Z1321⟩,⟨(R (R Z2131 u73 73) u97 97),Z5743,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2891,Z6939,Z2891,Z2891⟩⟩,⟨⟨Z634,Z4038,(R Z7727 u89 89),Z634⟩,⟨(R (R Z1518 u85 85) u89 89),Z5156,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R Z6058 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3094,Z7072,Z3094,Z3094⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4374,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,Z5332,Z1712,Z1712⟩,⟨(R Z2399 u126 126),Z6312,(R Z2399 u126 126),(R Z2399 u126 126)⟩,⟨Z3326,Z7199,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3619,Z7451,(R u65 Z221 65)⟩,⟨(R u21 Z1164 21),Z4758,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2002 u35 35),Z5583,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u113 Z2719 113),Z6616,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u68 Z380 68),Z3831,(R Z7580 u89 89),(R u68 Z380 68)⟩,⟨Z1371,(R Z5056 u126 126),Z1371,Z1371⟩,⟨Z2168,Z5780,Z2168,Z2168⟩,⟨Z2976,Z6964,Z2976,Z2976⟩⟩,⟨⟨(R Z667 u73 73),Z4130,Z7758,(R Z667 u73 73)⟩,⟨(R u96 Z1557 96),Z5186,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2306,Z6120,Z2306,Z2306⟩,⟨(R Z3130 u57 57),Z7094,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z931 u114 114),Z4438,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z5395 u126 126),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2432 112),Z6346,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3399,Z7223,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z275,Z3666,Z7483,Z275⟩,⟨(R u32 Z1209 32),Z4827,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2023,(R Z5661 u126 126),Z2023,Z2023⟩,⟨Z2797,Z6700,Z2797,Z2797⟩⟩,⟨⟨Z501,Z3866,Z7609,Z501⟩,⟨(R u32 Z1431 32),Z5082,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2187,(R Z5816 u126 126),Z2187,Z2187⟩,⟨(R (R Z3025 u51 51) u57 57),Z6995,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z714,Z4194,Z7813,Z714⟩,⟨(R u96 Z1602 96),Z5242,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2331,Z6182,Z2331,Z2331⟩,⟨Z3181,Z7129,Z3181,Z3181⟩⟩,⟨⟨Z989,Z4526,Z989,Z989⟩,⟨(R u99 (R u68 Z1853 68) 99),Z5507,(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,⟨(R u112 Z2473 112),Z6392,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3454,Z7256,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z299,Z3710,(R Z7514 u89 89),Z299⟩,⟨(R u96 Z1245 96),Z4902,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),Z5704,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2839 u115 115),Z6899,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z3884,(R Z7695 u89 89),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1479,Z5133,Z1479,Z1479⟩,⟨(R u99 (R u75 Z2230 75) 99),(R Z5866 u126 126),(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,⟨Z3052,Z7026,Z3052,Z3052⟩⟩,⟨⟨Z748,Z4290,Z748,Z748⟩,⟨(R u96 Z1643 96),Z5272,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),Z6222,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3253,Z7156,Z3253,Z3253⟩⟩,⟨⟨(R u68 Z1035 68),(R Z4614 u126 126),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1912,Z5537,Z1912,Z1912⟩,⟨(R u113 Z2517 113),(R Z6502 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,Z7398,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3517,Z7405,(R u65 Z29 65)⟩,⟨(R u21 Z1057 21),Z4646,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z1923 u97 97),Z5543,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2646,(R Z6510 u89 89),Z2646,Z2646⟩⟩,⟨⟨Z310,Z3739,(R Z7520 u89 89),Z310⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4916,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z5714,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2864 u54 54),(R Z6906 u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z3990,(R Z7709 u89 89),(R (R Z590 u4 4) u11 11)⟩,⟨(R u21 Z1484 21),Z5141,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u99 (R u75 Z2235 75) 99),(R Z5872 u126 126),(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,⟨Z3067,Z7040,Z3067,Z3067⟩⟩,⟨⟨(R u75 Z767 75),Z4310,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1648 96),Z5288,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),Z6230,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3264,Z7168,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3561,(R Z7437 u89 89),(R u68 Z182 68)⟩,⟨(R u118 Z1141 118),(R Z4722 u126 126),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1966 118),Z5571,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2681,Z6548,Z2681,Z2681⟩⟩,⟨⟨(R Z348 u67 67),Z3794,Z7548,(R Z348 u67 67)⟩,⟨Z1347,Z5022,Z1347,Z1347⟩,⟨Z2138,(R Z5748 u126 126),Z2138,Z2138⟩,⟨(R u113 Z2933 113),Z6946,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z647,Z4070,Z7742,Z647⟩,⟨(R u32 Z1523 32),Z5165,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),Z6080,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3105,Z7079,Z3105,Z3105⟩⟩,⟨⟨Z883,Z4394,Z883,Z883⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5362,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6323,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,Z7205,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3637,Z7465,(R u65 Z238 65)⟩,⟨Z1193,Z4774,Z1193,Z1193⟩,⟨(R u99 Z2010 99),Z5601,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u118 Z2776 118),Z6640,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z459,Z3849,(R Z7587 u89 89),Z459⟩,⟨(R u75 Z1405 75),Z5064,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2176,(R Z5786 u126 126),Z2176,Z2176⟩,⟨(R Z2996 u114 114),Z6970,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z678,Z4150,Z7768,Z678⟩,⟨(R u32 Z1575 32),Z5197,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2311,Z6144,Z2311,Z2311⟩,⟨Z3151,Z7103,Z3151,Z3151⟩⟩,⟨⟨Z941,Z4458,Z941,Z941⟩,⟨Z1830,Z5411,Z1830,Z1830⟩,⟨(R u112 Z2437 112),(R Z6360 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3433,(R Z7241 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z283,Z3675,Z7488,Z283⟩,⟨(R u32 Z1218 32),Z4858,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z5684,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2813 u51 51),Z6884,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R Z507 u73 73),Z3872,Z7617,(R Z507 u73 73)⟩,⟨(R u96 Z1446 96),Z5097,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2211 u11 11) u35 35),Z5834,(R (R Z2211 u11 11) u35 35),(R (R Z2211 u11 11) u35 35)⟩,⟨Z3032,Z7009,Z3032,Z3032⟩⟩,⟨⟨Z719,Z4230,Z7820,Z719⟩,⟨(R u96 Z1607 96),Z5259,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2338,Z6194,Z2338,Z2338⟩,⟨Z3223,Z7135,Z3223,Z3223⟩⟩,⟨⟨(R Z1015 u4 4),(R Z4546 u126 126),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1863 68),Z5521,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2478 112),(R Z6407 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3462,Z7270,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3524,Z7410,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4662,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R Z1948 u54 54),Z5550,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6520 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3760,Z7525,Z320⟩,⟨Z1310,Z4932,Z1310,Z1310⟩,⟨(R (R Z2105 u9 9) u33 33),Z5720,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u118 Z2869 118),Z6911,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4010,(R Z7714 u89 89),(R u75 (R u68 Z600 68) 75)⟩,⟨Z1502,(R Z5146 u126 126),Z1502,Z1502⟩,⟨(R u48 Z2248 48),Z5943,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3077,Z7046,Z3077,Z3077⟩⟩,⟨⟨Z774,Z4334,Z774,Z774⟩,⟨(R u96 Z1652 96),Z5303,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2364 48),Z6298,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7188,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3589,(R Z7442 u89 89),(R u68 Z186 68)⟩,⟨(R u21 Z1151 21),Z4743,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u118 Z1970 118),Z5576,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 Z2698 49),Z6561,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z353,Z3823,Z7553,Z353⟩,⟨(R Z1355 u89 89),Z5032,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2156,(R Z5752 u126 126),Z2156,Z2156⟩,⟨Z2958,Z6953,Z2958,Z2958⟩⟩,⟨⟨Z654,Z4098,Z7747,Z654⟩,⟨(R u32 Z1533 32),Z5173,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),Z6098,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3113,(R Z7084 u89 89),Z3113,Z3113⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4410,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1756,Z5374,Z1756,Z1756⟩,⟨(R u48 Z2409 48),Z6334,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3375,Z7212,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z262,Z3653,Z7470,Z262⟩,⟨(R Z1197 u85 85),Z4793,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u99 Z2016 99),Z5624,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R (R u118 (R Z2785 u114 114) 118) u126 126),Z6652,(R (R u118 (R Z2785 u114 114) 118) u126 126),(R (R u118 (R Z2785 u114 114) 118) u126 126)⟩⟩,⟨⟨Z478,Z3855,Z7593,Z478⟩,⟨(R u32 Z1414 32),Z5070,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2180,Z5797,Z2180,Z2180⟩,⟨Z3005,(R Z6986 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z694,Z4166,Z7801,Z694⟩,⟨(R u32 Z1579 32),Z5221,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2315,Z6160,Z2315,Z2315⟩,⟨(R Z3155 u126 126),(R Z7120 u89 89),(R Z3155 u126 126),(R Z3155 u126 126)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4486,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u99 Z1845 99),Z5416,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u48 Z2461 48),Z6376,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3439,(R Z7246 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z292,Z3697,Z7494,Z292⟩,⟨(R u96 Z1232 96),Z4864,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z5692,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2823,(R Z6890 u89 89),Z2823,Z2823⟩⟩,⟨⟨(R u75 Z544 75),Z3876,Z7629,(R u75 Z544 75)⟩,⟨(R u96 Z1456 96),Z5108,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2219 75),Z5849,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3041,Z7014,Z3041,Z3041⟩⟩,⟨⟨Z724,Z4258,Z7830,Z724⟩,⟨(R u32 Z1629 32),Z5263,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2342,Z6204,Z2342,Z2342⟩,⟨Z3235,Z7148,Z3235,Z3235⟩⟩,⟨⟨Z1022,Z4566,Z1022,Z1022⟩,⟨(R (R Z1894 u5 5) u33 33),Z5526,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2482 112),Z6436,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3467,Z7275,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3533,Z7416,(R u65 Z68 65)⟩,⟨(R u21 Z1100 21),Z4682,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1954,Z5562,Z1954,Z1954⟩,⟨Z2672,(R Z6526 u89 89),Z2672,Z2672⟩⟩,⟨⟨Z334,Z3764,Z7530,Z334⟩,⟨Z1315,Z5007,Z1315,Z1315⟩,⟨Z2110,(R Z5730 u126 126),Z2110,Z2110⟩,⟨(R u118 Z2878 118),Z6933,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z621,Z4026,(R Z7719 u89 89),Z621⟩,⟨(R Z1515 u89 89),Z5151,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2255 48),Z6042,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3087,Z7068,Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4358,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),Z5309,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2385 112),(R Z6307 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3318,Z7194,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3616,Z7447,(R u68 (R Z190 u67 67) 68)⟩,⟨(R u21 Z1161 21),Z4752,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1993,Z5580,Z1993,Z1993⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6608,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z377,Z3828,Z7563,Z377⟩,⟨Z1359,Z5043,Z1359,Z1359⟩,⟨Z2164,Z5771,Z2164,Z2164⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6960 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z664,(R Z4114 u126 126),Z7752,Z664⟩,⟨(R u96 Z1547 96),Z5183,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2301,Z6112,Z2301,Z2301⟩,⟨Z3120,Z7091,Z3120,Z3120⟩⟩,⟨⟨Z921,Z4426,Z921,Z921⟩,⟨(R (R Z1762 u97 97) u114 114),Z5381,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2429 112),Z6342,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3394,Z7217,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3660,Z7476,(R (R Z269 u2 2) u5 5)⟩,⟨Z1201,Z4816,Z1201,Z1201⟩,⟨(R u99 Z2020 99),(R Z5652 u126 126),(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z2791,Z6672,Z2791,Z2791⟩⟩,⟨⟨Z497,Z3861,Z7605,Z497⟩,⟨(R u32 Z1425 32),Z5078,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2184,Z5810,Z2184,Z2184⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6991 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z703,(R Z4182 u126 126),Z7806,Z703⟩,⟨(R u96 Z1599 96),Z5230,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2328,Z6178,Z2328,Z2328⟩,⟨Z3165,(R Z7125 u89 89),Z3165,Z3165⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4514,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u99 Z1850 99),Z5463,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u48 Z2469 48),Z6389,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3449,Z7251,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z296,Z3704,Z7499,Z296⟩,⟨(R u96 Z1241 96),Z4885,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z5701,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2835 u115 115),Z6895,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3880,(R Z7691 u89 89),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u21 Z1475 21),Z5120,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u99 Z2226 99),(R Z5862 u126 126),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R Z3049 u115 115),Z7019,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z745 u11 11),Z4278,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1639 32),Z5267,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2346,Z6212,Z2346,Z2346⟩,⟨Z3250,Z7152,Z3250,Z3250⟩⟩,⟨⟨(R u68 Z1027 68),Z4594,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1901,Z5531,Z1901,Z1901⟩,⟨(R u112 Z2487 112),(R Z6494 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3493,Z7289,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3555,Z7421,(R u3 (R u1 Z100 1) 3)⟩,⟨(R u118 Z1134 118),(R Z4702 u126 126),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1958 118),Z5567,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6532 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z341,Z3771,Z7543,Z341⟩,⟨Z1324,Z5014,Z1324,Z1324⟩,⟨(R (R Z2133 u73 73) u97 97),Z5744,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2921 113),Z6940,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z4042 u126 126),(R Z7728 u89 89),(R (R Z639 u5 5) u9 9)⟩,⟨Z1519,Z5158,Z1519,Z1519⟩,⟨(R u112 Z2269 112),(R Z6060 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3099,Z7074,Z3099,Z3099⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4378,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1723,Z5334,Z1723,Z1723⟩,⟨Z2401,Z6318,Z2401,Z2401⟩,⟨Z3328,Z7200,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3620,Z7452,(R u65 Z225 65)⟩,⟨Z1167,Z4760,Z1167,Z1167⟩,⟨(R u99 Z2004 99),(R Z5584 u126 126),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u113 Z2724 113),Z6620,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u68 Z386 68),Z3832,(R Z7581 u89 89),(R u68 Z386 68)⟩,⟨Z1375,Z5057,Z1375,Z1375⟩,⟨Z2169,(R Z5781 u126 126),Z2169,Z2169⟩,⟨Z2982,Z6965,Z2982,Z2982⟩⟩,⟨⟨(R Z669 u73 73),Z4134,Z7763,(R Z669 u73 73)⟩,⟨(R u96 Z1559 96),(R Z5188 u126 126),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2307,(R Z6127 u89 89),Z2307,Z2307⟩,⟨(R Z3131 u57 57),(R Z7096 u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z932 u114 114),Z4442,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R Z5401 u126 126),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2433 112),Z6347,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3412,Z7224,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z276,Z3668,Z7484,Z276⟩,⟨(R u32 Z1210 32),Z4831,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2027,Z5662,Z2027,Z2027⟩,⟨Z2802,Z6704,Z2802,Z2802⟩⟩,⟨⟨Z503,Z3868,Z7610,Z503⟩,⟨(R u32 Z1432 32),Z5083,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2188,Z5819,Z2188,Z2188⟩,⟨Z3026,Z6997,Z3026,Z3026⟩⟩,⟨⟨Z715,Z4198,Z7814,Z715⟩,⟨(R u96 Z1603 96),Z5247,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,Z6183,Z2332,Z2332⟩,⟨(R Z3182 u54 54),Z7130,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z990,Z4530,Z990,Z990⟩,⟨(R u99 (R u68 Z1854 68) 99),(R Z5508 u126 126),(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,⟨(R u112 Z2474 112),Z6396,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3455,Z7265,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z300,Z3716,(R Z7515 u89 89),Z300⟩,⟨(R u96 Z1247 96),(R Z4903 u126 126),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R Z5705 u126 126),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2840,Z6900,Z2840,Z2840⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3885,(R Z7696 u89 89),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u21 Z1480 21),Z5137,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u75 Z2231 75),Z5867,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3054,Z7031,Z3054,Z3054⟩⟩,⟨⟨(R Z749 u11 11),Z4294,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1644 96),Z5273,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),Z6223,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3258,Z7157,Z3258,Z3258⟩⟩,⟨⟨Z1037,Z4618,Z1037,Z1037⟩,⟨(R Z1918 u97 97),Z5538,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2519 113),(R Z6503 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,(R Z7400 u89 89),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3519,Z7407,(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4650,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1924,Z5544,Z1924,Z1924⟩,⟨Z2647,(R Z6512 u89 89),Z2647,Z2647⟩⟩,⟨⟨(R u3 Z317 3),Z3756,(R Z7521 u89 89),(R u3 Z317 3)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4920,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),(R Z5715 u126 126),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2865,Z6907,Z2865,Z2865⟩⟩,⟨⟨(R Z591 u4 4),Z3994,(R Z7710 u89 89),(R Z591 u4 4)⟩,⟨Z1485,Z5143,Z1485,Z1485⟩,⟨Z2242,Z5895,Z2242,Z2242⟩,⟨Z3073,(R Z7042 u89 89),Z3073,Z3073⟩⟩,⟨⟨(R u75 Z768 75),Z4314,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1649 96),Z5291,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),Z6232,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7169,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3564,(R Z7438 u89 89),(R u68 Z183 68)⟩,⟨(R Z1142 u85 85),(R Z4730 u126 126),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 Z1967 118),Z5573,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2692 49),Z6556,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z349 u67 67),Z3799,Z7549,(R Z349 u67 67)⟩,⟨Z1352,Z5028,Z1352,Z1352⟩,⟨Z2144,Z5749,Z2144,Z2144⟩,⟨(R u113 Z2936 113),(R Z6948 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z648,Z4078,Z7744,Z648⟩,⟨(R u32 Z1530 32),Z5167,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),Z6088,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3107,Z7080,Z3107,Z3107⟩⟩,⟨⟨Z894,Z4398,Z894,Z894⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5368,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6324,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,Z7207,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3639,Z7466,(R Z244 u85 85)⟩,⟨Z1194,Z4779,Z1194,Z1194⟩,⟨Z2013,Z5603,Z2013,Z2013⟩,⟨(R (R u118 (R Z2781 u114 114) 118) u126 126),Z6642,(R (R u118 (R Z2781 u114 114) 118) u126 126),(R (R u118 (R Z2781 u114 114) 118) u126 126)⟩⟩,⟨⟨Z471,Z3850,Z7589,Z471⟩,⟨(R u75 Z1406 75),Z5065,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2177,Z5787,Z2177,Z2177⟩,⟨(R (R Z2997 u114 114) u126 126),(R Z6982 u89 89),(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩⟩,⟨⟨Z679,Z4154,Z7797,Z679⟩,⟨(R u32 Z1576 32),Z5203,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2312,Z6148,Z2312,Z2312⟩,⟨(R Z3152 u126 126),Z7104,(R Z3152 u126 126),(R Z3152 u126 126)⟩⟩,⟨⟨(R u3 Z942 3),(R Z4462 u126 126),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R Z1840 u4 4) u35 35),Z5412,(R (R Z1840 u4 4) u35 35),(R (R Z1840 u4 4) u35 35)⟩,⟨(R u48 Z2456 48),Z6364,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3434,(R Z7242 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z287,Z3677,(R Z7490 u89 89),Z287⟩,⟨(R u32 Z1219 32),Z4860,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z5686,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2816,Z6886,Z2816,Z2816⟩⟩,⟨⟨(R Z508 u73 73),Z3873,Z7620,(R Z508 u73 73)⟩,⟨(R u96 Z1450 96),(R Z5100 u126 126),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2212 u11 11),(R Z5837 u126 126),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3035,Z7010,Z3035,Z3035⟩⟩,⟨⟨Z720,Z4234,Z7821,Z720⟩,⟨(R u96 Z1608 96),Z5260,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2339,Z6196,Z2339,Z2339⟩,⟨Z3226,Z7136,Z3226,Z3226⟩⟩,⟨⟨(R u68 Z1018 68),Z4550,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1871,Z5522,Z1871,Z1871⟩,⟨(R u112 Z2479 112),Z6412,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3463,Z7271,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3525,(R Z7412 u89 89),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R Z4666 u126 126),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R Z1950 u54 54),Z5558,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6521 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z328,Z3761,Z7527,Z328⟩,⟨Z1312,Z4960,Z1312,Z1312⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5724,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z2870 118),Z6914,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u68 Z605 68),Z4014,(R Z7715 u89 89),(R u68 Z605 68)⟩,⟨Z1508,Z5147,Z1508,Z1508⟩,⟨(R u48 Z2249 48),Z5946,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3078,Z7049,Z3078,Z3078⟩⟩,⟨⟨Z777,Z4342,Z777,Z777⟩,⟨(R u96 Z1653 96),Z5304,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2375 112),Z6299,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7189,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3613,(R Z7443 u89 89),(R u68 Z187 68)⟩,⟨(R u21 Z1152 21),Z4745,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1972,Z5577,Z1972,Z1972⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6564,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z356,Z3824,Z7556,Z356⟩,⟨(R Z1356 u89 89),Z5036,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2159,Z5761,Z2159,Z2159⟩,⟨Z2959,Z6956,Z2959,Z2959⟩⟩,⟨⟨Z658,Z4102,Z7748,Z658⟩,⟨(R u32 Z1534 32),Z5174,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),Z6100,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3114,Z7085,Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z4414 u126 126),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5376,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2410 48),Z6336,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3378,Z7213,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z263,Z3654,Z7471,Z263⟩,⟨(R Z1198 u85 85),(R Z4797 u126 126),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2017,Z5640,Z2017,Z2017⟩,⟨(R (R u118 (R Z2786 u114 114) 118) u126 126),Z6660,(R (R u118 (R Z2786 u114 114) 118) u126 126),(R (R u118 (R Z2786 u114 114) 118) u126 126)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3856,Z7594,(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),(R Z5071 u126 126),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2181,Z5799,Z2181,Z2181⟩,⟨Z3006,(R Z6988 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z695,Z4170,Z7802,Z695⟩,⟨(R u32 Z1580 32),Z5224,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2319,Z6164,Z2319,Z2319⟩,⟨(R Z3156 u126 126),(R Z7121 u89 89),(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨Z967,Z4494,Z967,Z967⟩,⟨(R u99 Z1846 99),(R Z5417 u126 126),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u48 Z2462 48),Z6380,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3445,(R Z7247 u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z293,Z3699,Z7495,Z293⟩,⟨(R u96 Z1235 96),Z4867,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z5697,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2827,Z6891,Z2827,Z2827⟩⟩,⟨⟨(R u75 Z545 75),Z3877,Z7632,(R u75 Z545 75)⟩,⟨(R u96 Z1457 96),Z5110,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u99 Z2223 99),(R Z5852 u126 126),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3044,Z7015,Z3044,Z3044⟩⟩,⟨⟨Z738,Z4262,Z7841,Z738⟩,⟨(R u32 Z1633 32),Z5264,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2343,Z6206,Z2343,Z2343⟩,⟨Z3236,Z7149,Z3236,Z3236⟩⟩,⟨⟨(R u68 Z1023 68),Z4570,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5528,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2483 112),Z6440,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3488,Z7276,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3540,Z7417,(R u65 Z69 65)⟩,⟨(R u21 Z1101 21),(R Z4686 u126 126),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1955,Z5563,Z1955,Z1955⟩,⟨Z2673,(R Z6528 u89 89),Z2673,Z2673⟩⟩,⟨⟨Z335,Z3765,Z7539,Z335⟩,⟨Z1316,(R Z5010 u126 126),Z1316,Z1316⟩,⟨Z2112,Z5731,Z2112,Z2112⟩,⟨(R u118 Z2879 118),(R Z6935 u89 89),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z622,Z4030,(R Z7720 u89 89),Z622⟩,⟨(R Z1516 u85 85),Z5153,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2259 48),Z6044,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3092,Z7069,Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4362 u126 126),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),(R Z5312 u126 126),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2387 112),(R Z6308 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3322,Z7195,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3617,Z7449,(R u68 (R Z191 u67 67) 68)⟩,⟨(R u21 Z1162 21),Z4754,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1997,Z5581,Z1997,Z1997⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6613,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z378 u4 4),Z3829,Z7565,(R Z378 u4 4)⟩,⟨Z1360,(R Z5052 u126 126),Z1360,Z1360⟩,⟨Z2166,(R Z5772 u126 126),Z2166,Z2166⟩,⟨(R (R Z2970 u50 50) u57 57),Z6961,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z665 u73 73),Z4122,Z7753,(R Z665 u73 73)⟩,⟨(R u96 Z1548 96),Z5184,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2302,Z6114,Z2302,Z2302⟩,⟨Z3121,Z7092,Z3121,Z3121⟩⟩,⟨⟨Z926,Z4430,Z926,Z926⟩,⟨(R (R Z1763 u97 97) u114 114),Z5389,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2430 112),Z6344,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3395,Z7219,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3661,Z7477,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1203 32),Z4819,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u99 Z2021 99),Z5658,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2795,Z6692,Z2795,Z2795⟩⟩,⟨⟨Z498,Z3862,Z7606,Z498⟩,⟨(R u32 Z1426 32),Z5080,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2185,Z5813,Z2185,Z2185⟩,⟨(R (R Z3021 u51 51) u57 57),Z6993,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z704,Z4186,Z7807,Z704⟩,⟨(R u96 Z1600 96),Z5236,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2329,Z6180,Z2329,Z2329⟩,⟨(R Z3179 u54 54),(R Z7126 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4518,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u99 (R u68 Z1851 68) 99),Z5502,(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,⟨(R u48 Z2471 48),Z6390,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3451,Z7253,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z297,Z3706,Z7500,Z297⟩,⟨(R u96 Z1242 96),(R Z4899 u126 126),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),Z5702,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2836 u115 115),Z6897,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3881,(R Z7693 u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1476,Z5122,Z1476,Z1476⟩,⟨(R u75 Z2228 75),(R Z5864 u126 126),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3050 u115 115),Z7020,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z746 u11 11),Z4282,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1640 32),Z5269,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2347,Z6220,Z2347,Z2347⟩,⟨Z3251,Z7154,Z3251,Z3251⟩⟩,⟨⟨(R u68 Z1029 68),Z4602,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1906,Z5534,Z1906,Z1906⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6496 u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3495,Z7290,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z3557,Z7422,(R u68 Z178 68)⟩,⟨(R u118 Z1137 118),Z4706,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1959,Z5568,Z1959,Z1959⟩,⟨(R (R Z2677 u114 114) u115 115),Z6540,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z342,Z3773,Z7544,Z342⟩,⟨Z1327,Z5015,Z1327,Z1327⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z5745 u126 126),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2924 113),Z6943,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4050,(R Z7729 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1520 32),Z5160,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),Z6072,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3101,Z7075,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4382,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5336,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z6320,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,Z7201,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3632,Z7461,(R u65 Z227 65)⟩,⟨Z1173,Z4763,Z1173,Z1173⟩,⟨Z2006,Z5585,Z2006,Z2006⟩,⟨(R u118 Z2763 118),Z6624,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u68 Z391 68),Z3842,(R Z7584 u89 89),(R u68 Z391 68)⟩,⟨(R Z1381 u11 11),Z5058,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2170,Z5782,Z2170,Z2170⟩,⟨Z2988,Z6967,Z2988,Z2988⟩⟩,⟨⟨(R Z670 u73 73),Z4138,Z7764,(R Z670 u73 73)⟩,⟨Z1572,Z5189,Z1572,Z1572⟩,⟨Z2308,(R Z6128 u89 89),Z2308,Z2308⟩,⟨Z3143,Z7097,Z3143,Z3143⟩⟩,⟨⟨(R Z933 u114 114),Z4446,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5404,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2434 112),Z6348,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3417,Z7226,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z277,Z3670,Z7485,Z277⟩,⟨(R u32 Z1212 32),Z4848,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2030,Z5671,Z2030,Z2030⟩,⟨Z2803,Z6708,Z2803,Z2803⟩⟩,⟨⟨Z504,Z3869,Z7611,Z504⟩,⟨(R u96 Z1440 96),(R Z5086 u126 126),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,(R Z5830 u126 126),Z2189,Z2189⟩,⟨Z3028,Z6998,Z3028,Z3028⟩⟩,⟨⟨Z716,Z4202,Z7815,Z716⟩,⟨(R u96 Z1604 96),Z5253,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,Z6184,Z2333,Z2333⟩,⟨(R Z3184 u54 54),Z7131,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z991,Z4534,Z991,Z991⟩,⟨Z1856,Z5514,Z1856,Z1856⟩,⟨(R u112 Z2475 112),Z6398,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3456,Z7266,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3724,(R Z7516 u89 89),(R u3 Z305 3)⟩,⟨Z1255,Z4904,Z1255,Z1255⟩,⟨(R u112 Z2070 112),Z5706,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2846,Z6902,Z2846,Z2846⟩⟩,⟨⟨Z565,Z3886,(R Z7705 u89 89),Z565⟩,⟨(R u21 Z1481 21),Z5138,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u99 Z2232 99),(R Z5868 u126 126),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3055,Z7033,Z3055,Z3055⟩⟩,⟨⟨(R u75 Z761 75),Z4298,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1645 96),Z5278,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),Z6224,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3260,Z7159,Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1044 21),Z4626,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1919 u97 97),Z5539,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R Z6504 u89 89),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,⟨Z3510,Z7401,Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38971 ok38971)
