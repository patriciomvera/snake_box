import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s37815 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3473729) (lf 7748380193164053757978) (lf 1138821)) (node (lf 11068316686594672459788) (lf 7600842271570151194654) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832738501) (lf 141296639524876) (lf 14832738501) (lf 14832738501)) (node (lf 16913105068) (lf 1098969576328445960) (lf 16913105068) (lf 16913105068))) (node (node (lf 43433863667727) (lf 3457393) (lf 7748515306650433257508) (lf 43433863667727)) (node (lf 846777897163456660) (lf 9372062974519473537064) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 51132995624981) (lf 738678859909857306) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004367540) (lf 8781343810401557757964) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 117659959279762) (lf 1144050657881211000) (lf 1044950569250865202) (lf 117659959279762)) (node (lf 12685107373) (lf 9297996782744185028662) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 141302814277682) (lf 1794139) (lf 1794139)) (node (lf 138005018534075) (lf 91262820859918) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 270367) (lf 7822338305145354944536) (lf 270367) (lf 270367)) (node (lf 112713432342661) (lf 9298140911126400680014) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587355) (lf 882782497342062600) (lf 17114587355) (lf 17114587355)) (node (lf 3375377) (lf 9002704743684521541652) (lf 3375377) (lf 3375377)))) (node (node (node (lf 581641) (lf 3539273) (lf 7748515301152875118618) (lf 581641)) (node (lf 61026049777679) (lf 8855274911780210950174) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967755) (lf 88521021014030) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507191861423) (lf 1098986069003108360) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 936845490254913676) (lf 3449251) (lf 9224317882944665042980) (lf 936845490254913676)) (node (lf 135802505322663) (lf 9297978763947629002798) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771093) (lf 1157552657918656538) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204444672183) (lf 1044912086343630860) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1270064576834289691) (lf 8043492064049366286352) (lf 9224281871739832057924) (lf 1270064576834289691)) (node (lf 8523341871) (lf 9371927874227233570870) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139035) (lf 909835981346619425) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599005) (lf 134148203626510) (lf 16980599005) (lf 16980599005))) (node (node (lf 99517413499013) (lf 8855148809891132719132) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 9298239996915272777818) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 115454223958024) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244315) (lf 9002758786880050085908) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13624369291) (lf 3293523) (lf 9224281848650087874586) (lf 13624369291)) (node (lf 3288670225) (lf 9372026940224896368670) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 141301337702414) (lf 7583965261) (lf 7583965261)) (node (lf 16175194289) (lf 1044950569250865160) (lf 16175194289) (lf 16175194289))) (node (node (lf 86321931657363) (lf 3383707) (lf 9002893904764476096550) (lf 86321931657363)) (node (lf 12416622745) (lf 9371909855430677545006) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748167) (lf 1157533966891794468) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 882786895388639246) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8043618171440365453450) (lf 9297996761853464100880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 499761) (lf 7896161328929044070458) (lf 499761) (lf 499761)) (node (lf 9224371956382669815962) (lf 1157552661139882058) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204578889919) (lf 1107994367903711246) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 22542605918217) (lf 9371756723147742019612) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258756) (lf 137449759055994) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2900074) (lf 1107966880112607240) (lf 2900074) (lf 2900074)) (node (lf 3162407) (lf 9002902902068126203924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 112711552868493) (lf 3228003) (lf 747687701452734500) (lf 112711552868493)) (node (lf 168229171806259) (lf 8043618178033072422952) (lf 168229171806259) (lf 168229171806259)) (node (lf 50033618231379) (lf 891801246838079508) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768852) (lf 738667307118739468) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7822230220957683957892) (lf 981891931754414110) (lf 9224443984833743274022) (lf 7822230220957683957892)) (node (lf 12819325083) (lf 9150485879449511854132) (lf 12819325083) (lf 12819325083)) (node (lf 5973385289) (lf 909818394999078950) (lf 5973385289) (lf 5973385289)) (node (lf 69827243630683) (lf 1044919782924828686) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 6936696433977169445004) (lf 6862891440528599253016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 2105529) (lf 9371909869724328706120) (lf 2105529) (lf 2105529)) (node (lf 16980353237) (lf 1157559260223012968) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 1126027458379579406) (lf 3187075) (lf 3187075))) (node (node (lf 8560118009301034123428) (lf 8043699236229295472668) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 981897982089117834) (lf 141300398063624) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355549880488) (lf 882795691481792520) (lf 136355549880488) (lf 136355549880488)) (node (lf 3277107) (lf 9224480003735157653524) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597579) (lf 3178821) (lf 9076545766473557393434) (lf 1597579)) (node (lf 12684992677) (lf 9297942726354516951070) (lf 12684992677) (lf 12684992677)) (node (lf 1695823) (lf 1157509776025010188) (lf 1695823) (lf 1695823)) (node (lf 62129856929839) (lf 108856349179912) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 26939175854093) (lf 3178869) (lf 7748524313849688014884) (lf 26939175854093)) (node (lf 1098981675319459988) (lf 8043708252224643252268) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327135043605) (lf 747682209196195866) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511255) (lf 7453223273088327909388) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10330573028833030774792) (lf 6420151563962208682000) (lf 1099005860212703282) (lf 10330573028833030774792)) (node (lf 12685058205) (lf 7896134305132256542774) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905947) (lf 137449758998578) (lf 52232909905947) (lf 52232909905947)) (node (lf 1135045111048782010) (lf 945847186716147726) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1319071) (lf 6198817663272125448220) (lf 1319071) (lf 1319071)) (node (lf 918844288368394372) (lf 9372062995410194464846) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14967038111) (lf 1071933684510195720) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 7231862348601457147924) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1677860873) (lf 3260747) (lf 9076680874462378754074) (lf 1677860873)) (node (lf 16040468655) (lf 8043681222930297585694) (lf 16040468655) (lf 16040468655)) (node (lf 131406606491851) (lf 91270269943822) (lf 131406606491851) (lf 131406606491851)) (node (lf 131957436039342) (lf 945864778902454280) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1269907) (lf 3219847) (lf 882796790993535014) (lf 1269907)) (node (lf 3825655833) (lf 8855337970971087274030) (lf 3825655833) (lf 3825655833)) (node (lf 134704470204565) (lf 1157555956453589018) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805995245751) (lf 7748524300655548481548) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 102814874558611) (lf 9371657637358869921808) (lf 9002920943954426413126) (lf 102814874558611)) (node (lf 12819325087) (lf 9298276005921082507318) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356811) (lf 945864784204152902) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513900345000124) (lf 909834881834975246) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 98967322140804) (lf 6862945485923151052828) (lf 98967322140804) (lf 98967322140804)) (node (lf 57729259970569) (lf 9372081016405773746266) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105567) (lf 135247849177096) (lf 2105567) (lf 2105567)) (node (lf 3391773) (lf 891794094777843732) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42333143965709) (lf 3539285) (lf 9076743924857162055706) (lf 42333143965709)) (node (lf 11879702697) (lf 8855220874082240544808) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 141303619682318) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 1126015363751493640) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339658901) (lf 963877532305375248) (lf 8781541983078813581350) (lf 99516339658901)) (node (lf 16711622809) (lf 9371927869829187059758) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 1157552658589745188) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641107641) (lf 1044916484389896206) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537051025429) (lf 8043708236831480463376) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788214909369626001440) (lf 9298140900131284402234) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 1157559258209747018) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099733975230) (lf 1071967769371164686) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727649128457) (lf 7379535384781250838556) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033081294923) (lf 10804641800) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 84665750994952) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457321) (lf 9002920916466635718676) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112711552966797) (lf 3178857) (lf 9002758795676143108132) (lf 112711552966797)) (node (lf 29140480991253) (lf 9371783751342576058408) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823505596499) (lf 945844442366623764) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028083) (lf 891789696731037708) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429659283) (lf 981891933365026870) (lf 1071964470836232242) (lf 14429659283)) (node (lf 1126004373065261210) (lf 9371873829932193398836) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 1157552658723962918) (lf 5973286937) (lf 5973286937)) (node (lf 13946306041455445885018) (lf 1125984577425457166) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1302559) (lf 9371648634557661675544) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 9298239987019668127816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353181) (lf 1157560360137310318) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 1108019656671526926) (lf 3318163) (lf 3318163))) (node (node (lf 1044936280432255140) (lf 8855419025868775440412) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 12249052440094493458444) (lf 141301337702408) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1117024664621220008) (lf 1044925280483049480) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3424565) (lf 7305649328194964455450) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 11074117765) (lf 3293509) (lf 909811792090644506) (lf 11074117765)) (node (lf 1548461) (lf 6863008537417445982238) (lf 1548461) (lf 1548461)) (node (lf 52232104534031) (lf 1157552656979132428) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826438324303) (lf 134148203626504) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44533509398543) (lf 3211639) (lf 9076689887159191650340) (lf 44533509398543)) (node (lf 34638307680295) (lf 9150395804158429397038) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530437) (lf 1157532866709061658) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684415537923154006) (lf 747674507313201164) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 972878685320454292) (lf 6641530507245635469328) (lf 7748524331441874059332) (lf 972878685320454292)) (node (lf 16980091037) (lf 8855392018564662329398) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 1157536168062566468) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727731888189) (lf 1107976775717404686) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1351717) (lf 6715326497336932417564) (lf 1351717) (lf 1351717)) (node (lf 5839069255) (lf 9372026969911710318676) (lf 5839069255) (lf 5839069255)) (node (lf 778333) (lf 81365202747400) (lf 778333) (lf 778333)) (node (lf 3293461) (lf 8781388850795878055956) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 8560181047596826542106) (lf 22541666230281)) (node (lf 16040583343) (lf 8855364983772758523934) (lf 16040583343) (lf 16040583343)) (node (lf 1071971074416656582) (lf 107762944606222) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856913489) (lf 1107994367903711240) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004497941) (lf 3375485) (lf 1044926379994791974) (lf 29139004497941)) (node (lf 3825541145) (lf 9150512897748741242926) (lf 3825541145) (lf 3825541145)) (node (lf 9002984002601856041108) (lf 1157560354500165658) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1117028513516011702) (lf 9076689873965052117004) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 102815008776331) (lf 8855220860888101011472) (lf 8781596043866528170054) (lf 102815008776331)) (node (lf 17114325175) (lf 8855337977568157040698) (lf 17114325175) (lf 17114325175)) (node (lf 120410684874907) (lf 1157555959406379078) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243663423) (lf 1098986069003108366) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 3154452519) (lf 7822194192156302082076) (lf 3154452519) (lf 3154452519)) (node (lf 119310502125765) (lf 9372081032898448162936) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105565) (lf 747678904554258440) (lf 2105565) (lf 2105565)) (node (lf 3359007) (lf 1071938082557018132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1207006484530069517) (lf 3408225) (lf 9076843004048964386842) (lf 1207006484530069517)) (node (lf 16174686381) (lf 7822230227550390878248) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 725164212334313492) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 1126027458379579400) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136316053) (lf 878296495806578716) (lf 8560199068592405823526) (lf 117110136316053)) (node (lf 67624193450035) (lf 9372062977818008420398) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804653068487) (lf 1107975679092113444) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854496202495295672) (lf 1125981278890524686) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85837127663781805736280084) (lf 9150566924451595370512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564833) (lf 9372026955618059157562) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 1157552661676752978) (lf 8389369933) (lf 8389369933)) (node (lf 1056895) (lf 1044950569250865166) (lf 1056895) (lf 1056895))) (node (node (lf 89464347826477860678565896) (lf 8043618171436002656284) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486246157188956235) (lf 141297176444936) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1621361844068098120) (lf 945840589646282760) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3457325) (lf 8781596016378737475604) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7527046286980976582794) (lf 3211631) (lf 909817289648783396) (lf 7527046286980976582794)) (node (lf 64324987297813) (lf 8855364989270316662824) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929206034056162730178) (lf 1098966829697499156) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576181) (lf 1125976880843964428) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282224787) (lf 1135017070347386952) (lf 1044943972181000242) (lf 12282224787)) (node (lf 8389107771) (lf 9298113875234985246772) (lf 8389107771) (lf 8389107771)) (node (lf 16711885015) (lf 1157560355305472038) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140467) (lf 891802890870751246) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10551960982613844549658) (lf 7600770210677578252312) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1728707) (lf 9372081006510169096264) (lf 1728707) (lf 1728707)) (node (lf 6376087583) (lf 1157562559563251828) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 6125012668180596998164) (lf 3482023) (lf 3482023))) (node (node (lf 12550791307) (lf 9372026939125384740892) (lf 12550791307) (lf 12550791307)) (node (lf 114912724082829) (lf 134151224066056) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517069) (lf 1125990074983677960) (lf 16980517069) (lf 16980517069)) (node (lf 3359035) (lf 8781388854094412939290) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 13221798021) (lf 3293511) (lf 1098962979258777626) (lf 13221798021)) (node (lf 103915460010125) (lf 7600896314765679738910) (lf 103915460010125) (lf 103915460010125)) (node (lf 100948774286038799349235726) (lf 1157560353560641548) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666798638) (lf 909834881834975240) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 82209907429036952849072136) (lf 3342711) (lf 9002920925262728740900) (lf 82209907429036952849072136)) (node (lf 11437512784544570728486) (lf 7822239238048180518958) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 117112149942421) (lf 1157536165243994138) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204444672243) (lf 9002758782482003574796) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 50031738724379) (lf 9371648630159615164432) (lf 9076689904751377694788) (lf 50031738724379)) (node (lf 8523341883) (lf 9298122883533751631926) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139091) (lf 1098986072023400516) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227422780) (lf 111055640870926) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 160532187643941) (lf 7600770212876601507868) (lf 160532187643941) (lf 160532187643941)) (node (lf 963883583378350274) (lf 9372026971011221946454) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761937) (lf 3355557896) (lf 761937) (lf 761937)) (node (lf 3424537) (lf 7305658332095684329492) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10403029131) (lf 3162451) (lf 9224263834251578359834) (lf 10403029131)) (node (lf 3288719377) (lf 8855419026968287068190) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 108860308766734) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991730552880) (lf 1071967769371164680) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1243022086335823893) (lf 3473789) (lf 1125991174495420454) (lf 1243022086335823893)) (node (lf 12416639145) (lf 9298113871936450363438) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907539) (lf 141298250432548) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393833) (lf 693635708220506126) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6862900449933387776138) (lf 7822230214356251344912) (lf 9003083073541012045894) (lf 6862900449933387776138)) (node (lf 516157) (lf 8043699252721969889338) (lf 516157) (lf 516157)) (node (lf 8191345281055680184474) (lf 1157560357452955718) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186097745982) (lf 945864778902454286) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11678318759) (lf 8043564128240474112028) (lf 11678318759) (lf 11678318759)) (node (lf 128107132035269) (lf 88521021857818) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 909808493555515400) (lf 1777825) (lf 1777825)) (node (lf 3195173) (lf 7305793440084505690132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 95118293049483) (lf 3514795) (lf 9224443978236673507354) (lf 95118293049483)) (node (lf 32439284441139) (lf 8855256902879259574312) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 1157516373631746068) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 1108019656671526920) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6641530511650192507012) (lf 963877533110681628) (lf 9224281855247157641254) (lf 6641530511650192507012)) (node (lf 11585104751533025091610) (lf 7822257255745224917044) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401685) (lf 91270270042150) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 882790193923571726) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 103914386186381) (lf 9372062961325334003728) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548449) (lf 8855365006862502707272) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 1157560358258262098) (lf 14832853197) (lf 14832853197)) (node (lf 2105599) (lf 1126015363751493646) (lf 2105599) (lf 2105599))) (node (node (lf 128104984289447) (lf 9371783744745506291740) (lf 128104984289447) (lf 128104984289447)) (node (lf 120410282221707) (lf 91268122460168) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905372803241) (lf 1107970178647539720) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457327) (lf 9003056024455457079316) (lf 3457327) (lf 3457327)))) (node (node (node (lf 25840603766799) (lf 3309935) (lf 1107975676205875236) (lf 25840603766799)) (node (lf 134702591025317) (lf 9371927866530652176424) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929206034056095482002) (lf 1107966880851607572) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641074869) (lf 693631311784656908) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100066162573458) (lf 1135020368882270286) (lf 1071967769371164722) (lf 100066162573458)) (node (lf 4094009373) (lf 9372026952319524274228) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 141300532297778) (lf 16711885001) (lf 16711885001)) (node (lf 139105067032763) (lf 1071946878649925646) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14966579355) (lf 8043591147639215128600) (lf 14966579355) (lf 14966579355)) (node (lf 178125984563269) (lf 9372081008709192351820) (lf 178125984563269) (lf 178125984563269)) (node (lf 6375989279) (lf 693631310173929480) (lf 6375989279) (lf 6375989279)) (node (lf 3178765) (lf 7453178241490100633620) (lf 3178765) (lf 3178765))) (node (node (lf 12483657866) (lf 8043537107742221467678) (lf 12483657866) (lf 12483657866)) (node (lf 14832738507) (lf 137447141023752) (lf 14832738507) (lf 14832738507)) (node (lf 16913400012) (lf 909818389160312840) (lf 16913400012) (lf 16913400012)) (node (lf 3350935) (lf 747682203894595610) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1204357) (lf 3506497) (lf 8560036932408750424090) (lf 1204357)) (node (lf 11879686309) (lf 8043564129339985739806) (lf 11879686309) (lf 11879686309)) (node (lf 13758931085) (lf 725160913262510092) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 1107976775717404680) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105864873607183) (lf 3482023) (lf 8781532974780047196196) (lf 9961593105864873607183)) (node (lf 1098981675520925860) (lf 9372080988917983051816) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 1157515274522755098) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513849524) (lf 9076491715581447454732) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1253401) (lf 1144052856904466556) (lf 1071972167417741362) (lf 1253401)) (node (lf 12685107357) (lf 8855337975369133785142) (lf 12685107357) (lf 12685107357)) (node (lf 51133398278219) (lf 141303216980018) (lf 51133398278219) (lf 51133398278219)) (node (lf 1144052860663513306) (lf 882796790993436686) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 270365) (lf 9372026936926361485336) (lf 270365) (lf 270365)) (node (lf 117111478853765) (lf 9371927887421373104206) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070879) (lf 891789696731021320) (lf 14967070879) (lf 14967070879)) (node (lf 3408145) (lf 9076491719979493965844) (lf 3408145) (lf 3408145)))) (node (node (node (lf 319503) (lf 3162443) (lf 8560172040397571784730) (lf 319503)) (node (lf 11142328850567662002214) (lf 9150422816960100646942) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 131405666967751) (lf 141297579147278) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773255855) (lf 1107993268392067080) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1220755) (lf 3506553) (lf 9003083054849314373668) (lf 1220755)) (node (lf 16577388711) (lf 9371765740242601426990) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206597) (lf 1071941381091762202) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775308983) (lf 1125976880844259340) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 87421711769739) (lf 8855148803294062952464) (lf 9224317900536851087428) (lf 87421711769739)) (node (lf 8523341855) (lf 9150666024534118629430) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 909835987185123398) (lf 122610245066955) (lf 122610245066955)) (node (lf 16980598973) (lf 135247849472014) (lf 16980598973) (lf 16980598973))) (node (node (lf 810742502202318980) (lf 9150296715071022415900) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259987013) (lf 9372026973210245202010) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827037) (lf 127550328258568) (lf 1827037) (lf 1827037)) (node (lf 3277083) (lf 9076545763175022510100) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1663115) (lf 3342675) (lf 8560235090792355086362) (lf 1663115)) (node (lf 7583703081) (lf 9372062969021915398174) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 141302814277646) (lf 5436448785) (lf 5436448785)) (node (lf 16175145169) (lf 1071972167417741320) (lf 16175145169) (lf 16175145169))) (node (node (lf 99516071190675) (lf 3408255) (lf 9224254833649393369126) (lf 99516071190675)) (node (lf 16711622837) (lf 8855419035764380090414) (lf 16711622837) (lf 16711622837)) (node (lf 14564384979) (lf 909817295487451172) (lf 14564384979) (lf 14564384979)) (node (lf 136905775554793) (lf 891794094777597966) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8043618172539877081226) (lf 9371783738148436525072) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 466993) (lf 8043735281518988918842) (lf 466993) (lf 466993)) (node (lf 1810525) (lf 1071967772794011722) (lf 1810525) (lf 1810525)) (node (lf 140204578824415) (lf 1126008766681628686) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 57727112241189) (lf 6863008536317934354460) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874766045382) (lf 88520081375240) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1990851) (lf 1125981278890524680) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 9224263830953043476500) (lf 3211559) (lf 3211559)))) (node (node (node (lf 95118293049477) (lf 3260771) (lf 7305658340891777351716) (lf 95118293049477)) (node (lf 1482805) (lf 8855274917277769089064) (lf 1482805) (lf 1482805)) (node (lf 1522266157846528083) (lf 1157533965818052628) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407239156768820) (lf 747674506507698188) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7822230220957885309060) (lf 1135014319756378152) (lf 9224471006431507546150) (lf 7822230220957885309060)) (node (lf 16845889723) (lf 7822347327737772490804) (lf 16845889723) (lf 16845889723)) (node (lf 8120901717) (lf 1157536166049300518) (lf 8120901717) (lf 8120901717)) (node (lf 69827243630651) (lf 1071941381091704846) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 8117414157133615939732) (lf 7600761203478323494936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1450145) (lf 8855419050058031251528) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 1157560359734657128) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 1099009158747635726) (lf 3219847) (lf 3219847))) (node (node (lf 1044931881915957412) (lf 8043708243428550230044) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1679437) (lf 108862456250376) (lf 1679437) (lf 1679437)) (node (lf 131957033337000) (lf 891802890870751240) (lf 131957033337000) (lf 131957033337000)) (node (lf 3309875) (lf 6125057707475405668378) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597587) (lf 3195205) (lf 9224119719063502241818) (lf 1597587)) (node (lf 11611185293) (lf 6862999530218191224862) (lf 11611185293) (lf 11611185293)) (node (lf 44535523139599) (lf 738678858970333196) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826572574799) (lf 111055640870920) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361898509) (lf 3277173) (lf 8560181053094384680996) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 9372026947921477763116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 88521021210650) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69827109511223) (lf 8560027917512914272268) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107194376) (lf 7600743184681767469072) (lf 1126030756914511922) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 8855364996966898057270) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 141304022384690) (lf 52232909840411) (lf 52232909840411)) (node (lf 1144052310303523002) (lf 1044926379994693646) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1319069) (lf 6346391615862070296604) (lf 1319069) (lf 1319069)) (node (lf 954873085387358340) (lf 9372081009808703979598) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114587343) (lf 1098955282677071880) (lf 17114587343) (lf 17114587343)) (node (lf 3522833) (lf 7305649324896429572116) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2751602697) (lf 3293515) (lf 9224254827052323602458) (lf 2751602697)) (node (lf 131403519221927) (lf 7822338308443889827870) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491847) (lf 141298384551950) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144046262788145326) (lf 1044943972181000200) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1728659) (lf 3244411) (lf 891803990382493734) (lf 1728659)) (node (lf 8120639543) (lf 9150485876150976970798) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406084) (lf 1098966830100152346) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310192311) (lf 8560181039900245147660) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120407060603027) (lf 9371702673355143708688) (lf 9076707920249398837318) (lf 120407060603027)) (node (lf 17114325179) (lf 9372062982216054931510) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 1157540566243360838) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089087) (lf 945863679390810126) (lf 2089087) (lf 2089087))) (node (node (lf 98967590576260) (lf 8043537106642709839900) (lf 98967590576260) (lf 98967590576260)) (node (lf 99135754527527676485877768) (lf 9298276037806919712880) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1826977) (lf 137447140868104) (lf 1826977) (lf 1826977)) (node (lf 3440925) (lf 909808493555761172) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42334217707533) (lf 3359063) (lf 9224317877447106904090) (lf 42334217707533)) (node (lf 11879702673) (lf 9150368779262130241576) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 135247849332750) (lf 14027448525) (lf 14027448525)) (node (lf 16846332147) (lf 1071984262045827080) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525703317) (lf 1135014318145765392) (lf 9002902911963730853926) (lf 117108525703317)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 1157555957124677668) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360888) (lf 1071938082556772366) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237069845) (lf 8855364976076177129488) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564861) (lf 9371927876426256826426) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 1107996569813041226) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099197104318) (lf 1098989367538040846) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57728185999369) (lf 7527109337371195686940) (lf 57728185999369) (lf 57728185999369)) (node (lf 58829979623499) (lf 8657158152) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642281) (lf 882790193923571720) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506473) (lf 9076707892761608142868) (lf 3506473) (lf 3506473)))) (node (node (node (lf 6346382602072256233604) (lf 3211625) (lf 9224119724561060380708) (lf 6346382602072256233604)) (node (lf 64324987412517) (lf 7600959370658021179432) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 1157540562887917588) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641320661) (lf 909804095508955148) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282224793) (lf 1144021519950659638) (lf 1098986069003108402) (lf 12282224793)) (node (lf 4094124085) (lf 8043735278220454035508) (lf 4094124085) (lf 4094124085)) (node (lf 8120901657) (lf 1157555957258895398) (lf 8120901657) (lf 8120901657)) (node (lf 13946306041455445884986) (lf 747687700647411726) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 34636696870927) (lf 6420178589958019465240) (lf 34636696870927) (lf 34636696870927)) (node (lf 1614019) (lf 9372026963314640552008) (lf 1614019) (lf 1614019)) (node (lf 6376087639) (lf 1157562559160598638) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 1126034055449444366) (lf 3350935) (lf 3350935))) (node (node (lf 12550791341) (lf 9150566931048665137180) (lf 12550791341) (lf 12550791341)) (node (lf 12249052440094493409292) (lf 141302814277640) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8255299691) (lf 1071946878649925640) (lf 8255299691) (lf 8255299691)) (node (lf 3359031) (lf 7453223280784909303834) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 13221601413) (lf 3342661) (lf 945840589646479386) (lf 13221601413)) (node (lf 1417357) (lf 8043600158137004769310) (lf 1417357) (lf 1417357)) (node (lf 61028197556239) (lf 1157555955514064908) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438324271) (lf 135247849472008) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 26939175837705) (lf 3252619) (lf 9224263839749136498724) (lf 26939175837705)) (node (lf 65425170161715) (lf 9371756733043346669614) (lf 65425170161715) (lf 65425170161715)) (node (lf 121510330785989) (lf 891801247240732698) (lf 121510330785989) (lf 121510330785989)) (node (lf 1684415537923153974) (lf 7231871351402665394188) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1269787) (lf 6862891436130552741904) (lf 8560181070686570725444) (lf 1269787)) (node (lf 4228341815) (lf 9150539923744552026166) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694811) (lf 1157540566109143108) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227619420) (lf 1125991174495322126) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1315079681447624741) (lf 6862900449926877265948) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5839118407) (lf 9372081013107238862932) (lf 5839118407) (lf 5839118407)) (node (lf 778329) (lf 84664140283912) (lf 778329) (lf 778329)) (node (lf 3326229) (lf 9002749779680795328532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133852274697) (lf 3490125) (lf 8781541976481743814682) (lf 40133852274697)) (node (lf 131404458746023) (lf 9371873817837565493278) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978771065200842) (lf 141300398063630) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 62129856913457) (lf 1126008766681628680) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46731190542357) (lf 3391869) (lf 1071947978161668134) (lf 46731190542357)) (node (lf 8120639529) (lf 9298086850338686091310) (lf 8120639529) (lf 8120639529)) (node (lf 9003002017000365523092) (lf 1125988427864424474) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050661371592886) (lf 9224263826554996965388) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120407194820747) (lf 9150368766067990708240) (lf 9002956972751445442630) (lf 120407194820747)) (node (lf 12819226783) (lf 9298059835337991585850) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855771) (lf 1098987171535028294) (lf 138003407855771) (lf 138003407855771)) (node (lf 69826975227999) (lf 1107993268392067086) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3691323431) (lf 8043555121041219354652) (lf 3691323431) (lf 3691323431)) (node (lf 128106595147973) (lf 10805583880) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810593) (lf 81367216062472) (lf 1810593) (lf 1810593)) (node (lf 3408159) (lf 1098959680723894292) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1207006484530167821) (lf 3440993) (lf 9224416956638909235226) (lf 1207006484530167821)) (node (lf 11879653521) (lf 9150395800859894513704) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 738678859507204116) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 1099009158747635720) (lf 16846315731) (lf 16846315731))) (node (node (lf 99516339626117) (lf 878304192388087836) (lf 8781559997477323096102) (lf 99516339626117)) (node (lf 67624193450011) (lf 9372080992216517935150) (lf 67624193450011) (lf 67624193450011)) (node (lf 14967038151) (lf 1157560355171254308) (lf 14967038151) (lf 14967038151)) (node (lf 2056315) (lf 738675003700232206) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 9298140877041540218896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 9298276008120105762874) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 1157555960211685458) (lf 6241755165) (lf 6241755165)) (node (lf 1056893) (lf 1071972167417741326) (lf 1056893) (lf 1056893))) (node (node (lf 97318121824421) (lf 8855274910680699322396) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486246157188972619) (lf 88521021014024) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1621361844068098088) (lf 1044919782924828680) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3506477) (lf 9002956945263654748180) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7527046286980775231620) (lf 3244399) (lf 945846087204618276) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 9150512894450206359592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8043744303020015894674) (lf 1157559254585868308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 134706483601589) (lf 7305577262904345001996) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14429708435) (lf 1144024269602144328) (lf 1098987168514752562) (lf 14429708435)) (node (lf 4094074925) (lf 9371900851529957670964) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 1157562554328760358) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140411) (lf 909817289648668686) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 86441664369572614550798350) (lf 8043492068447412797464) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 8043708269816829296716) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 1126035157578367094) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 693635709831168020) (lf 3514795) (lf 3514795))) (node (node (lf 102266259734666) (lf 9372062967922403770396) (lf 102266259734666) (lf 102266259734666)) (node (lf 121509793849541) (lf 141303619682312) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980517037) (lf 91262820859912) (lf 16980517037) (lf 16980517037)) (node (lf 3391803) (lf 9002749782979330211866) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 882795696851353733) (lf 3424585) (lf 1107970178647736346) (lf 882795696851353733)) (node (lf 12684992677) (lf 7822257243650597011486) (lf 12684992677) (lf 12684992677)) (node (lf 100949364644900102929465358) (lf 1125988426924900364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584176538449985582) (lf 945863679390810120) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 82209907429036952849055752) (lf 3375481) (lf 9076707901557701165092) (lf 82209907429036952849055752)) (node (lf 12416639143) (lf 7896026214343152943150) (lf 12416639143) (lf 12416639143)) (node (lf 134704470319253) (lf 945844442769276954) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775538391) (lf 9224119711366920847372) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 50031738740763) (lf 6420178585559972954128) (lf 9224263857341322543172) (lf 50031738740763)) (node (lf 4228309023) (lf 9371909859828724056118) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439131) (lf 1157559257807093828) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498824769596) (lf 115454224252942) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 160532187676709) (lf 7822131141761518780444) (lf 160532187676709) (lf 160532187676709)) (node (lf 113263121064130) (lf 9372062999808240975958) (lf 113263121064130) (lf 113263121064130)) (node (lf 729169) (lf 107756703039496) (lf 729169) (lf 729169)) (node (lf 3473689) (lf 7453232284685629177876) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1155211) (lf 3195219) (lf 7748542322750639390746) (lf 1155211)) (node (lf 7583703087) (lf 9150566932148176764958) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 141300532297742) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161131920359472) (lf 1098989367538040840) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1243039678521868309) (lf 3506557) (lf 7305793449980110340134) (lf 1243039678521868309)) (node (lf 12416639129) (lf 9371900848231422787630) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003847) (lf 882795697723179044) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393817) (lf 738671705165299726) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8043492070650799079562) (lf 9371756716550672252944) (lf 8781695125257353756746) (lf 8043492070650799079562)) (node (lf 516153) (lf 8043708259921224646714) (lf 516153) (lf 516153)) (node (lf 9224371956933029675162) (lf 1157562556476244038) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711701987074490430) (lf 1044943972181000206) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12215189671) (lf 6862999529118679597084) (lf 12215189671) (lf 12215189671)) (node (lf 8560262142083443769540) (lf 141303216980001) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105553) (lf 945837291111350280) (lf 2105553) (lf 2105553)) (node (lf 3260709) (lf 7748515297854340235284) (lf 3260709) (lf 3260709)))) (node (node (node (lf 112710479093899) (lf 3539297) (lf 9076897047244492931098) (lf 112710479093899)) (node (lf 1378133375436881971) (lf 9150404808059149271080) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027399313) (lf 88520618557460) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 1126034055449444360) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7822122132367603810436) (lf 981891931620196380) (lf 8781596026274342125606) (lf 7822122132367603810436)) (node (lf 12685107355) (lf 8043618184630142189620) (lf 12685107355) (lf 12685107355)) (node (lf 5973401673) (lf 141298384650278) (lf 5973401673) (lf 5973401673)) (node (lf 68727732002907) (lf 891797393312530446) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 121508719730843) (lf 9372080975723843518480) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105533) (lf 9150512912042392404040) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 1126015366369067090) (lf 16980353243) (lf 16980353243)) (node (lf 2105597) (lf 1071984262045827086) (lf 2105597) (lf 2105597))) (node (node (lf 128105521160359) (lf 8043681221830785957916) (lf 128105521160359) (lf 128105521160359)) (node (lf 981897982156300482) (lf 141298384551944) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132506789159081) (lf 1125984577425457160) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162419) (lf 9076843000750429503508) (lf 3162419) (lf 3162419)))) (node (node (node (lf 43432789811215) (lf 3375473) (lf 1125990074983792676) (lf 43432789811215)) (node (lf 103915996881045) (lf 9298239969427482083368) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 1157560354097512468) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 7305604284502109274124) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117658348617874) (lf 1135024766928781398) (lf 1098989367538040882) (lf 117658348617874)) (node (lf 8389107757) (lf 9372062981116543303732) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 111061479538738) (lf 14564270233) (lf 14564270233)) (node (lf 140204578857179) (lf 1098968476816801806) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 14966841503) (lf 9371765728147973521432) (lf 14966841503) (lf 14966841503)) (node (lf 178126521434181) (lf 8855401038958056620110) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523603999) (lf 738667307118723080) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 7748326146669990330388) (lf 3244301) (lf 3244301))) (node (node (lf 12483674250) (lf 6862963501421172195358) (lf 12483674250) (lf 12483674250)) (node (lf 121509793849485) (lf 137449758998536) (lf 121509793849485) (lf 121509793849485)) (node (lf 16913399980) (lf 945847186716147720) (lf 16913399980) (lf 16913399980)) (node (lf 3375425) (lf 7231871359099246788634) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1597573) (lf 3522881) (lf 8781397861293667696666) (lf 1597573)) (node (lf 11879686285) (lf 8855220868584682405918) (lf 11879686285) (lf 11879686285)) (node (lf 14832738445) (lf 1157506477490077708) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574827) (lf 1125991174495322120) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 3506545) (lf 9002893903664964468772) (lf 1187857)) (node (lf 1098981675520925844) (lf 7822230229749414133804) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 46734814781461) (lf 747682203089248282) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982617780) (lf 6125057699778824273932) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10330428900450345582600) (lf 5756068777307456864272) (lf 1098993765584617522) (lf 10330428900450345582600)) (node (lf 16980091067) (lf 9150485880549023481910) (lf 16980091067) (lf 16980091067)) (node (lf 51133398278171) (lf 141303619682354) (lf 51133398278171) (lf 51133398278171)) (node (lf 1144052860663513274) (lf 891803990382395406) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 270361) (lf 9372062965723380514840) (lf 270361) (lf 270361)) (node (lf 117111747289221) (lf 9150666037728258162766) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038159) (lf 909804095508938760) (lf 14967038159) (lf 14967038159)) (node (lf 3440913) (lf 9224065672569438814228) (lf 3440913) (lf 3440913)))) (node (node (node (lf 581647) (lf 3195211) (lf 8781532969282489057306) (lf 581647)) (node (lf 91277957943850287122137102) (lf 9297996769550045495326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439695047) (lf 141298250317838) (lf 122609439695047) (lf 122609439695047)) (node (lf 139654084813006) (lf 1126007667169984520) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 10403094675) (lf 3539321) (lf 9076870031144286797860) (lf 10403094675)) (node (lf 1107989974287311014) (lf 8043618181331607306286) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510330671253) (lf 1071945232335880218) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421719) (lf 7305793435686459179020) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 102815008792731) (lf 9150296708473952649232) (lf 7748542346939895201862) (lf 102815008792731)) (node (lf 12819325111) (lf 9298239977124063477814) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 909835985037639750) (lf 138003676356819) (lf 138003676356819)) (node (lf 16980549821) (lf 137447141163022) (lf 16980549821) (lf 16980549821))) (node (node (lf 98967590600869) (lf 9297870667660967264284) (lf 98967590600869) (lf 98967590600869)) (node (lf 40136939708425) (lf 9298276025712291807322) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827033) (lf 130849265795080) (lf 1827033) (lf 1827033)) (node (lf 3293467) (lf 9224119715764967358484) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1155085) (lf 3391829) (lf 8781596019677272358938) (lf 1155085)) (node (lf 7583703057) (lf 9372080983420424912926) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 141303216979982) (lf 7583965257) (lf 7583965257)) (node (lf 16175145137) (lf 1098993765584617480) (lf 16175145137) (lf 16175145137))) (node (node (lf 99516339626131) (lf 3473791) (lf 7453376409769309945894) (lf 99516339626131)) (node (lf 12416524441) (lf 9150566940944269787182) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415303) (lf 1157536165915082788) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554777) (lf 909808493555515406) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1286173) (lf 8043681215233716191248) (lf 1286173) (lf 1286173)) (node (lf 1056825) (lf 8855419042361449857082) (lf 1056825) (lf 1056825)) (node (lf 6241869909) (lf 1157555959674814538) (lf 6241869909) (lf 6241869909)) (node (lf 140204578824383) (lf 945866977925742606) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112241161) (lf 8043600157037493141532) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874766045380) (lf 141296639508488) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1982658) (lf 738675003700232200) (lf 1982658) (lf 1982658)) (node (lf 3260711) (lf 7748542319452104507412) (lf 3260711) (lf 3260711)))) (node (node (node (lf 112710479093893) (lf 3309923) (lf 7453232293481722200100) (lf 112710479093893)) (node (lf 31339638579237) (lf 9150422822457658785832) (lf 31339638579237) (lf 31339638579237)) (node (lf 185823237144659) (lf 909815645347594260) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675405039931916340) (lf 76969169502220) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10671562899) (lf 963877534184423468) (lf 891820483057057842) (lf 10671562899)) (node (lf 138001528610971) (lf 8855364995867386429492) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 945847192018108454) (lf 5973385241) (lf 5973385241)) (node (lf 69827243499579) (lf 1098962979258581006) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117414157133615939724) (lf 7895909108658213191704) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105521) (lf 9298140907827865796680) (lf 2105521) (lf 2105521)) (node (lf 16980353229) (lf 1157562558757945448) (lf 16980353229) (lf 16980353229)) (node (lf 3252619) (lf 1108016358136594446) (lf 3252619) (lf 3252619))) (node (node (lf 1044936279962468516) (lf 7896161312436369653788) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 42336231399437) (lf 141300532297736) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355079848104) (lf 909817289648668680) (lf 136355079848104) (lf 136355079848104)) (node (lf 3326259) (lf 738675004639838234) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 106662426919044) (lf 3227973) (lf 882790193923768346) (lf 106662426919044)) (node (lf 1417381) (lf 7822230222052832739358) (lf 1417381) (lf 1417381)) (node (lf 61028197556295) (lf 1157515273583230988) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574767) (lf 115454224252936) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26939175854089) (lf 3309941) (lf 8781541981979301953572) (lf 26939175854089)) (node (lf 1499191) (lf 9372062976718496792620) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 141297579343898) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440148023) (lf 8781388846397831544844) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12416393365) (lf 9371630615761105649680) (lf 1126034055449444402) (lf 12416393365)) (node (lf 12684992669) (lf 9150512902146787754038) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 1157533969039278148) (lf 67626341195803) (lf 67626341195803)) (node (lf 2072701) (lf 1071947978161569806) (lf 2072701) (lf 2072701))) (node (node (lf 1319065) (lf 6420178592157042720796) (lf 1319065) (lf 1319065)) (node (lf 954875284410613892) (lf 9298122900026426048596) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14966972575) (lf 1107962482066030600) (lf 14966972575) (lf 14966972575)) (node (lf 3178773) (lf 7453223277486374420500) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4899151881) (lf 3342667) (lf 7453376403172240179226) (lf 4899151881)) (node (lf 12819226791) (lf 8043699237328807100446) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 10804936718) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139654017433774) (lf 1071965570347876360) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 14161240211) (lf 3277179) (lf 909818389160411174) (lf 14161240211)) (node (lf 3825639449) (lf 7896134300734210031662) (lf 3825639449) (lf 3825639449)) (node (lf 8117540287063797563540) (lf 1157559254988521498) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050661371822294) (lf 8781541968785162420236) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 102814874558603) (lf 7822194185559232315408) (lf 9224281872839343685702) (lf 102814874558603)) (node (lf 12819292335) (lf 9372080996614564446262) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356763) (lf 1157552660871446598) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827243729007) (lf 1044942872669356046) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1368103) (lf 9371702679952213475356) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 9372063014101892137072) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810649) (lf 693635708220506120) (lf 1810649) (lf 1810649)) (node (lf 3473693) (lf 945837291111596052) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42334217805837) (lf 3318163) (lf 8781695098869074690074) (lf 42334217805837)) (node (lf 16174686383) (lf 9371729708147047514152) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 141303753916430) (lf 14027448521) (lf 14027448521)) (node (lf 16443662547) (lf 1099005860212703240) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190661) (lf 981891931351760920) (lf 9224263840848648126502) (lf 99516071190661)) (node (lf 67624059232307) (lf 9372026949020989390894) (lf 67624059232307) (lf 67624059232307)) (node (lf 14430134471) (lf 1098968479837356068) (lf 14430134471) (lf 14430134471)) (node (lf 9445854497302812229816) (lf 1098959680723648526) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537051025421) (lf 9150512881256066826256) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 9150666026733141884986) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 1157560357721391178) (lf 8389369941) (lf 8389369941)) (node (lf 9445881518900173848766) (lf 1107996566926999566) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 89462576903014139050622984) (lf 7600896313666168111132) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1486237360290627659) (lf 17247092744) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129453998121) (lf 891797393312530440) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522857) (lf 9224281845351552991252) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7526974222789667537028) (lf 3309929) (lf 882795691481907236) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 9150485872852442087464) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605092925651) (lf 1157552657516003348) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641320629) (lf 945832893064790028) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429708441) (lf 981891933633462330) (lf 1126007667169984562) (lf 14429708441)) (node (lf 4094124077) (lf 8855392017465150701620) (lf 4094124077) (lf 4094124077)) (node (lf 14564384981) (lf 1098969579348983846) (lf 14564384981) (lf 14564384981)) (node (lf 13946297033705294348346) (lf 90163309215758) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 52228882915343) (lf 6641539518842936737816) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 9298276015816687157320) (lf 1630403) (lf 1630403)) (node (lf 6376087631) (lf 1108019659557224564) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 1126035154961088526) (lf 3416479) (lf 3416479))) (node (node (lf 11745468555) (lf 9298140883638609985564) (lf 11745468555) (lf 11745468555)) (node (lf 114912724082885) (lf 130852689133576) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960523) (lf 1098968476816801800) (lf 7449960523) (lf 7449960523)) (node (lf 3408183) (lf 7748371185964799000602) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 11074183301) (lf 3211591) (lf 1044919782925025306) (lf 11074183301)) (node (lf 97318390243469) (lf 7379535385880762466334) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197523471) (lf 1098966829160628236) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 137447141163016) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44531361882121) (lf 3277175) (lf 7748542328248197529636) (lf 44531361882121)) (node (lf 65424633258023) (lf 7379517380278345973806) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 1157533966220705818) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684412239320891446) (lf 7305658327697637818380) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 32437673631771) (lf 7822122127965194256400) (lf 8781541999571487998020) (lf 32437673631771)) (node (lf 4228341807) (lf 9371900852629469298742) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 1157552660737228868) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025499227619388) (lf 107756703334414) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1315079681447624741) (lf 7379409283991684235292) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757857351) (lf 9298140915524447191126) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778321) (lf 90162369511432) (lf 778321) (lf 778321)) (node (lf 3375385) (lf 9076536755975767752724) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 9002902905366661087258) (lf 40134926016521)) (node (lf 1071961176731410598) (lf 8043735266125826129950) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1071978771065200838) (lf 108856349040654) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 13577380161132323209296) (lf 945866977925742600) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 46732801155093) (lf 3416479) (lf 1098969576328544294) (lf 46732801155093)) (node (lf 8120639513) (lf 9371873826633658515502) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834291348) (lf 1157562553523453978) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144050111280234678) (lf 7748542315054057996300) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 120409073901723) (lf 9297942718657935556624) (lf 9224317901636362715206) (lf 120409073901723)) (node (lf 17114325167) (lf 9371846811632964010042) (lf 17114325167) (lf 17114325167)) (node (lf 138003407790235) (lf 1157559257941311558) (lf 138003407790235) (lf 138003407790235)) (node (lf 69826975227967) (lf 1126007667169984526) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1324087980348211239) (lf 9297933718055750565916) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107132035271) (lf 88520082333708) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777873) (lf 882786895388639240) (lf 1777873) (lf 1777873)) (node (lf 3490079) (lf 1107966880112853012) (lf 3490079) (lf 3490079)))) (node (node (node (lf 95117487743115) (lf 3473761) (lf 9003083049351756234778) (lf 95117487743115)) (node (lf 16174686377) (lf 7379517376979811090472) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 1157515274120101908) (lf 16174948557) (lf 16174948557)) (node (lf 1126035163149394130) (lf 1108016358136594440) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 117108525670533) (lf 900827138327379996) (lf 9002920926362240368678) (lf 117108525670533)) (node (lf 67623924949019) (lf 7822239241346715402292) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577650887) (lf 1125990077601628196) (lf 16577650887) (lf 16577650887)) (node (lf 69827377979499) (lf 747682203089190926) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 85837127663781805736230924) (lf 9371927853336512643088) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548473) (lf 9372062984415078187066) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 1098993768604794962) (lf 8389369885) (lf 8389369885)) (node (lf 1056889) (lf 1098993765584617486) (lf 1056889) (lf 1056889))) (node (node (lf 101716168335525) (lf 9150422815860589019164) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416455883) (lf 141297579147272) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843598065704) (lf 1071941381091704840) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522861) (lf 9076743921558627172372) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7527046286980976582788) (lf 3260783) (lf 1044925280483164196) (lf 7527046286980976582788)) (node (lf 93091568025198314593222676) (lf 8855419032465845207080) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 1107966880112713748) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 6051225687487578062860) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905043) (lf 954875284275494988) (lf 1126008766681628722) (lf 14429905043)) (node (lf 4094074909) (lf 9150548929844295155764) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 141300398063666) (lf 16711885013) (lf 16711885013)) (node (lf 139105067229403) (lf 945846087204503566) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 10551960982613844549646) (lf 7600842268271616311320) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 46734412161093) (lf 8043735291414593568844) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 1157562559697469558) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 7231817312605183361044) (lf 3547567) (lf 3547567))) (node (node (lf 12483674284) (lf 9372080982320913285148) (lf 12483674284) (lf 12483674284)) (node (lf 13758980293) (lf 135250735710216) (lf 13758980293) (lf 13758980293)) (node (lf 16174915757) (lf 882796790993436680) (lf 16174915757) (lf 16174915757)) (node (lf 3506491) (lf 9076536759274302636058) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 122889) (lf 3457353) (lf 1125984577425653786) (lf 122889)) (node (lf 11611185293) (lf 7896044219945569435678) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644900102929432590) (lf 88520618311694) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735759) (lf 1044942872669356040) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 936845490254913676) (lf 3408249) (lf 9224281854147646013476) (lf 936845490254913676)) (node (lf 135802102669479) (lf 8855256906177794457646) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 1157540563290570778) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775538359) (lf 891789696731332620) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1270064574955225115) (lf 6862900443329807499280) (lf 8781560013969997512772) (lf 1270064574955225115)) (node (lf 8523341879) (lf 9150566945342316298294) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139083) (lf 1157560357318737988) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599029) (lf 127550328553486) (lf 16980599029) (lf 16980599029))) (node (node (lf 99517413531813) (lf 7895918118056491204636) (lf 99517413531813) (lf 99517413531813)) (node (lf 117661167575234) (lf 9372081014206750490710) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056857) (lf 108856348885000) (lf 1056857) (lf 1056857)) (node (lf 3490073) (lf 7748380189865518874644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13624254603) (lf 3227987) (lf 8560199061995336056858) (lf 13624254603)) (node (lf 3288703017) (lf 9298140884738121613342) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 141300800765966) (lf 5436465169) (lf 5436465169)) (node (lf 16175194345) (lf 1107996566926999560) (lf 16175194345) (lf 16175194345))) (node (node (lf 1243039680132481045) (lf 3539325) (lf 7748515307749944885286) (lf 1243039680132481045)) (node (lf 16711622839) (lf 9150548926545760272430) (lf 16711622839) (lf 16711622839)) (node (lf 12617996333166656897094) (lf 1157532867380150308) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 113643749955258445950812216) (lf 747678904554258446) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618172539944263826) (lf 9371765723749927010320) (lf 9224471030620763357266) (lf 8043618172539944263826)) (node (lf 516145) (lf 9298086856935755857978) (lf 516145) (lf 516145)) (node (lf 9224371956933029609626) (lf 1157540566511796298) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578889967) (lf 1071965570347876366) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 12215238823) (lf 7822230220953321111580) (lf 12215238823) (lf 12215238823)) (node (lf 972891882211819716) (lf 141303619682337) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1712289) (lf 1071938082556772360) (lf 1712289) (lf 1712289)) (node (lf 3309861) (lf 7453376399873705295892) (lf 3309861) (lf 3309861)))) (node (node (node (lf 112711552835723) (lf 3162467) (lf 9224470999834437779482) (lf 112711552835723)) (node (lf 168228903354419) (lf 9371765736944066543656) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948497) (lf 141297176690708) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 1126035154961088520) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7822230220957885309074) (lf 1135014318951071772) (lf 9002956955159259398182) (lf 7822230220957885309074)) (node (lf 16845873339) (lf 9150422829054728552500) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 1157532867514368038) (lf 8120901719) (lf 8120901719)) (node (lf 68727732002875) (lf 909811792090447886) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 103914386137229) (lf 5829873772398985314328) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515697) (lf 9371873840927309676616) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 1157562557281550418) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 1099005860212703246) (lf 2105593) (lf 2105593))) (node (node (lf 128104984289445) (lf 9371846795140289593372) (lf 128104984289445) (lf 128104984289445)) (node (lf 927853687049044106) (lf 10804936712) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835670185) (lf 747687700647411720) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195187) (lf 9076870022348193775636) (lf 3195187) (lf 3195187)))) (node (node (node (lf 43433863553039) (lf 3408241) (lf 7305793448880598712356) (lf 43433863553039)) (node (lf 134702859460773) (lf 9372026945722454507560) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972369477) (lf 1125988427461771284) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982863572) (lf 7748326142271943819276) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 117659959230610) (lf 1117012567442522202) (lf 1107996566926999602) (lf 117659959230610)) (node (lf 8389107741) (lf 9372080995515052818484) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 141300800766002) (lf 16711884953) (lf 16711884953)) (node (lf 140204578857147) (lf 1107975676205760526) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 999903581619609754) (lf 8043618169236979400728) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 178126521466949) (lf 9150548944137946316878) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070935) (lf 747674506507681800) (lf 14967070935) (lf 14967070935)) (node (lf 3293453) (lf 8559982885914686996500) (lf 3293453) (lf 3293453))) (node (node (lf 1417261) (lf 8043555122140730982430) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 141304022384648) (lf 13758980237) (lf 13758980237)) (node (lf 16107798700) (lf 1044926379994693640) (lf 16107798700) (lf 16107798700)) (node (lf 3408193) (lf 7305658335394219212826) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1204363) (lf 3547567) (lf 9002758790178584969242) (lf 1204363)) (node (lf 1450157) (lf 9150368773764572102686) (lf 1450157) (lf 1450157)) (node (lf 8117504253868195217548) (lf 725164211797442572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929871) (lf 107756703334408) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9346855575561) (lf 3539313) (lf 7453376408669798318116) (lf 9346855575561)) (node (lf 1098979476296204436) (lf 8043618180232095678508) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 64327135158293) (lf 747686059164614682) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 7305649320498383061004) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028833030774804) (lf 5829855753602429288464) (lf 1108000964973576242) (lf 10330573028833030774804)) (node (lf 12685058221) (lf 9371846809433940754486) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195859) (lf 141303753916466) (lf 67626341195859) (lf 67626341195859)) (node (lf 1144052860663316666) (lf 909818389160312846) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270353) (lf 9372080980121890029592) (lf 270353) (lf 270353)) (node (lf 954875284611965122) (lf 9372026966613175435342) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114587351) (lf 945832893064773640) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 6125057704176870785044) (lf 3457297) (lf 3457297)))) (node (node (node (lf 581671) (lf 3244363) (lf 9002893898167406329882) (lf 581671)) (node (lf 11879702695) (lf 9371783745845017919518) (lf 11879702695) (lf 11879702695)) (node (lf 131405532717255) (lf 91262015512590) (lf 131405532717255) (lf 131405532717255)) (node (lf 139654084812974) (lf 909835981346619400) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 14161191059) (lf 3187075) (lf 9224443983734231646244) (lf 14161191059)) (node (lf 3825655861) (lf 7600959373956556062766) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206549) (lf 1071941382367461402) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204310421687) (lf 7453376395475658784780) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 120407194837147) (lf 9297870661063897497616) (lf 8560199086184591867974) (lf 120407194837147)) (node (lf 12819325103) (lf 9372026953419035902006) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 1157536168196784198) (lf 122610245066907) (lf 122610245066907)) (node (lf 139104664395965) (lf 891820483057057806) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 94569275629700) (lf 9371657643955939688476) (lf 94569275629700) (lf 94569275629700)) (node (lf 57729259986953) (lf 9372063002007264231514) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827025) (lf 134148203331592) (lf 1827025) (lf 1827025)) (node (lf 3326235) (lf 882786895388885012) (lf 3326235) (lf 3326235)))) (node (node (node (lf 24740957921293) (lf 3424597) (lf 9002956948562189631514) (lf 24740957921293)) (node (lf 11879702701) (lf 7379481348182792060968) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 134151224066062) (lf 5436416017) (lf 5436416017)) (node (lf 9445818464106941382832) (lf 1108000964973576200) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 86321931657349) (lf 3539327) (lf 7748524314949199642662) (lf 86321931657349)) (node (lf 16711622825) (lf 9298140893534214635566) (lf 16711622825) (lf 16711622825)) (node (lf 14564384967) (lf 1157540563961659428) (lf 14564384967) (lf 14564384967)) (node (lf 136905641238745) (lf 945837291111350286) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15944730714125) (lf 7822338300747308433424) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056817) (lf 9150566947541339553850) (lf 1056817) (lf 1056817)) (node (lf 6241869901) (lf 1098989370558283850) (lf 6241869901) (lf 6241869901)) (node (lf 140203773386943) (lf 1044946171204288526) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 57727112224777) (lf 9371765730346996776988) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 2214707208) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 747682203089190920) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 8781559987581718446100) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112711552835717) (lf 3342691) (lf 8781397866791225835556) (lf 112711552835717)) (node (lf 33538661834789) (lf 9297996775047603634216) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823505580115) (lf 1157536164841340948) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675407238955171892) (lf 882782497342078988) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12282175635) (lf 1135014320024813612) (lf 945863679390810162) (lf 12282175635)) (node (lf 16845856923) (lf 9150512901047276126260) (lf 16845856923) (lf 16845856923)) (node (lf 8120901705) (lf 1157540564095877158) (lf 8120901705) (lf 8120901705)) (node (lf 67627146502203) (lf 1107970178647539726) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 8117414157133615890572) (lf 8043483061248158040088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105505) (lf 9371927884122838220872) (lf 2105505) (lf 2105505)) (node (lf 14832738461) (lf 1157559260625666158) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 1126030756914511886) (lf 3285391) (lf 3285391))) (node (node (lf 1044936280432255142) (lf 8043735265026314502172) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 100344237589254090412032012) (lf 115459526115336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664621220008) (lf 945846087204503560) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3391797) (lf 7231862351899992031258) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 10000375941) (lf 3260741) (lf 891797393312727066) (lf 10000375941)) (node (lf 12684992653) (lf 8043591150937750011934) (lf 12684992653) (lf 12684992653)) (node (lf 43435743043599) (lf 1157533965281181708) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856700463) (lf 130849266089992) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361898505) (lf 3342709) (lf 9002902910864219226148) (lf 44531361898505)) (node (lf 65424767508531) (lf 9372080991117006307372) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400518164) (lf 882794047985975322) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826975031351) (lf 9076536751577721241612) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14563877013) (lf 5829873768000938803216) (lf 7453376426261984362564) (lf 14563877013)) (node (lf 16980091053) (lf 9371873831031705026614) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 909834887673495620) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084829) (lf 1098969576328445966) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1319057) (lf 6641539521041959993372) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 9371909876321398472788) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 1125976880843948040) (lf 17114587295) (lf 17114587295)) (node (lf 3277077) (lf 7748371182666264117268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4899282953) (lf 3391821) (lf 7748524308352129875994) (lf 4899282953)) (node (lf 16040452263) (lf 8043708244528061857822) (lf 16040452263) (lf 16040452263)) (node (lf 999913480378728646) (lf 17247387662) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1974385) (lf 1098987168514752520) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 3309947) (lf 945847186716246054) (lf 1220629)) (node (lf 8120639541) (lf 8855364992568851546158) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406036) (lf 1107974029354909722) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050661371822262) (lf 9002902897670079692812) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120409073885339) (lf 7600842263873569800208) (lf 8560235114981610897478) (lf 120409073885339)) (node (lf 12819292319) (lf 8043681238323460374586) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 1071965573770756166) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243663455) (lf 1071964470836232206) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 30239724216359) (lf 6862963500321660567580) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614661) (lf 9372081028500401651824) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 738671705165299720) (lf 1810641) (lf 1810641)) (node (lf 3490077) (lf 1044916484390141972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1207006483456327693) (lf 3375457) (lf 9003056027753991962650) (lf 1207006483456327693)) (node (lf 11879686313) (lf 6715425583125804515368) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 141304022384654) (lf 16174948559) (lf 16174948559)) (node (lf 16846348531) (lf 1108013059601661960) (lf 16846348531) (lf 16846348531))) (node (node (lf 117108257235077) (lf 878288799225069596) (lf 7748542329347709157414) (lf 117108257235077)) (node (lf 67624059232283) (lf 9298276001523035996206) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577650899) (lf 1157559255659610148) (lf 16577650899) (lf 16577650899)) (node (lf 9445854497302006923448) (lf 1107966880112607246) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51129237069837) (lf 9371873810140984098832) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564849) (lf 9298239979323086733370) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 1157562556744679498) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 1126010965704917006) (lf 2105473) (lf 2105473))) (node (node (lf 89464347826477860678582280) (lf 7822257242551085383708) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486246156383649867) (lf 88520618311688) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 66527500509225) (lf 909811792090447880) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391789) (lf 8560235087493820203028) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7527046280383705464964) (lf 3342697) (lf 891802890870865956) (lf 7527046280383705464964)) (node (lf 33538661720085) (lf 9371846801737359360040) (lf 33538661720085) (lf 33538661720085)) (node (lf 133605361377491) (lf 1157555956050935828) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 1098955282677088268) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429905049) (lf 927851487487967304) (lf 909835981346619442) (lf 14429905049)) (node (lf 4094124061) (lf 9150539922645040398388) (lf 4094124061) (lf 4094124061)) (node (lf 14564384969) (lf 1157559255793827878) (lf 14564384969) (lf 14564384969)) (node (lf 13946306040904549089338) (lf 882795691481792526) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 52231030431771) (lf 6862900447727854010392) (lf 52231030431771) (lf 52231030431771)) (node (lf 1663171) (lf 9372062992111659581512) (lf 1663171) (lf 1663171)) (node (lf 8523604059) (lf 1157560360539963508) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 6051225691885624573972) (lf 3449251) (lf 3449251))) (node (node (lf 12550774923) (lf 9371927859933582409756) (lf 12550774923) (lf 12550774923)) (node (lf 14027432139) (lf 141303216979976) (lf 14027432139) (lf 14027432139)) (node (lf 8255266891) (lf 1107975676205760520) (lf 8255266891) (lf 8255266891)) (node (lf 3522871) (lf 8560027925209495666714) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 13221666949) (lf 3260743) (lf 1071941381091901466) (lf 13221666949)) (node (lf 11879686309) (lf 7527109338470707314718) (lf 11879686309) (lf 11879686309)) (node (lf 61029271330831) (lf 1157559254048997388) (lf 61029271330831) (lf 61029271330831)) (node (lf 13503584177088541573166) (lf 891820483057057800) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 82209907429036952849072140) (lf 3309943) (lf 8781559996377811468324) (lf 82209907429036952849072140)) (node (lf 11437260579666835947558) (lf 7600878309163263246382) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 134704470319301) (lf 909815645750247450) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537855774774) (lf 7748380185467472363532) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50029859676187) (lf 8043483056850111528976) (lf 9002902928456405270596) (lf 50029859676187)) (node (lf 4228341791) (lf 8855401025763917086774) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439179) (lf 1157555959272161348) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 108856349179918) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 160531650773029) (lf 7526983236581629083676) (lf 160531650773029) (lf 160531650773029)) (node (lf 118211393167559) (lf 9150666042126304673878) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 91262015356936) (lf 761945) (lf 761945)) (node (lf 3408153) (lf 7231871355800711905300) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 9076689881661633511450) (lf 40134926082057)) (node (lf 3288719405) (lf 8043744273325080887326) (lf 3288719405) (lf 3288719405)) (node (lf 1071978770998051014) (lf 108862456250382) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323012656) (lf 1044946171204288520) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 46732801187861) (lf 3441021) (lf 1107976775717503014) (lf 46732801187861)) (node (lf 12416639157) (lf 9150539919346505515054) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 1157516374705487908) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 9002920912068589207564) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 9371729694952907980816) (lf 8781695123058330501190) (lf 120409073868947)) (node (lf 17114325151) (lf 7822338323837052616762) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675210) (lf 1107994370789785670) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186634616894) (lf 909835981346619406) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100617059377319) (lf 6862972507520915324956) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906183) (lf 17247248398) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105561) (lf 891794094777597960) (lf 2105561) (lf 2105561)) (node (lf 3178789) (lf 1125981278890770452) (lf 3178789) (lf 3178789)))) (node (node (node (lf 112709673787531) (lf 3490145) (lf 9076870025646728658970) (lf 112709673787531)) (node (lf 16174686353) (lf 8043600163634562908200) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 747686058761961492) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 1126030756914511880) (lf 2007157) (lf 2007157))) (node (node (lf 117110136348821) (lf 954870333855924252) (lf 9076707902657212792870) (lf 117110136348821)) (node (lf 11584834534455804051482) (lf 9371765743541136310324) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076798002144061571270) (lf 1157562554194542628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979483) (lf 84665750994958) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86322065875085) (lf 9372026932528314974224) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548465) (lf 9372080998813587701818) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 1157559258746617938) (lf 14832853205) (lf 14832853205)) (node (lf 1056881) (lf 1108000964973576206) (lf 1056881) (lf 1056881))) (node (node (lf 128104447402149) (lf 9297996768450533867548) (lf 128104447402149) (lf 128104447402149)) (node (lf 113813212455051) (lf 141298250317832) (lf 113813212455051) (lf 113813212455051)) (node (lf 136905372803273) (lf 1098962979258581000) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359023) (lf 9224317874148572020756) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2080514063) (lf 3285391) (lf 1098968476816916516) (lf 2080514063)) (node (lf 101716973625493) (lf 9298140890235679752232) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929206032956583854226) (lf 1107974028952256532) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028021) (lf 6125012663782550487052) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429905055) (lf 981897981551394894) (lf 945866977925742642) (lf 14429905055)) (node (lf 8389107765) (lf 9150666023434607001652) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 108862456250418) (lf 14564368537) (lf 14564368537)) (node (lf 139105067229371) (lf 1044925280483049486) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 12819095707) (lf 7822230218754297856024) (lf 12819095707) (lf 12819095707)) (node (lf 1459212463857270853) (lf 9150539935839179931724) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 76966753566728) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 7305604288900155785236) (lf 3383707) (lf 3383707))) (node (node (lf 11678351498) (lf 6862945487022662680606) (lf 11678351498) (lf 11678351498)) (node (lf 112713566560397) (lf 141303753916424) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980222125) (lf 891803990382395400) (lf 16980222125) (lf 16980222125)) (node (lf 3522875) (lf 9224110711864247484442) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 319497) (lf 3490121) (lf 7305793443383040573466) (lf 319497)) (node (lf 1433647) (lf 8043618172535514284062) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 141297176444942) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735727) (lf 1071964470836232200) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 114361021759633) (lf 3424633) (lf 9002956954059747770404) (lf 114361021759633)) (node (lf 12819292327) (lf 9150404811357684154414) (lf 12819292327) (lf 12819292327)) (node (lf 119311307415701) (lf 1044923634571608090) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204444672215) (lf 945832893065084940) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1270064576834273307) (lf 7600770206279531741200) (lf 9002920942854914785348) (lf 1270064576834273307)) (node (lf 4228243487) (lf 9298140897932261146678) (lf 4228243487) (lf 4228243487)) (node (lf 121510733373595) (lf 1157562556342026308) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 130849266089998) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 95119098552453) (lf 8043492070646436053020) (lf 95119098552453) (lf 95119098552453)) (node (lf 117661570228418) (lf 9150666044325327929434) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056849) (lf 111055640576008) (lf 1056849) (lf 1056849)) (node (lf 3522841) (lf 8781397857995132813332) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1269899) (lf 3277139) (lf 9076707896060143026202) (lf 1269899)) (node (lf 3288702993) (lf 9371927861033094037534) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 115459526115342) (lf 5436448841) (lf 5436448841)) (node (lf 16175194321) (lf 1126010965704917000) (lf 16175194321) (lf 16175194321))) (node (node (lf 1243039680132513813) (lf 3359103) (lf 8781532975879558823974) (lf 1243039680132513813)) (node (lf 12416622761) (lf 9298122879135705120814) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856315822150) (lf 891802896977936420) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955258445145505848) (lf 81367216062478) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8043618172539944263818) (lf 8043618164838932889616) (lf 9224480053213180903534) (lf 8043618172539944263818)) (node (lf 499769) (lf 9371873833230728282170) (lf 499769) (lf 499769)) (node (lf 9224362949183415074970) (lf 1044946175029739594) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204578889951) (lf 1098987168514752526) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1384489) (lf 8043591149838238384156) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747652) (lf 134151224172660) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9445732885817342951584) (lf 1098959680723648520) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326245) (lf 7748524305053594992660) (lf 3326245) (lf 3326245)))) (node (node (node (lf 86321394720901) (lf 3195235) (lf 9224480007033692536858) (lf 86321394720901)) (node (lf 168229171789875) (lf 7379535391378320605224) (lf 168229171789875) (lf 168229171789875)) (node (lf 1728595) (lf 882794047583322132) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 693631310173945868) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230218758660702340) (lf 878304192522305566) (lf 9224317884044176670758) (lf 7822230218758660702340)) (node (lf 138001394393243) (lf 9297996781644673400884) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401625) (lf 1157533967026012198) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 945840589646282766) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 121506572181645) (lf 6641530511643681980440) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515681) (lf 9150539933640156676168) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 1157555961688080488) (lf 14832804045) (lf 14832804045)) (node (lf 2105585) (lf 1108013059601661966) (lf 2105585) (lf 2105585))) (node (node (lf 828759099802173604) (lf 7822338307344378200092) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 981896882577490058) (lf 107762944606216) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136355549880520) (lf 90163309215752) (lf 136355549880520) (lf 136355549880520)) (node (lf 3227955) (lf 9076897043945958047764) (lf 3227955) (lf 3227955)))) (node (node (node (lf 5301854223) (lf 3441009) (lf 7453367401470543560740) (lf 5301854223)) (node (lf 134702322458773) (lf 9298275998224501112872) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995625029) (lf 1157562553120800788) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863540) (lf 8559982881516640485388) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 117659959279768) (lf 1144046259834699888) (lf 1126010965704917042) (lf 117659959279768)) (node (lf 12685107381) (lf 8043618185729653817398) (lf 12685107381) (lf 12685107381)) (node (lf 9150562459341049888920) (lf 141301337702450) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204578660539) (lf 1125990074983677966) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1318945) (lf 9371846792941266337816) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 9371909873022863589454) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 76969169485832) (lf 14967070927) (lf 14967070927)) (node (lf 3293455) (lf 8781343814799604269076) (lf 3293455) (lf 3293455))) (node (node (lf 1351112876781576204) (lf 6862972508620426952734) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027432133) (lf 88520081391628) (lf 14027432133) (lf 14027432133)) (node (lf 138554572898476) (lf 1071947978161569800) (lf 138554572898476) (lf 138554572898476)) (node (lf 3440961) (lf 7453232287984164061210) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p37815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d143164c5998ae31641b451df8b0614e28eec7450c4d476e13b91d983aa06a28ebc7631079464e3d29163909a22ba646c2fd1919454e1b783e08fe323043f8439986da0e6239dc7510e7532363a98555069205543fe8b25916a1ea258ec3491102220c4004b19916a21f2587c83d1547224c4554a658076082c0354a639182212a41ac8c11069217e13f81aa8dcf217c2e046e38b760d9c1b2806180c2027236dc75b0eb21b6c36e86e30dce2ea252fc75f0eba299452f85c914c51b8632891528db71d6c3ac86e116961b6c5ab46e18dc21b545a44819909a20623e0d1890f81295e2049172904f133408041b183621d7c3ac862503621d7c3ad8759104e1c1c8ea8626904f06c441384272329209e2d885a9234214e23e2c01500191da63af875d0b9a173c59147678ebe1d6431247639126209a0d8c1ad0ebe1d6c3ac85b70b620d841a987670e0e1c0c2e1864b0c9e194c152876309561f146828cff19ea120c2fc85fb22960f8c0fe81eb19720df440887690f7a065c0d881b315311f161658aa305961d7c3ae875b0bf217ec8a583e303fa1f1452b8ccf0fb61d843db8197037e17848b147c5a31a334c3e291911012229c3ed47c58f8a32f23b1c2cb0ec633fc551cd571ab246443ed87610f6e1d7c3ad85fb229607f4663876584d6066a3b1c2cb16321d8c41e88410eca1da441387e314ae2a8c8c8875f0eb617e48e783e3161e33f42f683d09547341c8c1914b19a5295e8c98d048ec70b2c58c876314ae341414a8d6e94af295c14a8cb11546473c6a64aa38bda1444233847b090e31ec00b838d07c60f44413876522961f7c8c18cd294af1d743ac8d07239e2c3c234868d0d1e2e9a3b1c2cb16320d4c0d68361054a2a8c52b846908ca473c58787631a9214446564b0f99fa144464647638ebe1d6c13087dd0ec6224434b86950cb245f43028b2495471d743ad8d071ade32c48e78d4d0a222c748dd8b1e94af473c165875f0eb61d6452b8b290d122c9c587860f154647560f585fa94af12dc2dd85a9085a0e741d98a57193232342f6919c94af06b41b0836503ce47546a48d6117e614440e28a56a3ab1d7c3ae875923aa2c745918b2b0a2218148ce8cfca3ab1d6435c86891a8214445904b19835a0d4c1b082a51a06359c6b4829504c21f743f187630ed222444208b1323aa354c6b4875f0eba1d6c2db85a90d2a119435c86591abe2c642ef83b309ad47562db85a906ce0d841a984b702fa474607f810101460442589cd531ace1d743ac85b70b6212ac68b848308ca2c4c3448b148f7f120c8d9476b8ed61efa3b3d1d10ece16c42d491a10a720dbc280875f0eb617143258cff1a0a33d4241846710721d8440485f923a70f8c1be51d18b6216a48d08539239f1d7c3ad8adea39b1d843db819aa3971d7c3ad83f70bf1472624191c788ce47161be91c3a2ae20e28e0c0170019452e3af875b22951e36453878ca37f051c08f4b0b8c2a183458551bd896e11a28ddc65b0cb246e612f91b7a346119a8dac84d108146ae8d585c0a367170423391ab90c620fe43b883ea29708342fd4767a34246ac325864f0e021d9c00f8be896531d7c3ae875916562c8c3058b0c95bb0ecc2ef4767835a0d4c1b082a50b6216a429c836f0a021d7c3ad8add0ece359c2fc83e307aa0fd468d8b291ade1d7c3ac85b70b52135c69a84bb162e2c6c3058b089653452c23488390ec220241bc83a107351d9e2d885a90a722b740d6835306c20a943b34a4f803e2fba3e2c48306f91d9e2808b290ece203c3e2875f0eba1d6c02181f903f6087c0da81bf0bc2293c23388410ed21f8c12e826b0bf208341f183f506fa32f2527c75f0eb60d841ad85f9041a0fd41418a4e96531d743ad87e1107e09745948466a35b1d9c41f846895bb0dbc28082951ade2b7412c804303f246b43b3883f08ce120c2438d1d18f646c600b91af814600328d6c1fd0f7608340cd8cd295bf0fd42fc4add852a35bc6b485010ebe1d743ac8add15be119c41f88410ece1da443187e304be46b45aa8b4d0c0a17028d6c75f0eb61d6432d85c116ae18145a74adf86de11ec24184871a3a31ec00c80a3071a0f640064add9ade1d743ad836106b6334c141918304d61f8c56e8adf0ed219644208466a35746842d885a9235314e48d3c36f0b89469623482612347210442687e2a2cf09ac0e18198949f0d841b281ad03c2120c65e916704d6293a8d0c371233f194c2e2519d852a45f62e0917d04c12ca632e865f1651466e05a8c72a33300540705197828e02fa8cac023004e30ea8c9cd6f23230a54130518f90c617028c6c26b2306462e0cd87db2313229c3db5187a30646168be85c0a30709ac12f4779914e1de28c0d149104d45fe2e0825f22fb218c8bdc8770fc145e61f19164a2ef1a3c56851758d1a2e228b9d15f07a545c62e0840d10ca45ac1e9516f87a245b68ac8378a2d721344155169998a070c6a05167997a070c68a5165a2be0f428b1cccf038635828b0c76110120dea8afd151104d457640a8824a2b70f441be91599046455e4538808a2ab1d743ac84cb0d59454e3ae8759099e1ab240ac8a9102945463b2914f90c217028a6c4cd08f1452e25b839ea293224c43047c391521f0a8a3c75f0eb208bc31351458ebe1d742e785cd15ed450e1b28361036e07828a0c3970775) (ReplayFast.packedGroup 6 0x27cc5aa8a8d025247ea94cc01706d611ec1c583730a9a02bc3a785bb0b6e1964271848f108a211c3b6876f113a22dc38d833f0d82171c1e1529786d64a4a94ac043235d4a4e00b838ca523042c5938154912322a4448528d86ce4a3407c528f86ce03ec946c12302594a2e16a917ca5131d843db8196a34711948d1825ca50f00e409652858eba1d641b08353054a192426a86aca50711941c8c39106f54a060508956a4ff173c53e527d8b9629ba93dc75d0eb6032c0648684a4f300d45f552778eb61d643ae8bb10ebe2ebc2dd85b7078a2dc42e4803317d549d63ae875b0eb22ec43468b9ca4e71d7c3ae85e70eb22eb44c18a7d16d6173c01b8beaa4e31d7c3ae85bb0b6e49be1de85dea337196c8cd526d85461aca935d24b06f149a61be924ba4960662933c7750f1549960188beaa4c70d941b081e8a4c31d743ad85b70b6219fc342864d0959497e2dd836706ca027c03a525d82c6496e01c893ca4b31d7c3ae81d70bc1495e14a8060a4ab20241be525390ba17028c0c5c123020f3a921c3791657492c0cb4b278f5222d43cb4b218ee2220258acbe517c20e8c5f5481d910620724e0c0b501662702583c01100192b5e01d800c8bd31d7c3ae819d0bd1297605784b48f9b1dd43e649c78ebe1d742ef497b8eba1d6c1b0835b0d0a0e3400b8019050124f6054800c91d700f400644e780ba0032030d2430eb21d74595875f164e1d6c596874f0b6e16c42fd85f900c223ac2cb859b09c6139c2758b15160e25ec1bf84ab095a195c06589c705fa1c6c459876d0dc621f449e82450c7523ae030875f0eb617e43ac875d16562cb43a785b70b6216a447580af14ba195c32c865b162a2b5c25580d101ae0fd44bd89c7030a155417e92530eda1ea445981510e32044c29c8b210a26145469e52538eb21d7459582b5030a1e5c0834a5d91d602bc92187590eba2cac3af8b270eb62cb43a785bb06ce0d9452e89c70306155417e846d0e360d0c45988bb0eda1dcc43e87af0c7605542248045014224f252ec8eb0ebe1d6c2fc85fb24861d643ae8b2b164e1d3c52e86c1113e1dbc43f86e3127a48be12284490c752c6e17b871a94bb0ad4157897b01922b5a475c0610ebe1d6c2fc85fb0eb216c41b3835b11d629744e3806902cd297692187590eba2cac3ad8b2d0e9e16dc1b3836108da0ad458d48eb8eb21d74595875b165a16dc2d886570cb212bc58a446d85fa1554360871b113a0ace45a88b280c323ac23680af0eb248bc52e875d16560acc921874f0b6e0d9c1b080610d8213ac58dc11112f523ae23680af0eb61d643ae8b2b165a0d841ad86570cb60a1456b446d8eb21d74595922f14ba0acc22f875f0eb617e42fd9243165a1d3c2db836706c2494c58a806108da1b0432d8ad711d61b8c49e803112f6034408848eb8ebe1d742f08bea88db1d3c3ad8759165a1d74595924308be48bc52e82b324a62c5447584dd163611b42e240618eb21d7c59382430eb617e42fd92430e9e16ec1b38365113e1dbc43f863b0892018449e52538cb2138c2a686c1091a47dc44e5251a49a0df2927c75d0ebe17828e6c5c1239a2172926c8130ed6066a62cc02718b1492e3de8811909a2042917c75f0eb617ec3ac875d16562cb447583612492479456b865b0ebe1d6c2fd8213245d492632685c4a48f228445b479f8eea1e7a921d2430eb21d7c593875d1656172458385cb14ba1d6c596874f0b620d9c1b0835b0bf617e48f28ad70cb60bdc923837308060dfc58a84e30a9a1c6c45b876f108e123c05780b702ce271a922c5bb2489490e92192478eb21d74595875f164e172458385bb0b8e49162db83c4a4871d7c3ad85f90bf61d64593875d1656172458385cb14ba171c920c36506c20dfc9048684a47f35946a0850f1aa148f663d86b918d948d6667923518e548ee1bc88098b82202491cc8a710b948de2d8836706b6059c0528164a46b09a468252338aaa0bf40a892318f5e1dcc45d871aa45f305c62487590b760d9c1b28bf3013e021c49e522d86b60d4c0d882e8a2df0f948b7522b8b7616dc00983c4a453133490e522784e2066a912c75f0eb617e2911c329026205f2910c5d90da1487e2a5856b23fd26d690f82f105da26d290fc9af05f6275a90ec36d073d48562299214a3ff47fc0aa521b889a0034902836b077904b61a985a902f904a609681290019486601c806e818b0c240c580c50256058a907d20f0a7125ae03e807b12d5485e32585c4a42b0dfc1de413f89e612ba09ec13f000e04f262ac36b089a15fc62a92070b7e0f54279838ca4270dfc2af840698ab155c2ac838c92eb3154629836892e325c403c8974a4231ff41a45207889a481c2df520f88e611d4329853ca41b06f40ef520b86d60e2a8f8d1f1069148260ce81e8a40f0ec4217520586da0032901c03900d548063ba885aa3ff16843d488b510a147e62a291f8a3fb22d43e751f98ad647e28fdc18b0ace01a40b251f989b211842d0848b10a247de45a884490af1dcc42b85a0a3e70bec8f951f58b4a10ba8f9c55104020fac3e9883390b220ca8f8c7fb117f230445f51ef87aa14e28f6d0a10a2242723f3c8b50fcd47ae27c86ce8f43224c3d051e98bba1b42605c24f060e06746068c0b06d1335666a8cd706d1479e32785c4a3cb06741838282a3c70dfc1e251e18466)) (q (ReplayFast.packedGroup 6 0x48d244dc8f31a690a6600780a5001903ce4e087590ebe03044c188ff0eba018407986870d5e1924328889b001e0034052829891371d6c3ac875f175e1d745d685b70b620d841ad8285095e2a32079c0f300c11fae4f88555016217a4593810681e71d6c3ac875f175e0d6c4e088ff01e60034007836100220a0457c82f70fd61d745d680c113060ad427581850e9e16ec1b38365013e255c44d810718ba307c5e88799052602343b78b1b8ffe0d2244dc75f0eb2270447f80f3001a0d6c007836100220a0457c80c113061d6c05889f100c601942ff40f38eb21d743af8bad11361a340798b9893830d9c943489b81520a623f5cd070ebe1d641b0835b0022003c1408cd318f609a457c42998f0e06b43ac875d0ebe2eb40608983056a13ac3ad8baf0e9e16c41b3835b06a6028c4e081630cae27c435e855505fa226c44e87770eda1fac45982990e2e0c4c36982e916a11e1e3af875911fe1d745d68b1b007600340548787148203c4079806117321acc3468cb119e2341c0d8922d1aea0b545a847878eb61d643af8baf06b62c6c47f803b001a02a42d883670146058c4f882fd0182260c4e086570eba2eb415a84eb030a1d3c1b2836106a62ef43b687970ffa227408486c10d7a171c34381e7054a29f403081c90f0d2ef63ad87590ebe2ebc1ad8b1b11fe00ec00680a90b620d9c051816313e20bf42aa80c11306270432b80ab030a01143a785a90f5222cc0a98717022e2e6e369853b174527063ad87590ebe2ebc3ae8bad0b6e16c41b3836106b6028c05580a9050a12bc0b18af91722270432d8c72970f0d841ad828296c333bc66781c117e52c6e3af80c10eba0d941b0801103be49cc2f0922a962b12d41458a8d9722466c57c47ef8ebe1d643134775830a042c04d80e98f3222843c240e79722035c57c40c181822a32072c75b0eb21d7c5d7875d175a196432d8b9101a22be2060c75f0eb21d6c5d7875d175a1d3c07280c101d2039c05580a9148227c45cc80610d66137434682ab063632c46ac8d07022e04548dd8b510d7a48b445282990eea1fba546ca8d0ebe1d6447f8ad6951b16dc1b38361001e0442060c5b106ce0d6c06080a902c501663ad875f00b601642ff4a6f8ebe1d642dd85b106ce0d941ad840707b201041eb8ba3013a05940968b8712ae27c4520807b022e308a521c74f11661c6a451c8a3120321643ce48f397e60e9468d48458b9a49e23c3c31b06911dce15186ae8bd30bf40aa459b814e11d2245c65b1635015e3ae875b0eb216ec2db85a908f6489424580570cb20ef42cd86850cfa49c43b886490c9a123c26b84d91a5a34545f58d631aa20e9425d8b608b3716dc2dd83bd0ebe1d641b2836117e6346c69a83a516d6028c2cd85e914de49c40f445e98ebe1d740df85cb0bce35822cdc75911e61d7c3ad8015001a166c2fd819d0bd213646b0459b8b7616c41ad80e1035601a42cd91fa8ee31d7c3ad85fa89b31d7c3ac84d90b9249fa26cc75f0eb249f45b5448f86ca0d8490440c78b96499202bc48b00ae031a222c5a101931e644508852818f1d643ae89850b7616dc1b38365077a2dbc06380a112b200cc9388b14818f1d743ac8901244a003c063805b235d031e23d929a80af03243ae87591202122c912854d015e16ec2d88367018e27cc17e848f0cbe2bec06180cd001a111452184d9080e017402b92030259166e02084068a0f1dc43c344458eb21d743af8bad0e9e16ec2db85b10b520ef45b784e1088a136420380450a0e47fa26cc75d0eb216dc2dd83bd16de010426c8c91192a0e945ea448f8eba1d64912848b018e27cc17e80c91202153423d80af0e9e16ec2d8871b11761dcc3d7815502a20114203848f0186033400684d982261d743ac836707b22e9c09681171485123e3ae875b0eb216ec2db86851a3634d41de8bf3074a2dba063c75d0eb224042dd85b106ce0d6c06080c7001a016c203804102c903263ae8759030606144f9898524f603245de865f15f5122e912875d0eb216ec1b3836508064a64245818701422562245c75d0eb24a6400b836b08f60e2c91284030916164c2cd84d909ca2e6c4c2884502261d643ae875f175a1d3c2dd85b706ce0d9407780ed01420f0c0308a4312b2171c18d848e908b1d6494c875d091613645cd84e5130a166c2c9801706d611ec1c5922508060fd42d885a906ce0d6c0b289f3108a14e423785c4908b1d743ac8ba70eb21d743af8bad0e9e16ec2db836706ca03bc07680a10786018452189590b8e0c6c08b848f848a18ec0b8887b11821ec2245c75d0eb24a643af8bad244a0fd400b837306d615343a785bb0b522a34247848b108a1682245d22506d60dcc00b83f525322a3420185b106ce0d6c2ca91f902ca122a8fcc75d0eb216ec2d491f9174e491c52185078af2141a923c0a5026600328fcc75d0eb216ec2d4856d0a0d122e2a680af0eba1d643a785b10b5247e45d385390a7a117c369848b0e32211e9238846a3f311ec057875d0eb21d3c8fc85711736290c076929b8146036a422c43b0a0f10bc5c4448f8a9a02bc3ae87590e9e16c42d4884f10a2214c3bb876d0ede1ec43d4884511661e64247848b0e32197c22f86d315f614dc5d386df0a26143c2838b5502a232644f981250192290c4c281710676041a546c75d0eb20d6c17e82f105f6) (q (ReplayFast.packedGroup 6 0x7bc3f7843305560834912840703e231ec0f085390e0e05442ba84e313e6172c4d64575811e1d743ac89590b9624aa271c5b10b5214e41b3812d0eb2054417b82af1812308c0438bd485ef023c3ae875916aa172c53442af8232045451f41f186da0e6c1d981f08557010c2d485bb03da1fbc219836d06ca0d841cd81b903e20ecc13ac20d03d107c62dd85b1080e48920a8c5a90b6214dc2dd836506ce02743ac8c111a822fac6218d511aca021c287895481cf0db42e240c199d2358c14a8d00811f039c060808f02a2305a047c7590ebe023c4f8835b018216c41b3816702e2059491b88ff039b00fc00641718eba1d6c06980d50d0905463ac875f0b760d941b380c10142255c0738bf3010e3122073c35b018216c41b387590ebe023c4f881670eb62ebc3ae8bad0cb2196c07340e58ebe1d6c2ff408f8eb61d643af8baf0aaa023c3b680e50e9e1d745d688b309162be417e871b0cae2e1a095c043001904a60548c9881cb023c3b687a90eb61d643af8baf0aaa060c060875d175a16ec1b383650142255c0958b9102e2195c32d8af9025217a40238a8b033a03945b5927301a20542072c7590ebe16ec047876d244a04ac5c885b701ca478a094c75f0eb204ac5c887a90b6e16c4057812901e612d20b8c75f0eb2023c3b688b30eb62ebc17e85550e9e1c6a094c7590ebe0d9c1b085b7015e04444c180b115f216ec1b280c10142255c5b59273025206740238a8a82a31d643af85bb06ca0d9c06080a112ae16dc1b0811117a200cc4c1412b8eb21d7c459875b175e0bf42aa875d175a1d3c32c871a82531d643af85bb06ca0d9c06080a112ae1d6c5d782fd0aaa060c2db836102aa2f1405780330222260a072c0f324b21d643af85bb06ca0d9c06080a112ae023c3b688b30f521d6c5d782fd0aaa1d745d6874f0b6e0ef42f080e5008e2a2c0ce848b15f103960c185b70b620d9c1b08155015e044425684b50156133494280fc811f1d643af818301821d745d6874f0b7616dc2d8836706ca1e5c44e808f130613ac15a8109020e02bc05980a11722255c0198b6b01e60f1407284b481e70dfc91240e58cae171c360408f81821d643af85bb06ce0d9494087590eba1d7c5d681511732137442887b30eb62ebc2aa818301821d3c072833b055601840758a410aea16840ba808f01162f12072c89d0eb21d7c0798af90eba2eb40a88b9909ba04ac3fe875b175e0bf40c188ff0e9e0d2409480c301ca033435e868d00c203ac520800d063e0c5c56681f116a104ae3af87590b6e0d9c1b08343048208fc53e8a8b02221d643ae875f175a1d3c072812b0d8105463ac875f01e62be444e87fd0eb62ebc17e818301821d745d6874f0b760d9c1b280ed01de290403082ab06360d2409480e501a202845c8895709c6090411f86c114fa2a2c095c5c7091d04a62db836706c20442079c7fd0f661e5c3ad87590ebe2ebc17e818301821d745d6874f0b760d9c1b282af01e6260c094859309ba2e6407680ef1482018418d8349013a255c095875f0eb20cf4044817501da2902095c7590ebe1d745d6812909ba2e642c9879701e6260c15787fd0f661d6c5d782fd030603043a780ed01de2904030831b069205d40468bc482531d643af875d175a1e5c07989830b6e0d9c1b08129015e0442094c7590eba1d7c5d682af0eb62ebc32d874f113a1b043cb80f3130621442db836706c204442e387590eba1d7c5d682af0eb62ebc32d826305fa15540c18145018223fc3a785bb0b6216a41b3836506c2028c0508957244a04a45b584d9088e07a42d08191002a4664006827514de1fa424c876f0f5622dc0a88717022614345cd41298b7616dc1e2801706fe0382079c2af030613ac058810681831d6c3ac875f175e1d745d680450182260c0c284eb056a073457c87eb11e61d643af80f3148203044c1818511fe16c41b3835b0f92058c089803902520bdc0068b51116204ac18b877717461ec42b881708f931d643af88f311fe01648d742f78eb61d643af8baf0eba2eb40e68af90cb60bdc47988ff0e9e00e4094800d16a204ac5d185490dbe1c5a3cdc1850aaa02c42f4478799421ae46584237a47a31ca0e6c75f0eb208dc53e87cf03221e1c0d687590eba1d7c5d680c113060ad4275818523f6255c0188241021207343cd88830f9147ee2dd836706ca027a3e7c36106b61f3c14051f9830a4a423e7c8f30eb21d7c47f80a315ad08de3ac875f01e629043c3875d175a03044c182b509d606143ad8baf0e9e0d843e780af23f2479454582fb0146041c07c8799036e1dbc56687ff063e08dc1a451f98f9e489432b80af11e61d643ae875f175a03044c182b509d606143ad8baf11fe028c083800d0f2e016c3b689f10aaa466e17e8a428f9f23cc3ac875f01e603042dd85b106ce0d941b0835b050206440ce8a8b0f9e03e400380a902c6027c0354c7b8eba1d6c24b864d0cf91f3e3ad87590ebe2ebc17d80f314821e1c3ae8bad0182260c15a8185008a1d3c0db8acd063e08dc1a487fd0eda1f3c1004bbd869204243ff8b1591421e62479c7590ebe03044c1836106b60044007801311e62a36140926091e71d6c3ac875f175e1d745d685b70b620d841ad8b1481e727043af87590eb62ebc47f875d175a0d841ad80f301e20034008800f00260a0457c865b24c2) (ReplayFast.packedGroup 6 0x1d745d8808f16e217244e38c4317d6021c60842998eb21d6c2dd836506ce027c4ad8299002e005493887c8853301643ac875b0b760d941b3809f12b616dc2d8836106b604440b3898713ea21fc00c87fd019b30145e88087183d01663ad875912060d9c2d4835300b229140be89c124b60a643f540598eb61d644818059001e03343ad87590b760d941b3809f12b61d7c2d4842f171601ec61e8c3b081a1894622406d87ee00f403640598eb61d6402c89f5008a16ec1b28367013e256c3ae8bb1011e16dc2d483610222261c3f5887f06e61e2c5b8882100622a0c4228c1f00f62e2c8e5842e90431d643ad85bb06ca0d9c04f895b00b227d443f85b7011e1d745d8804506c204444c383730f162dc41e187eb0ebe2f4442285e08f1713ac2248245030e1724019809b075a1e2c403882090ff1d643ad836706c216dc088898700aa16ec2d883bd096a2dc45c9803301662f423f5c0550eb61d642dd85b7002600441de87cf11362dc202cc75b0eb2240c43f8059001a019403187eb151d21fe05180030eb21d6c1b389030b620d6c92e413f80aa1d6c3ac890306ce16dc2d8836106b602bc0888163130e00e400680ad027e0a145c980b515f9211605780550eb61d641b0835b13ea02cc0588b9315fa0dfc145819d00e91ff602a875b0eb20d9c2d8836106b602bc0b3828b13ea02c457e47eb8eb61d7c0fe85fe8fd302cc2a791f88f1301543ad87590b6e16c41b984890f1111062dd85a906ca0d4c22047cf80aa1d6c3ac875d176216dc2d8836106b60a2c25a8afd0cba2e4a3c4c4b51725110621a823502a31d6c3ac8b8b011e2b4c307815087072f940438c0e82a31d6c3ac8b8b0ebe2b4c315807d188903ce44280c390b21e2202fc2450892025a02ac0550b8e030c32b875b0eb21d745d8874f06ce16ec2db836106b604444c3805f0f5e03cc93083bd01420544008828082a31d643ad898712060d9c2db85b106b6496c0b189f501662e4c25680ab099a00344e080fa81e7017c079875b0eb2240c02f83830e9e195c02a85c706ce0d8406185b70222261c3ae8bb10f5e16c41ad8b93071a02cc4fa816302ce016c054815087070e041c1897a80bf1d7402a875f0bbd0156061875b0eb21d745d88903011e0d9c2db85b106c20d6c02a816302ce00e4088898708822dc42e48beb0066256c02f893c88831d6c3ac836701860d6c2d8805502ce058c01c8903245624f2063c0c7150501563ac875b01860d9c2dd85b706ca0d8402a8111130e49dc1f340558eb21d6c061805516e2023c3ad87590eba2ec42e483670b7616dc1b2836102222fac4c3803307cf027c4ad41ef9a8214e465085111751015663d83730eb21d6c0f78afd13ea060c06186570eba2ec4481808f0e9e0d9c2dd85b70b6216a41b081110786261c05082b509d6011400987cf16f2497c2208553091e2a0c2e580c71aa21b044ad889d113e015445a88a1001a20bc42980a907ce168465083c70a1214e45d447cf98f6030c3ae875b0eb216c42d4837f07ee2e4c33e80b30c9631ac63f8c670a6e143c5d441ef8eb61d644fa80c306ce16dc1b081ef0222261a0f7c75d0eb6098c06192610d0a1d645d8808f016231b42e480f316e1033601e91ae81871dc43e792250eb61d6448185bb0b62030c2548407008646bc3ad87590f9e48942dd85b1018612a420380430142033c06640c38f9e1d743ad875906ce16ec2d885a906ca0d6c1a9867d0c9a030c021803f03de07b429c8165013a05f41578ad312b6291403c8c2281871f3c050875d0eb61a1491287591206030c066c9870fd21b8c4ad40c38186033400647e98eb61d6448191af002e49c493b47cfa44a0174007875b0eb2240c8d747c9811e1d6c3ac85bb0b6e0d941b081e907862a0c3d9c84516e11ec62e581e915051db60c182fd0bd3155491885e88343060c91940a181421dc20b8c4cd01f505463ae875b06c20d6c006838500320a04342412d814a1f12050c12d0226054432b836d0eba1d6c3ac874f0b7616dc1b38365034202bc052800d02e2005c05087990eda0f142e387b1030a1ebc5d8923313e51ebe0c282b509d6041c45186c08edb023c3ae87590eda1ec44c285c912fd1e663ae875b019e0334342476d811e1d743ad87590e9e06143cc92331762256c3b68b708f33023c3ae87590e9e27cc4ee89190edb0ad42e4876d245d1dbe42c87ae8edb06143ae875b0eb221f443f876d0ede1e64083859709d62ec48cd89f28f63023c3ad87590e9e24344b48987089209142aa82fd0c762c6452147a98c9217120d0c12d02a20db43d4893d0342006493047a986b60db43ae875b06c24894140868524c20e1449e412d86b60d4c09682e90ec3192c073412d8b620d6c1b3816502a21d6435e87a903f207f491283e3025a0abc1068760855f0abc4f789d90236269a096c36702591eae1c0800c8ec31d7c3ae8cb519061d8465085e10bbe06fc1d083b3248632423b0c6db011e1d743ad87590b8221743b087b7032e06fc2e582f717621b7c5d342af855e289c08b8b4a8f5316c42d4853b0eef193407346bd8eb61d6432587048aeb0db4055864d2299138e3ad87590e0d0aae3ad87590b6216a429e85390ca61c120a8c1510ee107c658e863a82a300fc1b385bb06ca02742d8835b02ca023c3ae875b0eb216a41b0804303da)))) (q (q (ReplayFast.packedGroup 6 0x2dea1ecc3d910961a2c3448a9a90971d643ae83d900c21a34560484583fa17ea410c8a910e11ff61b08353054a030403047eb90ce17023e7c68f0ddd1f265d58a7b0b9e2da23d9c75b00c22bfc36b8b008f631b9436f80548f5f1e745c186d917011e763ad875916762cfc36b8b3c8f17009c69d461587c64602307c6150c1e023a3c4cca90a2a35aa337c07b00fa280a32ec5150c7317bc8b244dd806608fc0238774897b19bc2e240d581aa0c340a844418b021d321f3c58709ad0f6654f917715790f0622e8257013d0efe1df85b507810e7e22985590b7d0aae3ab8638853308ec31b42378cf6158439441678eb60b0c33b86cc82a3062c0b340e385fa1c6206ec0e300060372099c4ef0b0a11342df41318bee4a4a091c015035103ce0c380490aa60552076c18305f2011c0aa40eb84d609c47d440cd8c9a0dc4053849b08ed032615a84eb0b42032408340858c9e1c1202cc2ab09c501563ad87590eba2ec4047836506c2016404280cd00aa03943d88c4281cb1d7c3ae8adc80ab033402c80550eb61d643ae8bb106ce16ec1b280eb018e05441f380cd176e023c3a785c701da048c072804500be03cc917412388f602140668c251866015462487cf0eb61d6400780cf01aa2f34600898713ea00cc018804716560dea076c055019a3124042875b0eb21d745d8836106b62e4c32e828315f903ae0668c3300aa31243ad87590b6e16c411b8c4081cb1d6c3ac8055019a312404287cf01ca291448191af019a30043ad875906ce16ec2d8835b007e059461189f5022e01245d48b7907b2101a072c75b0eb2240c1b385a906a605f405181cc819b021402c875b0eb2240c3ae83670b7616a41b28353019a03941d9809f12b6048c098813302fa03b40758b2d0d6649d45fb8087183207be007925a82670214072836106ca04cc0ef924e827f003c56b41338eb61d6452280cd00b216ec1b2836701ca027c4ad807b17160e5c04283b30246028c080807915a606dc9274131810a0d8402c80cd01ca0ecc099805506b616c42db84ab050604c2099c75b0eb21d745d8898709d60ad40428059019a03941d98123015e023c2dd836506ce027c4ad8449048a061c2e3838f0e9e16a41a9845f014e13349148107173a03ec3ca879d02fa230442c884b110a12f431c856b0c062ea4298843282631d643ad8afd130e021402c80cd01ca0ecc09180af0b8e1d745d8874f172619743d7412380aa1d6c3ac83670b6e16c41b0835b051604443e784b515fa261c63980b5172503963ad87590eba2ec404780e50b962a0c042926281cb021402a8d6119921d6c3ac836106b60a0c680826b15f903363ac875b011e1d745d88b710b9203344e38bea819b1d6c3ac8b71010a1d743af83670b760d941b0809f12b600d454185df03d102163ad87590eba2ec4481808f06ce16ec2d885a906ca021400a809f12b604fc051800d01ca2dc44e385c91886021c60880cd24b600f40f78d5081cb04fc0728123003e30aa091c01d027d0396072875b0eb2240c04280150146003409f808f0b760d941b3809f12b611240c380af00b201543ae8bb10e9e16dc2d4835324b20f1414c8397173a13741cf817d024604c4075813313ea2d5c3598ba905de0544043921e873f4964072875b0eb2240c04280150146003409f85bb06ca0d9c04f895b00aa1d745d8808f148a04041518151010e01e456981b7150606a40d385cb01a2304402e838c8533496402c80e50eb21d6c2dd836506ce027c4ad80550eba2ec44818b8b073e03b426a8a4500f605466248c430d723132072c75b0eb2240c04280150146003409f85bb06ca0d9c04f895b00b2261c019803116e22a0c14c81d724ee11041cb8151036e4a34072444181464a3c072c0db01b20dfc24780e485331d643ad85bb06ca0d9c04f895b030e0214057875d176213ac15a81070f3a2164442813f00622a0c0478449048a1d3c1b081e70b8e18ea09fc059179a04fc92c802317b508de2558483172504fe02a8bf30eb61d643ae8bb1011e0d941b08beb0b961ae45418bf703ce135493640cd80b21d6c3ac8903073a133402c40858eb61d641b385bb06ca0f9c02c80550eb61d643ae8bb10b6e16c41b0835b019a0114008829916e20214639813f076612d45c9865d050a2bf209fc05518e61d6c3ac875d176216dc2d8836106b608dc1428afd0cba2e4c25780c78ca24552042c75b0eb2011414c8b7106ce0d842db8111130e021402c80550eba2ec404785b1027e27d40598b93096a0ecc42280c685331d643ad836706c216dc088898700aa1d745d8808f00661e2c5f9878917a103363ac875b06ce0d842db8111130e064402a808f0b620d6c0b380cd13ea02cc0588b9315fa12d414c804700922a3c5bc819d06fe2a0c92787b285330dcc3ad87590eba2ec4047836106a62f143c5803116e22a0c1bf8c0b01c901663ad875906ce16ec2db85b106ca0d841ad809f12b6016414c811102ce261c4fa80cd01662e4c3f5921524490a6622080a306ca1d643ad85bb06ce027c4ad85a9086a054414c89030ebe00340f685fa888311048a387590eb616ec1b28367013e256c3e4875f0eba0d840ef85e088830a643ac875b0b760d941b3809f12b6240c3af85b70b521fac1e192590882189494a842e8fd701643ac875b0b760d941b3809f12b6) (ReplayFast.packedGroup 6 0xb9c8d4412d816e227c2dd85a91056015c1f0889f1a7233e42db85a909ae16ec216812d18750f861f0836f008616a42dd889f086a1e2c05b43e1816e0f842db85a909ae015c44f875f0eba16ec2d8842d15161ebc3088539007e0b9c0fd85e1036e25ec5474611913e0f8402b8a8b0f5e16ec2d4842d016e16dc26b875f0eba1d6c3ac836706a61c1c16582e702fa178442e828d036e212c30885ed10c645f467f4863897623fa42ec3670b6e0d848e843e18b6e16a426b8057113e16ec1b08353054a0f846988cf91a72337c14a81b100c229e4216897b1652182c344896887c3015c1a98361054a16dc2d484d7113e16ec42e836f008610d41f08a4719d633c4615841512f5217602b86d3004e29c2415c36f008610d43c547e197fa007462747b78892168442a8883110248ba3c5c3dd0ebe1d742dd85b707ea49ba308cd4d097634f205bc0b7234218423b9c3710b89184644f889b1a6234ec2f580b706e21d743ac85bb0b5210d461d86110ca233e4357828d0ee6010c53589868ee734c42f58aab1a4d184644d8c3b0b5216ec44f84351a6234ec2f580b706e234b42db8d390e5a452c66086111256010c1ee83e107ea14041dd84d90b8206fc430885d1126229c45587b70dde065c35ec2cb03fa07e2308cd2d0eba1d642dd85b717122aa435c83bb18f634d205bc78b1136337c3ae875900ae02dc3278772816f015c44d8c3b0b5216ec44f84351a5633e46988d2d0f16337c1b385b706a634e426b812d06de010c1f088670a0214d464a817d0c0e17044328863109a21dc3d288410fc2119c05b82cb0d7a34d4243848318c646c468640b784c2097c08f828d016e04040518c628c0f1844303808e825b34c43ad87591a4e24ac2f6897b0b820a34432917d109a0b2c41587070a020f4a02bc89b187616a42dd889f086a34ac67c8d310eba1d642d88d3b0bd617044328863109a21dc41588410fc2015c556836f00860f84280853b08d2119c25b86ad0d6619241468d3504ba121c135812c955b34c42f58d271256143c1e94057913634ac44f8d311a7617ac2e08865109a210461d85a90b7610d469c872d00aa2ab41b7804307ba0f841fa85011a1a119c242805718c52ab669d8d2b0eb216c42d48d270a6e24ac2878b82955724ac8be915f0f620f4a433c5bb0b6e0f0c433497f99fe355c13087e110ee1eec8a58195198d226e01080251799219e4bd875f0eba226c55481b71096219c344897e94e316ec44f85a9085a1d6c3ac85b706c20d4c6758cf119c633cc2f6840d054a25ec26b86530e0614048b9497b94e21d743ac897a95531d743ac808f171217245ae4aa78dde458c4154a9b842607e2547c02518992a2e44f802518892a0e53c81b09207173452f479d8bd617bc6a2478b92061e741b78a830b8a193c3c54a8392061e741b785c50c92010c44f80271a6234b469a85eb0b82217443188a710ee1edc3f08cf9150607e40fe914b1982070c0ca4a8399f20b2c916825f230609b4096ccc1025a318a3cec79d1206009c69d8a8183621eae17380858eb61d64042479d804e349c48181ad0dc234ac2878d2d113e34c42d885a90da614dc2dd842d06ca0d843d5879d13e2182c8a581e113e91eae01381ad113e1b4c1ad835305d21eac4958c3a8f571eac69647af9256103461e479d8f3a1ec43d747ab815200fc2dd889f0b5210b43af875b0b620d941b085f9229617ec10981e1080e226c1b587aa8f5f1d6c3ac87ae94fb17bc8ce4a7b9a060a546b44903913e06b41b2835314f6240c01f823503f5240e0d6889f0362240a53dc1ad113e48b41738903804e240a53cc75b0eb20b9c523870694e7140452ac2cb2349065613581948eff21343bf489fa28e227c0118a54940f281c03d8932946728cc03c894e94e31d743ac8a7122ea0182538c6890d1e2c32537c6b90d29226e3af889b14de173c2e58b5894df1d7c3ae8b850b9a2d6a535c53107c129a632c8aba912b21dc44a48ad90ee22b252cc00d019e03ea525c02319d129261b385a906a602a40be4a478a6a06c2522c2950ed125ee4bd8b7e92331d7448c489b8ebe1d7444d492b949229146984919923224ac52585c9148d29560128cde9493104c20a8d26948b103c6a24a438bda45c2520c5c124721eda4fac75d0eb2023c5d385cb14f127ce2d885a90a7a02b429b490d921a313a3d9c7b30f621d6c03087b30db22c7a4f8c75f0eb6023c5d086d9168927be280846893bb224c43949d98bd61cb44d349c18e5a1bba4d6c5ef0a2a0f4a4d3c6ef22a222aa4c3d28b192926163af875d16c62e7c2e78a7492331d7c3ae8918930717ac945490386a60d841528d311a7634e466f890319f125fe3068b8490971d7c3ac884b155925ee584868b16f925a63af875d172e1a2c58b495989b21ff243fc4d90ebe1d743e486d914be2d342e78b308f931d7c3ae875b0f9113663ae8759011e136443f85cd16dd255e3778b0f08d124ae2e585cd155524665658a490b9e2aa2486c35306c20a946228c2b189a30bc481c72d24ad23fe8be8d0691e70a348be48b3897622768d584688ed31d7c3ae889d0ed22c0c2e58b04913f4654615489d8ebe1d7452c8a5b0b92295244dca7114e61724535487f8eba1d6426c8a8090e31cb430d43d98eba1d641ec48678ebe1d745588aaf0b922a9a425cb7f0c1a)) (q (ReplayFast.packedGroup 6 0x1b3a8eec5570a79476e00c8388a3b30ccc0be4c33858a0442618cc31186616fa8e8c6530a6602b423b45d38d72174a8e5c01f1c2d46c67fd91a9803e372a8cdc40d079d46561d0839ca3173ff48bbc0211b8d45d68559171804237ca8b6c0271929458e00f8d76a2bf0acc9084b97851a2e5a8aec501028a05028acc47b0a0211da8aac28d037545460eb81baa29b00846d251498a6602b45d45089804e3c9a6c0c01f1c5d34ee183824706d1327664e8c9b06d134e611991dc9a6b1ae42ea4d31803e38220dac295036934b624186669a570a5412e4d278d72198a686c4d701f5341e734801d1b0533e6733801d1b01337e2418fa0998300846fa4cb5987a3c12654c01f1c19328600f8e289933103c1e74c95803e3732648c44f073532360eb81b8990747c439c4c7f857e079a636c511229e17043b191b51559319e460887698c712dc90e4c418a02119a61ec01d1bed30ee25b84649847119460fc3a1183312dc1ce4a7194e20f4a5dbc4cd24520e742268bb6982f20441be4c0f804a36525dbc39d17520edc5db407580ea00040384c0b88462dea604c7090e0a0cc42204c05857a1b32600c42317e70ed41cd4be5804e42225edc4cd07392f5600f8dea91570e844554bd1a18e2f360108dfa978b2eac23b4bb78a3214942df4bb1814e11da5d7c01307112eb624b84751757000c1c64ba98ca611e25d1d15706f129e6232883d10721d8c8ab83cf14f20dda5cecebb173700746d74b9983b60a6c0dd4b9784c609725c9c3d31723475c2334b8b845607640dc4b89890e11925c3d1d707a52e1628891b296ff403c5a5903496fb0ad43d74b7b875e0e6a5bcc3b307352dc6225838896df00846be4b6b881a0e525b4c7b506912d8e00f8de296bb20dc4284b5b87660e725accdf304d638025abc4f10d992d4600e8df4969b0dac2e24b4b84d6097259fc3a108f6482a59ec02720612cc61f1847b07192cb681a80251dc92cae14681bf03752ca635c8664915322a42e04b1da06200947704b198a224592584c2df16112c5e13c91d8961f09b412e4b0d88ae027a584c2e506d12c1613d81aa96071bc42e24b018ad20c440a84afd8e86189257cc22b15a7074c0dc4acd90aa1f6a560c08700a122ae455839a957b071c0cb4abba4a646240dc81bf032d2ab643b83d3118312dc4604aab8a220e6c1ce8409096e0f4c8eb8876955306fc0dc4a9ba36a1ef2547c26914b12a2e243826d234529e61d08a7188120e6a38fc64b0e3e1c22535c485113d29961358a59a3160972523d16d079d261e009836b001925ee1b5921692e31ae44b5c6e711221a524b4c48308c924ae1d0839a91ff00641c648c18812487245ac6b9090e1992455c409079d22a68da8464914f00640d548a1a2ba0f3a441c8831e15227e8e284649137197c12f4893879e45641bb488b84c222263f2882c910700746fe48818a220f4a43bc51108d121ce31b8b2110a121c6125809e90d712a494b486981462962433c18323fd137622384dc8193061406445e9830617a2236c75308d91fa627287e890cb25ac4b8485983063232426c04114d50a663ab829882630dac09840e38ea6038a245c7550915207e3ae9220900f1d748f446c18eaa1b0235fc7550d7d054e0c1815282ab060c0aa47378ea21cda39cc7510e711c563a987148137061c04d4097830e025a31ac7570c6918ee3ab863a821706140854107830a041a082c185020904260c281088e2f1d4c38b471b8ea61c6a389c7530e251c663a987188c6f1d5c31b47f7900e1fda3eac8070fa91fe642c881e8f6b21643da47e58ff21f923d3c7f90f4d1e4e3fc87928f4b21343d24791909a1e423bec84d0ef920de44188369063220c41847d991061f623e8c8830fa1206e450881a905f22d441747f3916a1fca431c87711151e8e43b87a28f1f21dc3c7477b91261dea42dc8a910d52156453888890a7229c43445c190ca17022d0c85b0b41214642a85a0909f214c2d0480390a21682400c84f0b410d26401834882eb20041a44173830205ca04cc187013103560c0817480c7018c06a44418eb2110211bc75b046d21863ae91ea80db004c036438b80320e2a42fc01510bd017e0c3805e90bb1d5c917459b86e2166a425c4f3242921060c492229057114c9094805802229923ffc2bf23c91fee00a91da813f063c04f41638316058a1c4c36b071102760c7809c82c3062c0b04165831605921eec36f07b9191e3af8646871b0dac1c6447586e211d2239c37108e511c61b88470870f0dac1c3439d86da0e721cdc36d073511de1b8847688f30dc423c43db86de0f6a088c18d02210f7e1b783de8da31d74368474d8eb21d32367c75d0d9d1b363ae86cc8d971d74365417d831205f23a5c7590e951d263ac87488e531d6c39447d780762a6a1e0c18f078103162ae80c48f9f010c8a947c7839e0d243ff88a10f8d1ebe1a485a1240220123c5c7fb06911b861a48807100918462e0917d10ca21844268893108222ac3e78468886f12ec218c50f07a60e0e8eb846886cf17048a48872816f10dc2d3843080af015c370805706e2467c05b889f0ebe1d6c3ac83670b7616a41b28435113630ec6988d3b1a721cb4938809f0bf2473c201892b0706253a1f0c5ed079d04b62f58870810b23043eb40578eb61d642d885a900ae04b432780850e06) (q (ReplayFast.packedGroup 6 0x1c4454b8d1f072e039431a8a9487b3015c02e875b0ebe17e43f7875d0eb216ec2d4921d07b21acc68e877b87ea10ca3a7c05d01021d6c3af85f900ae16c42d484b709aa1334247873b0e5a1c4468e83f51a9a14dc2878ac68e7733cc6ba82951a151c46040848f00ba1d6c3af85f90b6216a439686d71a3a0fd429b846915861b8e8da82988c6b17246b2440b9622183454c405da296017211dc4d52439021626a839c80bb1b8c11d805d06e6015c3ae8759081618d49278711010a19549228bda8e2306f402181fb0c9e2a0c3808cf119d21f3c1ec83971231102e1b083530e22193c20581b905491c46146823b0eb61d7c2fc83fd0bf601740fe83e300ae1dec0dc873b00461c42371c75b0ebe17e411d83fd00ba17ec0fe83e300ae1b8c3a7820d0c6a1dee3cc839d037e0e841bc880d10261dec3b58197181a30945608bd68f331aa426686548e9f1b8c327874f037a102e14685b106e616dc02e865309561d6c3af85f90bf6015c11d83fd0ffe06fc0fe83e306b6083402181fb05960b9c0b2879907420e7425b80ef01ba102c6678d05151e31ca205c36506c20d6c1a9880b090629ac4ba840b18b9202e67f8cc7151e31aa3ccc80b0f3225fa405d243199d1e66241837710261dac3f2819704c232e23a7c75f0eb617ec1b08353054a083431a46e3810208ec02e875f0eb617ec92781b90dc6194c327874f150630aa3a7c5b106e616dc255875d06c20d6c110820d19b632dc6748cf119de339c141826b0d72120c57746e38372015c927875b0ebe017404085fb03fa1b8c8a5875d0eb21d3c3cac28d01091d3e38882210e7730bc6128a6518911c4666d8cb714ca33ba371c0810fde452c3ae875906c20d6c141890d0442336c65b8ce919e633c4677826b0d721cb457d463586ca0d84906448f9ab21cb46ae43d78bda460211dc37301831d6c3af85f90b7616c420382130bf501761b9875f0eb617ec2fc805706da16ec2d880c1080e0874033805d235e08ea060c75b0ebe17e41fe83732296010c060823b86c20d6c54640c180ae0284325835306b61d7c3ad836503f60ba43248373010217e41f1836d0eba0d84052800d0f3203041eb81b9037e07a42ef83a106f2204c3b588450476335a1ebc5bb0b6e0d941b0928503be493c1e2876907ad03061a9835b05d21fbc2dd85b706ca0d8414681bd241a493c07c83c5018204d448c890d0c1a08843e489850dae33ca1ebcd650e5a358a14cc6050b8108ee669872d014102063f780570eb61d7c2fc85fb010235148e78d1704760a640d68d0303fa0f8c1b083530c6a35a415283d71aa619346b3875f0eb617ec0fe8a652296332a1ebcd170eba1d6c1eb847b090612146b38c6f0d0a09fc131848e87af117c68b837d07ae203c6b5883f0c962c4a14ccd0307c633ac0dc82991ad218d6063864f0c92354c6b58d6709060f5a14ccd0303fa0f8c3ae875b0532359c325864d1ad6354c1eb847b0d0a098c0ce848f94b2332a1ebc37d1026203c3f2883f04c21ec42334299837e07f41f1836d0532354c91480ab099a0f541eb8473001a11ec0cf8ccb081709ac9344299837e33ac241837d14ca202c665885b24b22fbc6af83a91a6908ee3f7823b00ad02063f78057010208ee14681bd19d60a343ae875914f6021626a86b281030f1c02b87ef0ebe1d742d885a901021a1c063864f0c92354c6b585371a06359c28782230476102c19082990db202148d28b9f0ae611248fd873a85330c84343875f0eb62c7c5d086a908922e5414c857310f622fc39d440b8eba1d6402a8ba70cb619648db825c84771fbc02b8081018e354c3278d6b0a1e16c41e385a90a6e1d7c3ad85fb0bf21d6411d86e312a908ee02b875b0ebe17e42fd83c701021fbc0638d530c9e35ac287823b1a0619246b385b10b5214dc3ae80850dc6254211dc5b1018e16a432785370eb61b8c4a942238eba1d6c3ac8ac9158a2b1c042c6d9237502061e387ef17761d7c3ad85fb0bf2015c3ae87590e9e16ec2d48d69086631143718a4f035a06f40dc839b243a12dc91480ef01ee354c6818223010224bc48d89351266242449889370816104419184eb010a18d42e386b92426359c415848f0d09021643d8885117e215c39c85490db24692040c7ef0eb61d7c2fc85fb0b760f1c2d48433188a1b8c52781ad00ae06f490e80ef01ee088c5dd875d0eb21d3c042840b082202044838923125224944938321056a13ac38840858fde1d6c3af85f90bf616ec1e385a9086631143718a4f035a015c0de921d01de03dc111875d0eb2252c48f894d1216253c11d82b509d602143ca801d0211021619180848e2308ec14c887b110a221c45f871084471d7c3ac8865140201f45198321047201e451884490c6e21ec042c085044528065dd875f0eba1d6c3a78a0108161044503807b056a13ac5028a09048a18dc442890110ae04242aa8087131a01a46094a018ebe1d743ad87590e9e2ad45578ab315621124122863710f6221444388bf14020ad4275857b06461c4637088570e221ce2909c75f0eb617e42dd85b708060f12527c7ef149e33aa900c6e710b617528ffd14b03d147ee14c88c596422312565c60f0ebe1d743ac8acb0c162b42422c75f0eb621140cb51f1807a0ff41ee51eb874648ea8f4c75f0eb617fc0f683dca3cb188c3a651e3857a) (ReplayFast.packedGroup 6 0x2844058759027a0abc3c38cac90cb0d9c096480b8eba1d645d387b116a91e7602b80550ebe1d6c3ce836d0da6181c02a875f0eb616c42d485c50bf607ac405853708de0e723ced1d50f621d6c3ac879c908b1b4c30380550eb61d642d885a90ee217140f5864d0a6e202c3d8879c90171d6c3ac8b2f16ce1b645b2479d966a1b5c59946078c0e015a3ccc8c50c6d181e8a591cf0f3a1e6468b86071a3e17ac65e875f0eb61fac3b585fb03fa065c0df924f1a2a2af45f0474f8d721a42371c26b2399181e3ce860724a646243a791cf197a1d7c3ad85fb03fa1d9467a46078e9e473c3ce8cbd0f32345c32b875f0eb20d841ad8607244a138c28083d50a5e0a0c67a921d1a2609ac25b846915ca1b8c57447fd899a11e23f7c5eb0b811e768a5874f0fde1e743af875b0bf607f42fc83e30ffa202c1bc837d0742120c1cd8d5d07aa138a405c80b0e9e1d6c3af85f907c617ec0fe879d0fde1ff4409880f0ed620fc0cd819704d606fc927886519fe120c42248659aca2af45fe48459882138a405c74f0eb61d7c2fc83e30bf607f43ce87ef06b60d943fe836106a6331c66a848309c60df41ea880f243a20fc61d47fd8bd61704929881123120df42418cc70eca33fa3f7c79d0ebe1d6c2fd81fd0bf20f8c3a7836f2296171432984cd073a0e843f785eb24751fbe66b8d0b04d649341bc479d8f3a1e663af8759084e18923a7c74f0fde01543fe8057084e359c2f58409043e453c4ee812d1ade1e643ffc3a101091e663a787ef0ffa015c2138d670bd61704408875f0eb61e642fc47fd8e9e1fbc3b38d670bd6473c68d805523d2015c1f1839b074248ea3f7c0570fde1d6c3af85f907fa02843fe872d0ece1e723fed1a70c921f823f7c75b0ebe17e41fe91a70c92015c21380a10f3a1cb43f0cc4d003a2fda3cecc45003a2fba3a7c74f06de485c3f0474f8e9e35c23ccd1cf1a360f8c1bc474f80ae138c91283d507360e843a744e380aa1d7c3ad91d509c51d3e02b8055239e346c8f487cf243a0f8c280852f096e0de46ab91ad101d1c4624188a880ab015407380568c2b0a343f1826088c746d440884628c2717ac3f5446389060dec60f84628c1f07a40dc460d842600ec0fb460987ca4602247c2b31005102e404837a87b3307c2ea42758a1e11a2047c50f11390206349805d912a463a02ac05700ba03943ad875f00aa06e42fd836506c209d2030d18504b901763af875b0bf617e42dd85b100ba084c203405d80aa06e40df81bd051a0f6402e875f0eb617ec0fe820d008632f40fd819705961eec67a917b04d6096a02ac05500ba02042dd85b70b6216a40308cdd044230c2030c75b0ebe17e41fa808100aa183c1f187ef00c2193c0d7808f2302338a0d7c5ed0f3a353a047c05701ca1d6c3af85f907ea023c3af875b0bf607f4106925322d24a2466240618eb61d7c2fc805701ca0fd41ec808100aa183c1f1875d06c20d4c15280610c1a184c20581af19fa338c6a082950d722c8a0d7c08100ae1d6c3af85f907c601541ec83f501ca018430786132301023e3ad875f0bf2020402a860f0c2901861b08353054a183c04787fd00c218240d7840ba30235320d7c6b90b82463c373916b112a216c34884b7073a0e842ea81af079e338a1ecc05d0102015c3a783d908160394247440b8c92102c3888d1c891f015c3a783d9250a1924326864b00aa02043af875b0bf617e43f783f5080602842d885a90a6e123c3cc860d0ebe0d941b0873b0e5a33c46a681af0a1e29d410681e08f331d7c2dd85a908662c2a1ecc08100ba015c3cc80e507b11e663af875b0bf6102c3cc43d980ae06e43af875b0bf617e43f7875d07ea0f623a7c75b0ebe17e402e8d1b07ea352404080550c1e0f8c1eb43d9a48216ec2d484330735015602a805701ca0f640dc822386ca0d848ff405580ae0f640de828d03720174040875f0eb617ec0fe85f90eba16dc2d880550816346c1118d1d0e5a202c68f8acf0ca612ac3ff8ab70cbe2a42111cd1b0eb616dc2d880c70c9e1aa468984ab1a3e33d490e874f07aa088c36b8abf08c22ae2405c40b1a361ae468a925919ea299465e440b8c96192468f872d1a39015602b83d9037201743af875b0bf61d743ac805515a2102c68d879984260282205c6570cb61ffc54943d980ba1d6c3af85f900ae1d743ac85b70b620f6402a8ad10816211406386490f32015c3ac85b10b520fd40728537159248fc072875d0eb22b44047836506c2202a422c75d0eb20f64568808f00ba015c1b28361108a3474072880b1ac521163ae875907b22b44047805d00ae0d941b0871101ca1ff4405c5cb03ce29323cccd1b095629a2388ccdd06c20d4c152925719e9102e1ec805d06c20d4c3278711054a337467a92571a390f6602e80810ebe1d743ad85b70b620d841a983d90c96194c32782a50e22337467a8d1d0956346c14a840b153e196455047118eb61d7c2fc805701ca0fd4327864b01020f8c388879919dd1c463cc8cf119d21c44671479983621dee01f82e703f51c462f686b9159646021ecc05d00ae16ec2db85b10b520f649428799243a1c4466e802318611d3e68985b10b52344429b850f04451c463ad875f0bf21fbc2dd85a90ef518d6679801f17f90f6602e808100ae1d7c3ae875b07b212dc26a84cd0e9e2a7c54e8aa10c16))))) (q (q (q (ReplayFast.packedGroup 6 0xc0414449f58a2a1bba4f9c48906f527c60eb85e493af119c3c98842938f0e5c217498b908611924c2d1c308cd25fe00c830b0be208dc1c649758bf617f418589598aca1ca24abc021004e37e24aac44f0c42093432349538c0225462fd894f88aa191a4a6c22f0379252e276893d8b0a0da249bc73d0d5924d625b8103051a03f2499c52f07bd24c6602892f8d3a1712495c6a3180924a627886ce924f02ac267865108e9201e1638806924b47f40ff46ab8b0e0cc4355874892470fd41ee491f89fa0b24088491b84ae02723dac4ef09f603f20b9cb27020d022e3da8857011605ca48cc4fd0da12436117860c9217100c5d74909807607dc19381f8920f18f431449038ab2157c23b4405880a231631e85fc9187076c14e81ba805700ac69d489d80562eda43fc02b16110e7e015839e826700ac099487b805631522dfc02b240d0da601585be851300ac1b4428785120d54143484589760e523f0c647049a1f2610381f68f6700ac0fb81b9037a081c15c83688f63015433147ab88f646ca2e6c5cd14791e7608b89d68f2b46d44464789a4960dea3c3c48723651dc6243826d15dd1da619187388ecf15ec19187ae8ecb09b4030475f851a12dc545475d93c228b408a8b388eb70a140d54759931627f408c89fa88d711ac29c473b85ce07e236dc5070f591a5642d88910baa2cac34a46918032069a31ad1b507a610248de921c8c0f12dc52b921c8b9b2d2408a89ec80df00ec03745bba2d61ef22dbd189033116c628884668b53120c1bd405d80ba015a271d17b04b9136601c815700e50d96396895686c3010429883de86b71b5c5134353808607e217bc04303f5088e01e83f707b907861e2839c836320441bd41af90b61b9a0c9c4bb115103961058011034d0306343873680b3005c1c440578e5a1a4202ac85524a500ae3af875b00aa181c01583a100b203046a080571a9e17ec0f5822309b2064c43f86d91205031e1d08bda80af015c1b685c50c0e030427180c71a9a33f48a58cc500b23504015875d06c20d6c3258d4905061ae41358223228a294a060c05701ca0bdc060875f0eb617ec0fe922507c6452c02c836506c2451c0f085a9081200ac1d08353036246042f781af0b6225ec8c48cdb0eca33ba0d8c02b0742015c07284090b52452c17b914700b20d941b081e1244a0f8c02a83530ebe1d6c2fd81eb0326136430181c32302297c2f782f1063206bc0d8811305b21fc43f988b111861c642c8873886a70d841a98cb7230217bc66b8a81054a32e45228cd28b63015c0728409104616c41e68c4f0a02138a2d8c2f7228e015c072840910460f3428084e3004633ca2d4c2f700b2310c8a38a4a85ef16ec02b80e50c0e16a4219419387421d743ad87c90b9a172453f40e5925600aa02cc02b0742271a015c0c10056039402b405184e20662015c05901820bdc63d8d510c0e35041b5914b244a1dc44bd8cc907c6100c0fe8d65182221142f7850f0b6e0f445f5826310461de48c480510056064a17bc0591ac2181c02c8d410ebe1d6c8a585fb199207f42d887671abe17b452082f68b6301648a58cc9244a1d7c3ad85fb03fa0f8c20485b11046462417b45b18c0e35041e783cd0bde14042718d6485ef066c1358d008183181c06040598b621e1c3038059018e138c02b914b0b8e1d7c3ae875b0eb217ec0fe822305ee342c66b826b0f2a29622d8c7870c0e016406384e300ae0db48a585c706ca0d842e286491ae207a417b40c780ae031c2d885a90a6e1eac29c40a183fa299202cc0550eb61d6402c879d00b21ec422f85c706ca0d848a584e30f1202840f485b108be181c2d48539007e015402b86070b7616a41b28353086608d490e839b03761b6c07a920481431d6c02c87b108be1e242d886070b52138c29c803f06c2452c1ad8283244a015c2e3875d06ca0d4c8a381e1054a028436d83850ed225643f0868b16da29b45708b5f0cbe2d82050c36d1279016602c80a1035f451c31a40598142016439d8d7080b3181c0508d6b035e01642dd85b100ae452c3b8922519ae07f410983e3080e46048e6840904c616dc1cd47b181421ec46ae87b31ae2202e32687728f6702843d8873ba296335c6ba86b90cae171c3ae836506c20d6c1a98d0b050609ac3d98cf30e76078415281c314b51ece3ae875f15ee1d6457d86070b7616a48a38d6b0866182c57347b18b8e1d741b2836106b646846ac87b11aae1ae48a58cc7050633fc1358be903d2071c52947b180aa1d6c3ac879d8c961dc40f5870480b3181c02c80a11a9e1e748d08d3c8f3b117c3c4c6070b7616c42d4922509c6101c29c812985ce1f5a02cc0a10c0e353c6a680550ebe1d743ad836106b60dac2fd85f9242e352435c878700b2044c67e8057229607b41418cc504d62b84094838124091e1e3af875b0bf607ac02a45b78eba1d6c912837f0d090bde40582f681431e742e380550b7616dc02b80a10ee207b490283c50db70e0491242f785ee1ec44fa40a180aa1d7c3ad91d50c0e1b4c4f9914b00ae171c02a836506c21f5c91b8a49027a028436d880b03c2450c8a387b31ad2351434587890f0d202e3af875d0eb6202c3d886d7169e2d4c2e58a6690171d6c4f887870b9629dc36c8a608f0f1d743ad8ba50db22d1a36dc6db0c0e1cb46a68cb10a2a27c430591728143) (ReplayFast.packedGroup 6 0x250a4a0c9410dca256a36dc6db013534f60188bd29a771b0c2ef4d1f845e06e268ec6c30bc10e0e1c183d09a370a54030408b862e022c3fa82d89a2f143c8b24a3f80422f4a1adc35b0dbe1b6451f435b86b6287a68acc9d0a1e325a677c79f24ce33ba689c189072e109c50a85c91a7d1da62bd876893db27b422482450f5e0d240a58901020d27b612289ec9a23091427582b505fa34444f6c16f02da0d24061890113d9344617e85550892091427582b50f5e16840b5926700be051c064431b91da062450f818b06460c6c1578d0115fd342e48080c309d233c2682c5b903120ac415689f9141e19e44034cf38b720d7c0c488c7117a1cdc34386cd0cae19d46794cbd8b7216ac1af83510d3e32f43664d03831223840c583130632284c675cd01055d2c6e158824100620d2458d80c319d50aae0c4818b022a238468082af031e248422482ef0b720d7c0bf81670d9e301466b8a3d0e0e171c32b8d730e2e22e445d8b2110ae1ccc1554d018b7216ac1a886a1197a301267fc5ab06a233f63a6874b19eb193c3844cf38e2e28f2678c033088e33be0858ceb828e026a58dc03104822c6c0854ce98cf2279a673c1890316046c08c86df1349338e0c78189123a09145104cdd8312062c511811713a91e760c4818b0f39336e0c78189123a112421e8a210c3a28624b0c189031606344b0811712dd27b602f8147020d27ae0c7817f031606344e889ed13d6245c4b389e9059e0b4c3a982b5048a112437088870c6d28ee4f581151475335e08a8555147925ce0c4818b031a25cc08a896696d30aa406acb6901a933560c4818b0dca1b642e64a258312062c36b879d8f3a28921fbc5ab0b7a010c219422387ee004c11183df10f60e22669c4bb17112a9e2f682d50a2a26b43968aa691431034905838d07420f8c4508b6a999f2d4c1b4471f8ab21c7a665c39b243a0e8425b8b22999333247c984852109332624184871f11078665681e0998f0b040688cc589ee044265ed2170e9132e616186790da132de24e84a306d132c61fa83de995b0e74226921c98f7193c3854c7387be112c8a94c6f87de0d82635c64b0e3a1c2262ec85b0f713156227864692ff17f44bf8600989f126494b4c4d8b1e1d22624c483165121361b7884c988b09a45d4c19b0d7b1af412f494b8762482a481c44b0ca6240c3298ba9129611da621c48508cd0e2e1b5838a98831e3c3dd4c3d924615fc1ef4c3b8766178a618c2cb237130be10f812c985712148dc4c25845e18a2609c4b701f50d962f58364982306240c680a9054603e2606c5eb231d2ff62dc85b3070e0e2400b84ae82e306240c680ab02e12fde361867e96372c5458d4bef86720cec5f5c17302a92fa60fe819a97c306240c680f897af06c43f14bc380622f0a5ddc0b301621e225dbc0b308c90276228809c975f0afc15b81ba974f0c1c1858600805b1e4440880bd005a0dea5d2c3a90d720dec43685d49743004410e81aa88d7155c2be846a973f144c234466d8bc20b0c3368284972b0adc0d44b6d8bda466a5b3c249049a1782155c24508920aaa216c36d06de1874227842c81d30ad4275810901d202625b2c2b9049206dc0f34b61804630f25afc51308cd2d4e27984ed07392d3e29f853d0afe2cd6264921c9667168c2d784328433086c10b8288842b085410c8288964f120c591c46523860dea58fc3b1073908de185823690db20444364ab386da0e5c55991db0abe0e2a589ca751922191a588c39b243a13bc1e24b0b849a255453a839a826304c43424b09853e06f257bc79310252bbe22d809e95d306ec19682b700552b9e19b858f02f92b960ea8acf857606ea54ccacf044e07ac54c4ae183f207ec104820315a308b41444acf83ae00040d381ed19192b2e0eb82bd03752b260f58c8c9533075c0fb81f922a2069411682b7153129de1058a76958f255410681f6958b08342fe4a7783ee07e44848a76813b092c04e4ac38b021bfc3a44ac1866a0cac17b4abf89f213d41c54ab9866a294a548c01900862a040d581a703f20bfc5484ab78b162ad61988748956704cc2c2838b09da0da2558c019071a0f7c8ed84f30afe155c2268368955f02a47fc4aa194be1f3c1cd921d073f15f41cf4a9f81461f1254ec3e506f12a0e10686008b1316248ec4a778022082c0728a77150606aa54cc2ff05112a5e2878b92952b143c2334a93843e07da546c1f903ee069c0d58a8105fe2a32081c10301712a0e17f8a8295230d4c0fb8a8d864e2a0e124828882a3159c0a84a8183560afc0d34a7f88ce1e545944a7b87520de253bc20b0022039415f81aa94eb11643234a6d8abe0da2534c4d501f9299e1048357069607d40fc80010356069c11a830b03ae254a52fc04307b9296e22584328d6b1abc35a84f10da1295e2c5874a94a7162c8f24a4f858a03e2526c3a306f50c060fd830103ed292e11382550371292611781f6873f13bc1cf4a4588260f4a519c92f23c528c61088a2785ba07e2502c559080d04be0dc8a0503f501c610987d700e201bc181812f001e058a504c3f307620da2503c04305ee06e4502c1f7064a0ae44fd4a0183f627ec0fb49fd8b1a02dc219844d01ee0e72420c22f140227f4194884103ee06f40dc829b13f527f61178a01129a07ec19789fc940316342c7862c93fb00fc0be49fb849e)) (q (ReplayFast.packedGroup 6 0x5bc43342f58cae05240c7893f031a25f42dc835f06b2017c2e6855501e60d0c120824514c22d1440f85f50d2a2ce432d84eb00922b6c0ce828b015e2faa079c05f0b9a15540c7893f0312287c2d585bd029a2d142fa8b390886012407985071062025c1f4807900f60f1c5528b3b02ab188421940f3831e24fc02f85cd029a2d142fa8b39009205240c6897d06be0d643d680f30f3602bc1428ada829b15543a98149031e24fc0c6897d0312287c476808b0b720d7c0bf818b1a22112434a86d10636171c42e8885110e2c8406186e114560aa45308503100e340459782af09d215ec428405f8292063c49f818d12fa17cc2fb8b45167201242a9805f0f5a0554057814d01622b6a0a6c35f06b20a1202fc18f127e112412285ab0b7a141c4188b2100be0fa431b8413078e180c2198b3a8293022c19f834105f2053417a814905fa2a1c56d8b490be62d144f4818f127e11240c6897d0b72026c3ba80c309ca13ac4428b430d2a18ec2e38cb893d3063c49f818d005225f24e1c71b0886123a0f8c245089207c2424c18b031e245c4e8808b047e09144d985f3128920be2f88a249007110c0248803105e0fa204ac1890316022c63587e70e26045c46f8949055e15bc3a8818f123a152c4b0865702fe063433a867701ba286c50584e501660ab404a471381161f9c4b08c6b0cae063c0c4817f031606344698913132625242b882af0ea21c4c33a867701ba273c4dd854509ca0ab405a809598fa14542898c65091a250c42491f718061e7c401809502151c4e0c4818b13260c8c2b8818f122625842dc835f0f3a28942a48713116222e445f8b210e6e1ce434386030d9e171c42e89d30bb2270c4d447e798d6195c04585b906be063c0c4818b031a046408d890f119e25744a482af0dca15bc18c87e7134a0bc438a88b1117222fc59087370e721a1c30186cf0b8e21744d085d9138626223f3c189031a062c4ae86750cee03744cd898f016a31f2139c1890316022c63588db12920abc4cf831712e6195c0bf82cf19aa0b5433a867713ce26fc15680b524221f9c13949458312062c4f48115147100de0c4818b011616ac1a88749055e16e41af86cf12e6063c31e85d90bae28ec4c08031006e251251dc189031626ac08a89f894231ea45084a2b80620ac404d814d0dc128462dc835f0d9e063c49f818d12fa18f42ec8a61138700c44c0cbfb17ea1cb45f649498b560d446a2469581161a545a345cd811606240c585cc91eb16e41af83590b6602bc05980b1050a12bc56c486586c60d4411a81f4907708340fa4771822a26fa34ac189031628ea281c08b0312062c57f8a11022e270a1fbc189031a000c07d408b8312062c09e808b0fae301a14cc3e3113d022e0c4818b027a0a646358cab0b720d7c1ac85bd0b660d8c1a8818d008a0fdc4a4808b080e0dac52986530c9e322c64e8caf0d9a140c34a87712416000c00b80f918a20a3454547718b7206240c585b3031a11ec1c284af08ca028c42180f901b21f945cb46958b7a16cc203838110561a540c5818d10761194243929b18a11a561d086948a07322c2de85b3080e32ac1af818906b2063425b84bb192603ec5ad839d0146327c4158c51050a1ae43b8408b8312062c09e8949192e0fdc14c8c6b195616e41af83590b660d8c1a8818d11ea1714329864f193a32bc0458bfd0a06219425b80fb0006028c257838c90cb0e84232883b0d2b1a5464f83b3147e324a34ac6b90d29140e23d8487252e3142045c35f0b720a646358189031604f44a48c9711ea171432786cd06a20d641b18653193a32ac3698bb9031e05fc2d9818d191e12ac1f28865166e2dd44a389df145626045bb82ef0ae2140c275808a91eb32ac2dc85b306d60dc464784ab07ca219447a494992922a2602183de92930a641a8894894a71c24581870a92931f3c17b83530bee250638487070c9e294a432c35f06b20d8c1a8847b0906122464e8c510ca62ec2378c5f90de218923fbc63d0b8a350437885f887ef06240c5813d07ed183e3fb88bc853306240c5813d0532219464342998312062c09e8cb30532087c17b81f5192e07f410685ef1576320214cc5ab06a20a643a4835f06c625041178d4103ea083430749418312062c09e8c21194a25040c4818b027a0a6465786e31965250620484130f9e325a432c189031604f40118c208dc717ac43242998312062c09e86e3053208bc1fbcc210046321a14cc189031604f42d58351194a1d2c4a0894907ee07e41068299192e0dbc6588189031604f46478c810b720d7c1ac85b306c60d443d485c51956194464e84ab19160a0c241826b15d50a660c4818b027a32942d583510e9625044a48409196617ac371821f07a620948b588210c360a6430c49498312062c09e87d7180e32cc3e78c971292104c6104949831e062c4a48b831676278c36c804700922e0454485f716e525060c4818b027a30840c4818b027a32cc5be85ab06a21d2c3eb8c07031e0d642d987a90e522f4c4a04d498ca2133c23c46e38312062c09e8cb303f600243d48cab03ea083464082f7192e17bc0fe86e3191535163d487489a8318f43134d3f980e2f4e0438bd29a2b091431b4b7d86be0d641b1835106de0dc468a4873848a1124439495b89d62df234bc72d0d2d250e01e83fd07bd25064a086df0dae) (q (ReplayFast.packedGroup 6 0x236c04585b902fe167c2cc8443089210f43ae894513c617d42f885cd136a052438c88bd0dc20ac415482b51356271434a85d91465052604585ab0312062c1a886d30db2017e157861d0e9500de045818900be25cc08a8149029e00dc19d82d31a061a54275816f0b9a335c07188b7162a0424045805f022a06240c7892112e605240a7803706760b4c0b78cd70b9a038c45d8d0b145222e4590831514060c4c509803113f22d942e385db10ba25120b7c08b00be25cc08a8149029e00dc681869509d606240c58319055e0c5450183131426063c49082ef0b5605fc2de816f128a11240b987590bee28b40248553044a2214061883310ae025c1f48411078e28bc3118432844b063c0c48921089223842d583511a2a080630180f282e7112402381ff0fa647f4061887d013618ec01885c716ca27e20b7c18911c216ac1a8831a829f063c0c4808b00be0454490818b0eae1d4c4a28a3d0be217cc516807500922ed20a4c18f0312022c02f8115124216ac0c58351047e08e41228759140625142f981490c3e33f20a4c18f0312022c02f8115124209144a2818b047e1d642fa8a2d009217cc2e6870706b61f5c60d40378312022c02f811511c20bbc4b9817f03160d642d980370b26165c26f84e509d613a451b8a350d2a28a465e8d05055e1b8467986d319aa19d439440378312022c02f811511c225cc0c5814905520ad41568a130d2a283c68082af029a173466b870719aa038c45d88b1117e053c2b98a370d4600dc1558944829f063c0c4808b00be0454490817f10ae112439b89450d0e00da0a6c5b906b216cc0b3867718f61ca20a4c18f0312022c02f811512420bbc4b985b902fe062c2de81750dc248441a487d110622c8445e8b251a1628a40a48b1b029a053c3d78cd70aa6153c3ae8a350be20dfc4a283c50b8e07c20a7c08b00be04540c489f91452063c49082ef0b7a0d8c2c8814f0c6e25142ed864702de173438c835b0c3a187c3378a2e82df063c0c4808b00be045449082ef12e6062c2f985f10eb228b4023820101da2eec1f5414f8312022c02f811511c216ac0c585bd06a2180c20b8a2f086a0e5c51b8573055e1d2c3a6864f16061c220a6c17f00be0bbc90881490dc222f40ba8b210a0e063c0c4808b022a24842d5818b06a2053c04b8591008e01243ac875d0bee17d42e689450e323454369835b0c061d2a0a4c18f0312022c02f811512420bbc0c5844308921d744a285f50eb2011c492405f81160d7c0c7818902fe062c2de836306a206344768a1f12fa24fc0a4814d02de05cc34a875509d6017c6358949055e0c8c2bd89ed168a0bd42e386470c060d1459d8955154a1ea411c807902ea2da43ec8503044a06b4152434582fe022c0c48a1f031e24fc0c6897d02e61a543aa84eb02de05240c5805f11da31ac4a482af064627b45a2857b029a10f403d814f047e2a1c2f985cd0aaa215c45d871a829f05d43d78507029e025a02fc18d12fa05cc34a84eb0eaa05bc0a4818f127e062450f88ed011605fc0c583590b66017c5a28d1113da2d241918729067f2c0c157405f8312287c476808b0b56062c1a8805f06460c7c1578aa50637187c079c74b23ce1d3202fc18d12fa05cc34a84eb0eaa05bc0a68149031e24fc0bf818b0b7a0d8c17a85c70c8e017c37080f3117a2a1c0238c1500ea17c42e685550e35017e0c6897d02e61a542758755029a05240c7893f0312287c045817f031608fc11c8a87154a017c2fa861f0b9a2ce415785550e36110c2bd848e85eb1d5423686c1169222942f986e1047e2a1a0b9c16f029a05240c7893f031a25f404585b906be05fc18d8173177e1b442e381f1168a207c530803117e105ce045831b02de05340a4818f127e06344be8189143e23b40bf818b18d62524157875102e62d1412289ed0dc2165c27288bd16861c6c33a8b4882e706240c5808b11da31ac4a48a11055d05be0a68149031e24fc0c6897d0312287c476808b02fe062c1a282a9056a0ab4281869515b63404157857b02de19dc33c85cd1686155427280b30e3617a445d80470092215c543875d089217d45a2416f831a25f415a86950552140c47685b9126105360c6897d11da16e432b814d05520ad428189310d2905361ac85b30cae05345a48729031a25f447685b902de02bc0598b43233e12ba0b7c18f127e0bd4543823f029206344be808b02fe05bc2ce859709d603b434a876f06360d220b7c3590b66195c0a68b490e52063c49f82f5150e06344be88ed011616e40c4818b09ba2cbc0b785530a9e1d745a1837f233e12aa0b7c18f127e06344be82f5150e05cc076414d831e24fc17a8a87008e08fc0c6897d0aaa053434a84eb056a05bc0578bef10b105be0a686950cb22d0c32d8adb031a25f415a816f031e24fc17a8a87008e08fc32b8149011616e41af83590b660a2c25a819106fe08045978d0b0fa5053632b818f127e0bd4543823f029a2d143a98149031a25f404585b906be05fc368831b103e175c5308b2f0562342c1a4416f8cae063c49f82f5150e08fc0a68b45008e06344be85b906be062c59c807502de1a5440f8bc314c105be0c7893f08860bd45438047047e195c0a4818d12fa062450f808b0b720d7c1ac85b30cb6196427582b515b62d0c0b780af051612d40c8837323e505be2aa875310b2) (ReplayFast.packedGroup 6 0x288c0748095100e1b4440f8a150b8e02345108ce309d21d5c42e88851a16215c154856f19d6140a04ac0e9006e022c03c81170312046451188df0a96062c2de83630cae31ac4a48095055e1e742b78a2505fa1c6c45888bf020a0cf467187390bb2180c32341058cae01e404580370232045c0c48a23012a1e7417e854b0e3622e459088b1117e062c63588df12920abc512856f01d2063c48e85b906be041419d87370d0e1b3c2e385d9011a18ec51041058cae01e404580370232045c0c48a23012a1e7417e854b0e3622f445d818b18d6237c4a482af0ea203a40bf86e1020a0c7428141058312237c0c6896f031e24742dc8d0b142a177451940e9806e022c03c81170312046451188df031a25bc0c7891d031627dc01880e918d6252404a82af144a2fea074c08b006e01e408c818d0312045c51188df0b720d7c36685c50d3a1a6c07f408d8892111c51085d7142901e601b808b0b720d7c0c7818b01d21c4c04686d100f205244b08913020a0534224844713a6175c4e4414d831e062c48989a9006209040a68098820b063c0c58913135200c412082b10312264c1af85b90da2171c0bf835900f605ac4e6814f13a61d5c42e81f1110a221c48087cd020a0744057819104de0a2c4dd414f8b5616f42eb863d010a10d20a6c18f0316244c4d4803104820ac40c489930ae20d7c2dc86d10b8e05fc2d987850186499c58a881b110a18ec4e985d713922ecc27483ad0b42042c1b98545015e12d44e7414986be16e401b87130da2171c045818f0312062c1ac818d0236243c4ae89890562090401881491342175c31e899517da2fc42748447029a1f2c0e881cf0322053c04c8785162a042c05782710516263a0a7c1ad0312062c1b18351044208d44c6414d8316063c0c4890f088e06344ae84e90b5616f406187f901320eac1c78415086a26620a4c189031a062c0458037023625740c7890f00620904158844910ba221444380c30f9a026401181ce80f3022c01b80e906be16e438986d10b8e01e44038149031e06240c589611226264c4e989c9048a112442e8033110a030c03b809882930d7c2dc80370e261b442e3808b031e06240c5818d0236243c4ae89a1132a0914224885d09d200cc44280c30ff2026401283aa81d306240c58cdd0236268a046c0370b720d7c38986cc80f300dc2dc835f031601e44ea8713103d01e601b808b0b720d7c0c4818b0236268c3f3881e806f022c2dc835f031e062c01b88db13a2245c03c8241048a26ac4a2808d0d2a207c2ec87a90d9d023601b80790116062c4e8818f122e09144a2808d068606344b384eb021200dc03c88490b9a062c0c78917047e26cc04589d1048a25142fa89e10aa2110c1a083470312267c0bf8797162a0acc42787190af205244f140d582da1114084408d8316063c48b8241135608fc4d9818d12ce0d7c1b18033012602344ed85db03d208745ff40c189d60ad45de409796061d2a03cc18b031e00dc48b8189133e01dc03c818b006e27440458189133e0c5c0c6896711b605fc1ac85b3012e1b4c167872912920abc3a8857b04e6035204bc18b006e06344b3818f122e00a403c814f031600dc4e88189133e0c5c0c789170b720d7c0bf80990186030407486950d9a025c0b38c6b137e2f04175834881d3062c0c78037122e053c0c680e912cd03060c5818f006e245c0a78099018606344b380c101d21a52060c079031600dc4e88189133e0c5c46d817f012e03041a482eb137e05cc0a640c1831600dc46d808b03121d4419f8bc0812f06340c5803712ce236c15482ad138a26fc680814c80f3053c0c5803713a2022c0c4899f062e063c48b816f0b22089404b82af00f20aac04c878102ea22fc06042ab831a062c4b3818f0052245a0bac16f044a062c01b89d10b9a0bc43a98189133e0c5c0c689670b720d7c0bf878301860acc1a48715056a195c366869480f3025c38381890316022c157816f044a00dc0c7891702ea01e43eb8c1b010e260203cc037031606244cf818f122e01ec4f180791372022c04b82af02de08940a789d10c0618843b48799128905d60c580370312267c0458097055e05bc112859113a217341788753062e06344b388db02fe1a1c39b88c70dc20aa415a89c5125e1a5204bc18b031200dc4cf818f122e025c4f1817500f226e43118cfe82eb00dc0c585cd02de06242c889d105e21d4c4cf8317031a259c46d817f16d2271468080d58d2a0ad406a4097831600dc2e6816f0a9a279c0c4808b0aa21d742c889d105e21d4c0a7899f062e06344b3818f122e236c0bf807b16d227146808695056a05d428388370132025c019804513b620ac42583c7071e1062112c5cd0312062c01b899f031e245c4e888db011616ac1a886d30db21c3c0a482af13c61d2403d87a9188d05be0c5803713a217341788753029e06244cf8317031a259c0c7891711b6022c0bf816f0db20abc0a489e300f615e45b4895b138a340434a41498da616ac1a881890316022c2e6803713a21b6415787490e96180c46d814913d605ce34c85c482df062c01b89d105e21d4c0a78189133e0c5c0c6896711b6022c2dc835f02fe1c6445888bb117a22fc37082a9056a0ab44e28695137e3404157857b0e6e215c34384e519d21b320a7c18b006e27440c4899f062e06344b3818f122e)))) (q (q (ReplayFast.packedGroup 6 0x1c6402f89a4812b062c0c78189121e05fc04a85a1088611244cb85f5134102560c4818b0135023603c808b006e00c408c8189031a062c08d895d056a063c487875502fe02543ac808d013715242a389a50bee265a046c08b0316062401b8031023605fc03c87550232063c487818d12ba0ad404a875900fa0abc27588cf0b560d4404689a5013317cc4d08873012f180c04b409585da08fc370408d80f2022c01b8031023206240c6818b0236257415a84eb031e243c3aa817f05e21c6437088bb048a08fc42b89a10eb2110c2fa899680fb01e40458037006204640c4818d0316046c4ae82b509d6063c487875502fe1b942b7831900fa26942a482f10e3222ec45e88570dc2110c224823f132e26842fa875880fb00c418c80370ade1b9403c808b023206240c6818b0236257415a818f121e1d542dc817f0b7a01f42a38545132e266c2f885f713421d6412282ed03e21b842e385c9118e265439c873706fe182c34483bb13320e5c4ce407d811600dc01881190236017c2b78079031206340c5895d056a13ac3aa817f0b421e7c0c4818d031625740c7890f0052042202fc18b031e062448784430892265c2f889a0806300dc0c4818b011600c4635805f022e237c4a482af0ade063c48e854b00f22584275875502fe01f440185150a2249246ad407d806e022c02f81170312062c0188c6b11be2524157856f031e24742a5807912c20ad42758755142e01f404685f50eb20be402391f90162282c3f485c50ce6286a046c189031e24740bf8a2119c6112404a407d8312063c014891c80bf022c01b8961031e062c48980290312062c045803118d6234c4a482af006e264c2b8818f1226195c03c8961056a13ac3aa817f00be01f44e9808d068208fc4d785f50be6272c4e1879c811b062c0bf8961031e244c0c489930ae201f44e983230192110c046882f139501f612284490191017e0c4818b1326022c0188c6b11a625241578323006e063c489896100f21d540bf85490a8e15140a4879d1396273c4e985f70cf609144d789bb05e60302018c037011601f408b89610136022c01b805f00fa045c0c58547139615144e7818f122600c44e9807912c201dc04c409b8316063c01489128133063c0c589130892091415a84eb0b7216cc04c878501862c54442810b10ba02bc2e484b506fe272202fc18f031600dc045807d022e244c01889d3089209142b8807912c20ad4275875502fe1684933802901aa0262018c18f031600dc045807d022e244c2b8807912c20ad427587550b5606240bf8351029200c44d4805f0b42214442b92670f3e20c445d8105135e08fc04d89cb0be203cc3ce89b50da61b5c3d782af063e1d2c30f89b6820b05240c7818b1226258415a84eb06be0d641b185f30f3a122c4dd819d051602bc085803303d2176c4e4409b831e062c48985b90b7a08fc025809b07d600cc1b989c90bb60f12079c149031617d42f889b50e321e7202fc037011601f408b818b006226a40c7891300f2258415a87550312110c21e8447139627344e485f50bb626bc082823f055e0c8c0a6808c8063022c01b81170292063c0c589130ae201e44b082b509d61d542d5818902fe0d440798443087a272c4e685f10f3a00c436986d700bd00c608b818b031e244c0bf89610ae205240798443139617c43ce85f5136a00c438c88b7162a04220a4c18b0a92151c3ce85f1139503ce0188241019303542d09267013102360c7818b122605fc2cc8443139617d42f889b50f3a1b8445e871880fb01e4045803712c20ad427585b9031e06240c585b3123a264c2a5807d13ee00c404682af019205342218449142e28842fa85f10eb21c1c17c804718361fa48fc840314ba286a046c18900fa27dc0c7891d00f200dc04585ab06a20234221844919b6285c510874d0e9617c467a408d92c206240c7891d006209040c589930a96237c15a84eb0eaa05fc1ac85b319de22f42d0850d011903a62e5885c80fb062446f818f123a022c0c585bd06c601f4671823f04721d644ff85f5142e110c06480e90c3e191a03ec0370312062c4c9854b031e247403c808b12c20ad4275875502fe01f4157856f02922854079814d0192110c224843d142e288450c85f50be225543ac879d13fe0be438c832122bd032604580370312062c157814d0ade264c2a5807912c213ac3aa817f06b216cc42b88bb01c61e74394870b0ca623d4064414d86b216cc3698729144903ce0c4818f123a05fc2e385db01e505260198447012b33bc2d0407d806e06240c589930a96237c0c7891d00f2022c4b082b509d61d540bf809500fa171c07480f38f6e2882074c5ab06a218f4079407d8312237c0c58993031e24742dc817f0b7a0d8c0748a210c8e04143018cdb0c3e286440085a113fe20d4933879f00fa1074678838f029103a62d5817f06a2080443940958312237c045803712c201e42d583510b2a142c2b6856b1432287404a8105144203a40c4818b1326063c48e82b50b7216f43018d131a2a2214685814987862852082c5bd06c618743234095831215ac50e859511be16ac1a885c7012a18ec510863d01d31d3435285c4812b0624286818b1326152c46f83590b6621f4159808d81c61e74581872880f300dc04585b906be063c0c4817f0316063403c81170a96046448e896f11be) (q (ReplayFast.packedGroup 6 0x26f2420c16106060c3618681f8906f02a47b84835890e465a418c483149920be0128eb8863f1214281850710260c7c621481f804a3b6240dc22f0115201e09087a50fc5172e244826d0b95200e3b587f88ffb14d48a947f984d206623f4c2690ea91f9e35b85d48a071dac28147d984d214323eac7e30f7a31123e9c1bd057206e23e6c0a91ee51f2e05180a91edd1ede0518f928f5b028c0548f808f3f02a47f2479d81523fba3cdc0a301523dfa3ccc0a9202d1d563b587e50ea91e5e0548ff08f2b06e40de829b03d11e1683a81c520c11e0e0518f908f0300843bac0a31b7d1dc624284830ed3028c7d9454d890615323b3c0211b451d760108d9a8eb30a8c0dd4755800e2ea239dcc4101791ce61d289f28e6f2bdc1be47158386071c6fd471389124952122c003000e09c4122470f890612147e0470b87c6305a372c57f23b91b86408916b11560de236bc811236a1b46611837a8d83137477546bf838607046d14315807a0c541b4841f07b9179e1e0809f076a179a352d15307ba15f42ac853a8d47109418a469d80d62c34039469b85060c2406d457387fa15cc8f8469587521a5234cc80901811a560e387888d13062c0c7806a8cf7051408f4675859619d40cd467987ba15fc29d4677837e06622b9c57f121a15cc2d7843484830c1c17f835283030604120467583fa0d4a062c0c500e519ce27d83c48cdf00846d0465b866a1aba32cc22d03790fc61928288862b0fc418a463b884a2cd2157c28b055d168619285a08c6f18dc31d898f0232283a31dc11b0ee118de4dd8adb022e282a316c76b043e2aa40cc45f58df20c1439445f1821a03bc0dd85e9837a09240f445cf911e2ca22e6d15318e624f22e5cbd704bd172614d8a4f0375168619381bc8b3f168c2d284b48b3b1cf4381459990260dea115c641045618a22cbcedd1dc6103476d4595884618fc3144593831a062c06c45418a823b341348f20876f13041db839c841f00ec10745918332138e27187ba8af70cd43a54579828a01ca180c22f060115ce2bf890d00e2114421a457197ae460a2b7c1fd05960d4a2b5c76b0fca142a2aac22f025d153e135850a8a9b26141bd454b874a0e8c6d14545a312455c42a819906f6173c332454184d609c475f453f959a199a297c51107a114363de87e30a1706640df915504b9141e41c88432312140e3f28c4489d3009c22244e589820e721f5c3eb0739137e1358f3e89bb007c6ca44d9876e12ce263839c89631ef40cc431f8a020c7a247c5570abe0f7a245c01f1b4111b62888c4288bb070c7a34449884e4872223c26b1a55111600f8d9c8887087c306442d83fa2a4a20ec0211b2d0d262e0881107d60d2220cc52f1266240c8a944179e1e104600f8da687f70e8420543eb896e22a21d6d1890fb6460a1adc40904750d268ca837a868f12cc2d684b0868b2e441e8434388f6249a1a0c0a7027d0cfe28791b2867b0e8c205433b8a1e17bc8d943398596461a191d18922f62ea2190c4b7051a1adc358431fa3a60f7a18ec6df0ccd0c6e0fe8a8e841f083c513431785aa144c8d2431587f60da217ec53b00610bd613582ce85e7028c75d42d38f2a1992167c2d50a2646e2164c42705630e6c90e83dd073e454a157cec709123d52156c5a50a750aae1ee915307c614048e3428b890612147664273a3664954137c50107c60f7a122c0bf244e05140fe8072840b081411481f684831d443b342398bda228202ec5eb00b9088e01e822280e300ec0384225875e2822097c12f0379088655883dc812b112c04a420185722e520f8c3f51879079650381bc83c7089c56941a18ea6068201bc4eb006d074600b84a92415073e0f2835d03c506de0128b6082ff003c26c417581561ff20b9c189108105be327893682cf08bc31640e38aaa038a0a7c58b0859053619b8c4c829313e4403410b85922462082c36b157d03ce278892a81d3117448d40d5807e1cea064c32b1585030e27d8c3280c7158c03140c187520dea058c1bb037a07540e98ad08137069c00081f8813318f42f04097845e3d8a04ac44d071102362a085a30a7d022e15181bc80fb156c3944079860a1bdc394405f9e763d6c2068f46806f0ad435f40318b5606240c58351011600dc0188119023601f4157808d00be16442ca856d133201e44d282f10e3222e45908cfd0316063c0c4890f0c06187468a89a080f306240c5808b00fa0abc01b8031023604644678b0306b216cc03c408d8312062c08c811b119e0d642d986d319ce01e64a4872880bf06240c5808b00fa0abc03c8037006204640c6811b12ba13ac0c7890f0eaa16ac0bf8351011a0ce418a898d012e017c4d287191176215c224843d1342266430f89410e95017e03c8755011600dc0188119023606240c6818b12ba13ac046833900fa0abc1898991062a263404b809b0faa0cf40c7890f119e16ac0bf835100be21445908095132e02c404c87588163012c0ff409580be06240c585f10bee02544d040978312062c46783590b6615242a289a513362c0c25e8728812b062c0c78189121e03a431b89890c0606dc432408d8312062c045807d055e01e401b80310232063408d895d09d6063c48788cf0eaa16ac1a8808d110e02543ac82ed047e026c2cc85490a8e26944cb85f11342025c31b409b917a06240bf818b0b42) (ReplayFast.packedGroup 6 0x2d9413689bb06f61e4c3f2880f017e097c41f8119188530be0118ed0984702a46118a5d136a30a6242826d13760dec3f2880f04be20fc4318c430dbe34b2611c0a91837008c7744a8d8006001c1068a8c982f17bc28787be980700747024bff9f4a3e842a6c5130a992ff600e8ed485fb0d442d9835905d20bf25f7c369025e0fe4113822d15120a242ad8bed842218024dfc0a3015226fa5e1c20d03552ec61fc851f1511282e5eb800b17da2f0c051823b010a0e842e28649119e437c4708a0b21b9233e2048bef084e233c5d889bb090a1e4c1bd880f107e310c5af850121c6250c13691971d352ec67d285eb15ed233e4678bb11f412fbe5f78bfb090a0dec407883f18862d7c28890d897f73e942f78f9a97df2fbc242899521b243545fac26d059d2fbe7d28f9b1f42144c1e991d70b612f0e5f6811317852fb600580070b8a19240548bc31fc6219441b9007137609b43f2825f059608340fc4beb92ea06aa5c9c40917252f5e00591e697a713d4256473b8e7606625e1c0a3137d10b62168196978312145a34bbfa166008c78f4bbd803a38325ddc0231e312ee6242846702a7054c1be456f8ed61f940cd856f04bd138e27187f8976b15ac3f54bb39f66029480c4bb189062d1a510c0ab14412ea60518ec6972f028c7eb864b1fa52e5605580a31fa9293e0518ed0917b22f43258a4e8d4b001c3524ac3958627225c8c18d031603745c1c0a918a12e06158812f16fb10246174b778152028c7c24b7580462d0a5b9c0a31fbd2da60518ecc96cb008c7b54b6181463e924e6c0a31f4124ce1cd921d074212dc4e646ad92661ab25a4c0a31f692d1e0038272968b028c7ed4b4381463b3a59dc0a31f952ce60518fa2966f02a480d4b358152028c7c14b2f9f62029480b4b2b88fe11f43d74b2581463e1a4ffc51313fd2c860518f94963702a47fa41538a02054a58ad18f112a1a5a586cc2914ee398a581c01d1bfd2bfe00e8db095ef028c7cf4ae984122c1256dcadb003a272a56dc0a31b792b66054900295a702a4802466d944e075c1ac866d03512b4605480a31b592b36054903c9587001c0518c650aaa3f1a55fc35106b22aee1748030956302a47fb4a538c92294a554d16b13192a9616a8260952712146654a878152407253cc0a31f6d29860518ebe94bb028c01180a91d71294e3618680949f028c7e64a4d9f6e029480e4a3f8c9e43fa352c6a5243928f636186ac947702a47694a39814631a251bc51507a128d677a8a2f803a379a516c0a9209528ae6fd8a29803a3c22513cc8d03ae06a457481a6944b114c5884a23975e00aa498c6b10d5a24c490e4a2181463f4250fc703143b0cac3a64a1b94ee082c3444a198152374250bc0a9209128560118f5294271a0c33e82c3125126fe4df808b047628462c691d8941f03d44a64a0b85aa172a504c2d52339281e38682630d05280e28a89ff85aa27622ccc47b0b3127e676189f7803a36da4f6c0a301563efa4f5c7d50a0e1e4462191970a2215e475349e984da423a4f3c7db10aa2ca24f1ce2f003a3cfa4f0c01d1c15276e01190ac92033c7c3b7c01d1c1d054e1f18a8882130cd43118a5681271fd43f889010ede1e2c08481530126011404e893893ab02a40559044814308bc4a681f7051a02824e9c485199610244ca45798006001c3eb82130596097c3f18791102202fc2bc837c86ef0ddc23249d19c7600747a549cf803a1dd24dfc2a309aa26fc04249cd88d2470c1bc49cb81463b2a4e4c0a31f35271600e8dea9387001c67282c921b526fe0dd80c301fd26ee24289449373008c76949b785fe0a124dac0231dc926ce13884890e6f0f9439b49af8ed61f942a749ab8912465a4d4c5ed0fd526960e387f8934709045d782808af30f8c2bc49a18dc21702443c269110d267e772801d1bad265e28885ed132d201e4038260933b24fc3ec49998bda104c8b94997931a46d46339172932b14441e991d71885264e2f683ea932313444c7c42b243926362f685c0931314d41ef4985890625144c0c26b0ea925f628991b292e709c48cb496f831a0d640c5835f050603721bbc4b70a020e741ef83a107c60dda449ca79096e0e7490e83a10812224a44bd1b5112d1a8e8a986a307bd256e0118ecc9293098c03049459086204c368493f890a1b5a1f5c48507d6233a49ec007102246d4137c37d04de119a1f5c3a107d524de386868492671ac4498c33114ad24be05590e688db203c41f846c8f9b028c3e6492b890e119a492c0a9202124860549014923b40440528faa923702ac0548fec923302ac840491785c607ea489c0a91fe5243e0548fe691eb02a47f548878fd601843b5888691db02ac0518fba91c302ac0518f9c91a702ac469480390061faa41bc0a3106d237e055902091a7028c7e748cf890a102a43ec87d015a02947e748c7815602a482148bf815602a481d40b98306061405c48858146221245ec0a31f9122de28885c122e646d4458c39310ed229605188a49157028c0558f8e8a1b46d4286460f8c1e0b6242cc113015a2162452c0a91ef116c624185b08e6f1cdc8cb48a181463e32443cb2b0ff122160558fc490fb3df4053904290e702ac42c486784da26f2432c0a920012176054904690b3028c0548f7a90af1e348cb484f81524062425d19704be1e343ed4849828e))) (q (ReplayFast.packedGroup 6 0x46243808199151206fc1f181bb06f20e841ce80f30bc91e2e4d78899111e21bc1358a2111a61ae4331870d0f161eec8bd825d051a06ec0df85d30baa18141d08c190e9d1e2e0cc819b037e07f43c581b890e724cc442887310b2001c37387eb104226bc5cb86d305aa27645c08501157d24ce43985ed0fd626bc5018b968f87001c51c85548af3336c34440898af230cc04447c1815240fa078c0af090a0dcc32b826d161e0d1c14387e315aa1e448da80f1017e310c08b8a0c811315e40448c7d02321f0c14a800b13761f948c88b0f00461f0416a8eff242e3bea3e1c0231df91f060118a3a885b001c2169191059607e40fd81fd043e06d60cb87c1036910b63ee87db0f86462421681b4914b0ae41524837866e1d322bcc5790112229452e8837130a008c4cb89ff139624cc0518ec4906f20dc4c289978046002c5b49217149d260e2f785ca914b022408c8b74906f17bc6364579811231f42bc460788120f322bcc02305e502263038c330c0e022463e8ce7015215e23fac5110bda46ca2bcc485001615e4834921720d60b542898b5f107a20e43d09157237e3a1410987d712120ba439287f1a3a618022bcc48504da26ec2bc8793232e3a12303c08918fa046430347518d0619fc2478bd28c0f2c9441b8b39130a2734674860715ee27fc5b04607906e180c4998ac301462fec636416b81463af204ec6310c661cc439787ae811331f408c816b090a2674044809d0c0e0b542898b5f107a210c55187e504c20a344a6875105521e6e2f589c08f172c2c2fd4751933a02448524607933a154e77f8377803a37c204ec089133a31f40038ab1015232042aa8797012317ac1f54089815e31f408c837300161b4c2e2864b068e022404880af050e26742428a9313761e4c3f2809d132e05b41bb888d0aa609b45878665051a1a2c0de8ab915e5154e4ce8efb003a30a20b6cceb04da15e48cb8e88813b2674003816d013a3194154c9c51df105b65498409133a12142888c43107a20e43b19157079a0dec1f283a1073a283c8518e8d04da15e204ed09719861552048c99d1dfa00746f74089815e0a1c4ce84851636244c51d826d152626ec2bc87930fca02e405e80bf161e097c15482ef051a0a4c0de894d05b22ae404e87970fea1fc4579893910661d4434783eb0f1629ac2f680890122154c1f4416b98fa0464303816b02da028c3cd89ff1da200746e1479b823231f4303879b0226338c4528ada82db1e6c671800b0b8a192c05189cf1d9905ae08c8c7d0c0e044c3cd8ce3114a001c5a18b7319d2028c7ee8c7718f231d47f0812f05aa144c2f58983043e26641468b3b03761a94204841f084a2e0c5a2914f0fd646cc3d089dd0ad611fc23e81210c320994133816b02da18c431987ae9707001c097822d044e076c5f782890d8e2d4c1208b778e4a1a12452c0070aaa08bc18080a306a207ec6388ce905d11e6e63e80a31739181e0038b350f96338c3d68ce916ee2e0c3cd85eb229e1fac2e089dd0eaa46d41318607114a24f45c0847b17212e0e003855501462e0a675d09d19d2426258ac5eb162933a6005921686ef12140038811236a0ddc6214ce781523f8a499c007084e454c1ee850107c624ca671c483135e251250fc71d143e31aa65cc48507ba454c1f185011971337638e868299b702a4051800b151a08343ad835106b20d4c90b82e899af31dc5464cd595d21fec1444cbd89062e92344c00b0b8a0dcc001800719362a3410680a50d1132e68e28c42919f1f944674abb8146326a344c5b30b7a16ac34481f9080e2aec659c6f70c01326e1b9800b0006001c546820d19361d6a652c0a91ffd327e0549008993b2734546820d10be315a64dc5c50b6616f40d58689080e19c43004c97954e23041b24c8b83ae069a63ec00b000e028c0548a8d041a1d6c90b8c7b86a20d6417481f898cf09a42b54c65884e2a4a628ce9721ba12242bc4c4d8ad626a23adc0030eb531061068a48987b084c202475b951a08341ac835f0eb519b6001863d0cd925be2dc85b3095625ba55dca8d157616cc29d4c2f84d615ba55dca8d06a2000c5468ae9157530a66f68bf11519308e3f2894497ff17b42f5904097270c1417448cf890625123c4c41f084a0da41fc851f07bd1b462878b931995181e287860708d118d68b586348d03098c3f386808ae3120c368411997fe02141d089bf0146233c08c800b0b8a193c324878905aa15c4611826904be1f8c3ed881123120dec3fc8489038239122b8c8e121ba12242b847898742437c7eb913d04d212243c481c11c912ffe04283a1137e02a44678119001621cc43282690f52411c2448789038237424adc26b1769233e08c800b0b8a193c3248c29014608ec04289bf0742233c17a8a0b12b62ffa467c8cf186630ba467c3a1119d0bd624182f49853002c2e286490c9e046405180a9010a26fc1d08c2914ba30ce1348755137530a67b890071852402a5b2c7551085282e1348485059d172e2878607011d046600580a3015202141d081190b8a193c3248a0b16ca0b542e54c2380463b1a2e5cc230b963554546909e984731a454688aa96cb42846ad8a8c9417246c64d8a8c823302141d080a31416002c2e2864f0c92308c08c82d50a2615344ad848518860b3c41e82630f42008c8df8efb174239ba08ccc2f090a) (q (ReplayFast.packedGroup 6 0x914463865705aa144c4988955188620f43d08025237e001c48e4955993a2c92499c48512f924c649d8245141600940b548bf917e20cc84d878b1d1d231e08988c71262120c167826d126624ee0138244926720cc5924931848a231c0138113106641a248ecb0d1dd524064198782918f0bd45058245004e27323c5c2130f1522fe00587a891771924361867c90f3001c43c48b9a2f622b412f8a070dd91ece11780070f6521e64a68301045e1e7c0fd47ff838610b23e8c3e522c915ce2b989428f672c243d9479f864a0ba236ec08701461b72352c0a31f5109161228087014627e21f4c0a31f8109162898c43107e044c0438833048a1a948778a0b210d09160898833090a144c621883922ae09141be83e30b8e20f43d08087000e117c5448a5f0afe14ec2ad86010bf2084c4aa87d103f60b2c8df42458f3e1ffc0058087022620cc22f808d07d21ea42898c43107221548ab9189090a0dec1be824507420f8c43c43e9890a02bc289845f06e60d1c1438aeb07d227a483743e9815e282c07590f2848b12142898087048a0b54505908d13b20fa2122c24521dd21e62e2863d0bc6177c2fe85f9037e1adc0fe870d0cd2065c330908e9067001c546820d18f51ffe3cf8513188620e48ab811308be1214043800706fa32e41f18a890afe14ec2d7855b0bf218f421a47d19d3a282c743479f8a26310c41e87a1090a021c87882d514160b3c8df908b04c62e84755476999262a347f446dd98c22a347c543e99a6e0fa2071c55701c51b5692988a922ae0e421f4ca8d21210ab6289912c81c70ab425640c9971a27948c7814707d220cc45d80e30daa1b745c780c916811a962f7918e8bcf43242f590cc810f117c043454d950e17ac3cc43cd8e3a17e21e5d09d0bd6425a17cc72d0dd109163688b8482972ffc2f79058826f121442188130fd6310c048c3cb06f9021e2a6800b0b8a04dc01980870226052c32a8657048a1a94122842705f22efc1e68023012222fa1e6c0911e490be61228427090a0be400e83eb1c2a17ac48042f9884e001c7928f23185a3c7c49e88791701091612289e1000e008c4e985ef0da234242aa90b8848b3c6479285ef13a5052e2a680af090a00cc1b9800b242e0d1c3ad89bb0f26052c38081ff003a02bc3ad8ddf1afe465c1388e1083ff3c8477689731cc9052e005921713761dac3c980af050e1b4c24285c5000e091483890fb04e201449139197017e08f40fe82f9029607fc0fc87d10dee22e438c8af0848b26ec3b5879315261024242851113a6310c2f6883d10721d8c8ab83cd06f60f8c1f283a1073a179c122802308c5091685a9061048a3a42231c4631e41179e5078900810f15343b4891d00661da44928137166e153424280af06e6002c90b8701068e1d6c427879f050e09c44dd893d0ed622340289227189219940df81fd12421adc2f080d50c8a179c6e48ed71cf2021c49c4769806615341e386890f3e1da44638a868ed326ec3b58a93001617140039217109e489c0fe81f903ee035437b85fb0c42264c80b454d8066298400e80a31b6504de00591e7006617143d481370a9a02bc242875b010a26ec1d0879306f6203c41f8c4316be14042888a3f221a41ec4a18271232e3a8a2a6c13700161ea4019800b23ce29e43b487ff0a991b462f685ef221504de00591e700661b4409b891d952600cc5438925084e02443cc48e184220b6c0fc413780161ea401986d1015e1d6c8f3813688c73bb41228e64826f0f1c057828706e60d1c2428033000e2a1c427879f0a1e118c13887bd03362bac0fe808d026e07e2368c00b0f52479c5268bb30906332c368891d084e2cbc2f58b46918f17bc1f548bfa16a33a485c46d18bde1b42062c94307fa08740628ba084a7094c04f48998c921b0c49848658a22210c4168aac90bb007c6cc431b869e110208cc0a318b5022600585c50f3e24843368aae8067226408c808900660c6c21681c10df7008c6d045798c7a178a18dc0231ead00ce2bc889904d2064404480af06e6002c003831b0eaa00cc43290db01521fac2f685eb219e437c90b870121ba0a1c1a38c51108203ce2448848806715e413487550fb21fac019811311c217ac079828d037606fc3fc87bb22f6097c16587d70112002c37d92171eb2007472446fb8af21e4413480890df6361c4d58e448df702bc00e82af005903ce13487551026002c2e2800704ba2a3c3ed81fd231207e43fc85a1037e06ec07a839d07420de41f186010dee2e4a019c57904d21d543f587d90f22223c409800b0b8a064405780890232001c50b89d50bda17ac45f89a3145a485c380885d091221cc1be80bd06f6199c33288c707c61c3407983df0bf2286434586fb01d200cc49d48e181123d4c455c01d1c850c6e2bc889904d2022400586030eaa0c6c43289c3219e22ac90b90df11a717bc3f548ab84d243744d98c508637001c4a6822f051a0c6c0fb4899811228d42bc80af110b336c64d47518e3a1d42439c48916511f0e4f38b0e8f170ff4300470184261f5c4a183fd0df31be43004579811215e44708023175115e600580890b8a15e44558119172a0dcc00387c3144224cc44288730bd62e5c32b865514621e2c079828d037606f40ed81d9045a0a244b78c6881e726bc409826b0cae002c2e2800714ca09740fe87db03f2) (ReplayFast.packedGroup 6 0x24c0c187cd090a025c0038bd7166e12ec591889f074a0f8c4c48dc8859f00846d441ff8016000c216409399b6024a05fc01d1b9902f60549036817718f42ef40938016025c17a91e703fe121405780f10da6001c22f8373059e0fa458d84bb08ca20e4421878d10aa1f9490b89a30176244c1a3826d151634b43328cb914d602fc05e825f051a0a3c14987530aa21aec17781bd01260b621f4c1ff090a19a217ac3e903fe03c417a8ce687d3009c167c1ff01e2021c17a883283ff03c404389010c21031600180070189046678b801d1c1103c625f8087012e03c41f482cf000e000c50d81ff0016046423180af090a11b4216837d06f60f941d18ea0897f021c07883e9059e009c66c8a8c88c733ec54643e983fe0fa221fc71d097d0fa621f83e9090a025c078800b09b612ec2328a6b10720f8c3c69189004a3c641f2921708c5136e005809723ce03c40128f22887f03c40438003000e43bc3528511090a10fc62144bf8426180221fc83d10721e848ab837d07c60f9474e87d704260b2c33d807283ff336c0ff411982322a32167ccf7151907fe16783e9090a025c078843f0016485c38081fe887f210c4098bb883ff1e4c01281fe87d303c40128a60859f021c07886a5090a02bc04b800708be0dcc83782cf0e021e4c74e919704c609c417990f281e303c41f4845f0d1110b651381d717320d640d4921705090fa666d80f0875708341c8c71d0bf50bce325875082db09a4288850d188503c607882f3075612141f484bb08ca009441c878d14d60f8c4b9842d0722025c369800b02da1fd41f28ef9045e24343fb8e8a81e30eac012839101e23baa216c3ab0722025c179848507d212ec012846510721e343808e61232e09b46748efa87d3025c1d583910016479c0128efc87230bcc242800704d20fa43aa80bf017a210c4098391176d0eae07882f3090a025c0438007075610b465f908720c61fd451887b3211910b61798485010e001c13489ea87d31e3c3c887bb0fc631121d5c09708be0bcc242808706e60bd40578113000e1c047438841028e33a41f440f1804e0bcc043800701e21444621801f1072210c8c487e5188a378a078c0f105e612140438d251a42421c13487551086204c621846506fa0dec2848505087e136c400885114c6207425f842d0ffe07041d540f1812e0bcc00582f523ce03c21f4c0af211e0d1c143886681e3025c179808708be424414a80f119d2423a179c2f3012e33a43c042f387d21be42ae88c7117a0094010809719d21dd42d882f2917b12ec4e488a1012e1b4c00585c5117a120c4d7898a8df3025c37c819112a91be604b800b242e157404b800b0df224f42d891e7167525ce1d187b789762c8a37cc00b23ce2c822aec0970016485c04b83e912e612ec2ae80070f6e120c012889f07c60f7c179820d0df207e24b9c55d012e255600591e71642028c66b47b78f6e1e06051875a8abb025c00592170aba1e041f4493d8016479c5b948c7804e0fa236ec8431026120c13743e987d21b72427c0a31f150fa604380970016213c46383e90b6309ac5b285b0918f028c7de484f812e021c005855d07d3485c1f447e98016479c04b47d9841a03523b8ca6b1f31153638e8600812f025c2a680870ee200840548dda8ee302a481c4669927a1f622a6c0970fd21dc4242854d067624922a6c087012e1fa40c18771178215344638027155d061600585c50c7a178c2ef81bf00a2065c42781fd0cd217ea0c1c0a9201d02ee0c18185017521e6242833a906702a47f447e990f21fa43b88485012e02a419d883311e91fa63b882690fd212143aa884310264a0a43cc7e912aa1dc404b8bc10bd602a44b98879004e45da4b9c8330f2d255617a87708fd31dc404b80870fd224ec17a87688fd3021c2878c430ed21fa4421493b815240b2499c0a91ff91da6054876885eb121413482f4926306a40d581d5042924760de86af0d62161c2bd47718ee2025c480c02115a1231e0548878917f37340528db68ee3021c04b86118152028c7bb455d890609ac17ac755059d091625d846481c7009478940c980463d0a04bc0e3019209140898097004a20cc77f4245848a044c43c809705ea009429dcf670bda3d3a17ac097000e028c17a8485059e00943b587e5188a3c9217ac097004a3b42122c097116e00947a78bc1149d038e12280970226038c419906a848b032404b8245012e009c5b0848504d21d5409b90d9059f204c421800704dd091601390b881c7009c064c097010e044c06488332125032604b80870192028c7e140c9810e43d413487551086204c09b8bb92259025e06480e30bd6025c122811310f2009478f40e3812e0914289800b2356310c2338b9f0ee212ec3d48b488193025c1228025004e3c0204bc00b118e18442f58245120212142898c431072455c1bd82d510861f94130828d004a0b3c13683a5012e1ea41be843f07c620f43d091bf107e02bc2f782f50226021c003845f06e621e471c8cb907be15fc071853b0a8616b42ad855d09ae22fc25d80c8920318442f582f5118e044c43c89008c2324cc48e861104890d9625d8364923b24cc28987bf0f02091217ac8c705ea044c50585eb048a21e401289ca812f025c0de42f5848a282c17a87810c23144c16a86112366463c23d88b9004a19245a148c79276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec25b80f5016504e62dc85ab0312063468640b597c20a3405a811b12aa06240c68c131a4616ac2d980f5192614e42888a550061046e05a80290b7216ac0c4818d001203ec3d484d6816b00a44aa8189031a03e407d84b7016a0a3407a876105f9045e62f82691975045664785111a1d03d60c4818b027229cc09d40b58ec226aa059d21705f900a64aa818b031a00a4051896f002e036c03dc59308f6098c0c4818d01f203ec14684b7234500a6014897d179d00a6014895500f62fc400e8c4680f702a4036c189031a03e43af80fa80530d641af82850b6616e425789550b56063c0c68029195609b4243893912ee01ec640806d0a7200c4165825f0fb6462469e819880db063c0c580bd191e30840368d3e80f7063c49c818b137a20146038047041a2a12014c955031e062c014826904da3334699807b028e201460a407b84da09a466685b30b7212bc03d818b0312266c0c7891500ee311a03dc35906be0a142d985b9095e16ac0c7818903160d8c0c68485016a3464482895d003223fc1c587cd124206ac05989670a720f544b1807b188d02ce0c6818b03122574288811b12c211846a381eb12ca04ac07a81bc80530d641af82850b6616e4257818f0316063408a8485090e34645f880b312be00a448840b38b56063c0c4818b0b660634059814712da305408b806d0a7225e208ac189031626f45068117022a46e24d5c03f05f925be2dc85b30956062c0c680db002a25ba4aac95517cd0bf62d582fc934706240c680f901f60a8c26a8ce5004e34a24cbc02500422f224c9c02719c926264c98d23131234ba4c9c40f082a350a4c5cce119ca14446434989881a104c61b4985800a1712273c5b90b5606240c6836d00160dc407c80fb0546135a033c06709cd25f600e8c1c8b3b193c2ce4955803a30fa49ec501059600c249dc50122c924ce24f84a506d124c612781e6924b215469649218766079a082c1050d9d1fb63f987ec922713e46024901837609240de412383ae048a277c4ef228123d6276856106d10cbe19780fc91c30c2c39448df8de61d22463c44b117b101c2b285fa855b22f481682ad224922f644291350a2a40ba442c5110a1e40e243ac455080d219e055847290a328040dc4495892a1e3a1f8c2b707e120ce24389d7232d209638e8c6b0e0a16042ab8538903b121c5fa479d825a1cb43ce480184662c223ffc0d901be158c0b247fd9dbe3d1428a8f58897f08c425f47f79496189a3fac7f51fee3fb42878fea8feb47b428a851321291fc64fe858d23b206f23f4cccf08691f3600c81a88f97010c57045cd891e17323e0c55907aa14f23d9c00103ed1eb602181f68f3b1bbc45688748f332094410812c861b00fc18681388f2f1e5c85e90c1090e3e5a3cbc79719be3e723cbc489090a43723c7c64d08ed1e362158afc8f1318f43c0c5fd0bf21dd6187876d8ac21ca23b4c64d092e11d22e6c4ed0b991d6e2ab84ed0afa0da21cfc39f24151b2627886c50d910f461f283d08d931b2427e80fd01f60cbc15247538a1e17bc3744751854a0af615b82bd0cfd0e7e1c6839f08ed1c0e0df85908df316142194505a4160e242768a6c876b0ed464885de848f091c28246bb84fe06a2069c1570d39019603280d302a10c5601c83148d4b004449846a380821e220a5c3c702951a261b7919e8cdb0dbc8f346698152237a303c7530ed916c600a8ae8840b00ec102456f8c9a2eb22aec0411311154602087fc8a5700fc470450d831a062c06d8c568a130ff403889428a0b050c1998234862b0c5429586a2862b1a8c28f831482570dbc09544db958e189a25fc229051111b600485c488c71c74381442d87ca3aca1f4c01f1c4d0c86106885e817b120c05e426f8c0e4872122c36f242d061601d8a7683071f945524153800a289a09bc48304d61994232832104b903c612e8a590fc607f440887f0817b010c135856f012f210c409826e8127494c8d9915702a502263248bf6810f03c405e87cd090a021c0c180970016022449083a306f6203c41f91e7048a2cda044c0f1017a1f3424280af010e060c04b85c717ae2cdc25d8465107246248ab837b0742024c3cc8185004e0222049c0f1017a021c0c18b370976024c17a8924817b02f40788097085a0fa4057848508c604dc2368ce918ce12fc4b9875b0f3912fe1f480f10fd2118c09b846d18ce025c67480af0eb62c6a236c0bd01e21fa421683e9004e121456c8973193d118e1f48485085a1fa405e809301e22b344b987c0885b0fa424280af0fd202f404980f1012e002c21692170b8a118c09b87e508da319c3368913161e0a344a6446d87d203c404980bd0fd21214216800b0b8a118c09b87e50ed6009c0578007188a22146734463815e1f0425d84651086009c6528c670cda23d2216c3e9090a02bc3f480bd012603c404b800b0006118c09b8027097e319c21687e9017a03c458d846d0f2d12fe3f480bd01e22b4c64f846d89760bd2231c0af0016000c00387c10976119441c884323121f940138c45194a10b447a43e98fd202f404980f1012e002c59a84bb242e1eb4241846510862aec4c087ca85eb17b420685c1115220645b58375230102f604380f1017a1da2177c30b050902f604380f10c22024c49d87e9017a0bbc4998c67026d0bbe1348d2b0fca04da049c08701e2) (ReplayFast.packedGroup 6 0x2a0412486ec92230e6c90e83b11221274e25f81f6939f0f9452349cd802e0e24905844b0fb9272e2c680fa8a1b0e6c1ce844b0a19270e5d381aa8f3f0e7407d810f078917c62fe86010e4a1e7a06dc5f101be036c5d789c29393010c20c469b8d36037a4e1c309050527065cc89ba937b0ea40e3819918ba1752299c03f23a214cc06a82e700c605024ddc03f03f207dc17082db134526c61ab835d050526be1d481c724d526ae1d183a91c51268e113828893370154332499784962bba3cfc25505720a2236dc2ff0f3d03b607680470db5264e39e862693170b140ef49898afe10ca4bec2e9064e07da4bcc64d178925de134826d1fe525be249838712de16bc2d18397071a00041ef842e92df2eac239496d95ba30ec1638b5716b50fde19283f692cf0c1414445df8bc6177c12482c70511166e326849b0b35218612a85db14e9175e2eb886092cb18bc3c046c78d8e0d624b1c58302f9258608883590576237e2c281008db3114c1ac45778656237a18cc7570632182c36c8577190505262ee81490d9e1924341495f8b8a1bd403e46ed85fe0c9c144465fa2f620fc456825f08ce197c37647cd803206e40dd87cd12bb069c19687e892ab00fc2aa46258c7a189249ec92319620d8c036493989220d62499c5510ef614d41738940859331cc26682c9084a11cc24786a2925b37cc700826b1bb924866f58e0f04d6394a3c2c7850382071c858491189a60d62211c42306b124162808140865f0cbc0be49039992420484f84891f1d23d60118f14913b3e041349018823f1e9408f441b883609a4138910888373f641358fae879310e41e4841a90ff0434144487b859645fa43bc35706ba0a123ccc0a7002e126401446e58afe155c248835906c62dc20c4c0fb020213dc0c4457ba45205d4266838509b215fc3728cad0a360d62084c2a309aa0422186c2db0619042690e839d037a06ec2bd81e10bba045c08486b28af7169427c81170d66188c2bd45698bd6104c3cc83d2862331f409541638ad20c440b14851908a377c6f6826d1b5d21164228e1104e236ca422c26b04d236fa40bc03b1aed0ee622583b907111b9623a86e508f120563268497005120161aa82bf0ffd0e7e2879172805300a423a41c5838a2e92014c029073d1fa60148a22897f00a425f4505805214123eec02912651f2e01488f48b9b00a42e6475f80521f2a3adc0290eb50fc601483f08d4b00a442846a380521fa218ac0290629054e01481528b7f00a435245bd805233522dcc029144d155601485548b6700a4351418580520612158c029056110660148418859300a416445ab805232da058c0290161088e0148222842b00a410a459380522b8210cc029043114360148ab289cf00a454c44e38052240a218c02914010fde01489fa87bb00a45484225805208921eac0291541079601481e4825f00a4097422180520882015c02900550e16014889c86d300a443f4133805204ca1b1c02910f50d7e01485be86b300a41b4428980520a221a2c48306890d4600083dc85fb00a41fa838d070e00041d983b1075e07c41648cb106d2156c2fc860103ff094453a41958bde143c1c1418f842e09540d3418d8bda2c620c5c0fb03130aec088417186d61ea209cc3f5124600041c44031800600c208dc5ef0861045e32786b0822b08340d340f584d61642059c1c1033100a601480b2816b17b444040499362012449640b3985a00745ee4029932e00a40b88c37003a2f8a03dc26909c501b61fa838880630e1423b4029805201b40188993182202cc17e406d806201b400580a923ce0bf2036c0b5006203d40148189031a01b407c82a300f6045400b896e822b0d7c1ac836306a2316203dc029016a01b40188189031a03e415180270a1a01ec62b40b5805203d40188115182202d208ac02901ea00c417e80b3016b009c67640b389ce479a018c0f500520e3c2dc85ab031216cc0c684d7016a0fdc07f84e7051a04e400380a9014612bc0598409031e021c0188d6d1a3212ec90583a1072a205c8bd883f04c224f408d4031831e16cc2dc84af05fa16ac08a8261161e0b2c62f803123de0e3208ac38f0b5616f43f187db236a462408d8501006210d411785c5037207dc37e81bf03fa189c0ca8c8d158d02ce014818f00520e3c05a80b3031a06242dc85ab09ae03fc09c80a905fa028c003828d01ea021c08a81ff07ba454c280811b10861f9412e83f5022d0456014838f031a06242dc85ab09ae03fc09c8087016a16cc07a80a3095e02a417e828d09ce0fdc29c85c500621bf4165816704c21f743f18815236a046c08a920b07420f540c58caf0a22352a0c5c38f108a334c4c48c1c816700a41c785b90b56135c09c85b301ea028c25783f70b7a062c05943d59ada32ac6a384bb10ed06560ca8c5319a63342059c0b3010e063e0128c3e83170f0c905411b88d2119c25d8d6d090e31da07ac029071e046c05481390236304401489930312063405480f901f612dc146864908da03d208dc2fd00520e3c674813905fa33a40c4818d01f20a8c17e8ce90c96469c2d585b30a7200c4165818d031203ec25b80f9051a00a44d180271316469205ac5b90b560d7c0c48351031a135c15280fe816700845ef4029805202cc0548ce905f902ce0c4818d01f202d41b7811b005225540c4818d051a)) (q (ReplayFast.packedGroup 6 0x259a4bfc4891f7d25e600e8e28925738a400e8f38875b0eb434f48eb86de23aa040c6b9010123ee1cd89cd073923e639185fa91e3009c7f448e7803a3bb2272c3b109c92396835801f1be110a621483588b7716ec0cb48e380463b5a46ecbbb2159236e0288a9b1711236678088d7803a37ca46ac2c5159d234614a807a8e070a3438148cb803a3c2a07ac29501e9232600e8e1e9147007470c4837803a385a412ca3105111fde28889988fdb007470347c1970e24aa3a5cde1003a3bba39fc51112551c7e0118ec08e330a540e180f48dff08b414446df803a3cc2363c97d03f11b1628b83588d3f09ac34f44f58cfe1a0c27a91e287b31ae41ec8a6e8d671d2c327874c8a0b112c2828585138d183e36f860f0e311ac61518100877b1b0c68e85e508b20ef2350c0170932482a34fc1c703310c661788318859302ac164467d904a00d21f3c65707cd188e2f78d168c0f17bc54b45f592fe229a17cc5eb05f115ee055857a8bc70dbc3d44539802a14e221bc5ef086d094615f8250818b0dbc0624333937e0cca2ebc00f14ad16f63248a3c8b4f125c4bc418f8032063a2c7c2270fed13be22684ee8b0f15fc3e0438581560e121fbc2b907ed160e3288a0c8b031564505456d8ab617d22a3c58f106d150e3258a1e8a73078c2de44fd8d86192433e830b14a5116e11387c884a7116c12944f1961606e2275cc7d001913861b591c0898b006452e91da8627000c1dc42eb800e1552125c24b121208d216bc1e9039e0ae40de429786260bac12c82970fda0b5a14bc259052d123646385fc8883113c219443d898a0d621ddc3bb1b490f9e18484870912439a1e4c56d079103ae1f390f301d641ba203c4a100690ad601190d283bf0d3c0ef4037856a00da1e4c3c90a8e2d721f3c3e704d209ac7e043e793d23e2a0d8c5c1074a06c21ddc1c11e190cde19a83270e0900d601a9216826b160c194813502f90c1e2c38a1c85871c242c0870484af302419282a484a3093c90441a19e52021c7a2414f8b5a16d4203412584a2191a076c027203d027e013902e806b192c38e86b10cfa0b0c01a800900570c1c103828905c61c140fd8335005501ae3638646806b192c38e867d0a9a17ec22a921706de0024002836b06e213ac278858f066e00d4384871f080e0d6429c86c5024e11040358641013d00d6275854d242e0dbc1b884f1066e163c38e85fb029e192c33e845506da0f9c005836b0d620b0c32b86d305fe1bfc14486450c82095412b83bb106e1b14350817d06b203f408981250a86247c05784fd006a236c46b88d111ba235423084e105f6123201ac1a111e223e447388e3119610f401a80ec89fb239447d88c90b4e2362278c71d0c961c1423185590b0604d429c44eb8c961c7433e854d0bf6115490b836d06e20f9c00580090d62115438e864b020203ec27e84eb0e0a178c1f844eb85860cc435085d723c613ac31e874c87cf13c42be84630d3e0f9a2bec5590afa0d621ddc4f90775169e023860686370c6c32344eb8e3a192c2d384eb0b021c141f885c5040e00242fd85e38c8219143f044eb858616942318c6b06621cfc1f891e3054a19140ec85e2820f15fc28e841f06b100de01b84eb1146041a29fc53f04bd149e29383588667021411d84d50546022c3ac81010bba0ccc359862314a90a76150829d05111e762f5879c80b30fd449181f100b129b60018505073929ae40891b50ae11f76328847880b34a5c02c844d0fb91a8e02185a1196207c449182fd084e155c35140c5807a0044062800c94c711ec8cc4a6185c60a2252ec11510c22b1252cc36d0066003252bc1572405295611d84d5022e295c35943b987660ee20ffc71d071215340ff85f8949f0dc432885c4949b001c00088148a670dc401f85330019291e0e3841a948b0ca407f421184220a2251fc1a7034a005443b47b184d61ec2184cfad1f66120c7d340658612019251dc0190b710ebe1d783ff070d28e61f6835893e70e8c4f946b18c963372067c00305461ac407e80cf123d1b963928ba70d09118e3258462889308ec26a8651141a249c0ba86e50891226e24b878e8b43107c5bd449385fe1684480889a847f1324249835880ab015459440ed847e03b244dcbaf051100a605580288c771c3441f917b0c9e1cf42ce87050a020b2c44d846687730e741cd83b90a0911265a981e1195a48a4055857b02ea112431d85170d4500c624b864d070e00c49054a2d88f611ca1cfc5ef073d289e07e891f0d61108e21584229447157c1ac45638742120c8b0445188a221c2255c563095525760dd81a912ba06e2510c57d0a79286e1b687c4878309ec144416380ea180490c8162813f0f0404f84570bf907760ee81a6943316d48fa4a178bda2912507c58323b105a60b484b7020128360018847899611e438bc475243a32b42bf855716a60d62246c717108e12321f8c2ff07e1282e2bf844b06b1281e27c86cc8a0b1614282494589062c9c135837b128a203c3f2886304ba1a343324a038d86192452985610cfd28060a985c4812b02545bd49ff907a1d8c53849fb96b62de41d989cd8b0a273249ec003000e24f24f5c58d1099279e0a1813b060605424f2c6b92401109e21383d4879f104c2f683e5079d0a0e15b82a506960a0a35dc0150d75275e01f89d5841a04540fc81f70356) (q (ReplayFast.packedGroup 6 0x3504219432d803e364a169c3710b8a148c326832d114a244a12bc033202507160598dd08177102c23d84148123009c81c402b812202ec0e2902920463f9c7fd81c30056409c07a900c838b02ec0488257038a3fd480490510056416c013903715b2406a0e2c257017602440e2802b05a6401c80184831ff2233c4b98ffc85a7071401582d30e32070c00f8dd7088f0a342b78c1f112d0b4e2238b3c8533007c6e941c59fc63fbc478836d242e3fcc24181c51b89095e12b91a12091095e05d8091157600ac12b900720061ae414c8ff884af024405d8abb0056095a15ec3e522ca456492a4257a3422b4c823402b8c961c7490b84f5057a00240158257054a08c40fb40bb81222ad48d880bb15a1077e013903481772aec51182d303be11ac7fc8ffd017612ec17a900483bf288c55d82d303be401c29e875083bf288c55d82d30a7a26d424181df159a405a0efc9130572077c1524751a00a3fe425881bf12250b4e8d0864b0e3a19f4192875081232afc0489037004e4022048cabf0122462a14cc26b137a371a05dc4bb0c7a0a64803826b0f6e0b4c1d086b701750a6601a871d08f60a642fc409195b623c4076809108d7009c81a900f09062492048c45f0c96485c01a867d0596009c23d808708be288c807829522fa09843f1846b102202444744719804e40c481a8719201d2ba63f5876b004e40c481a9167201d2b861358d1a95b7468404f4ad9838612c2467c48304d6312436b888c888f413c4679015088e413a56ac6530e2f13340ba80ab0e2d2b4e569829504d616440e191a120852b4e8d09012957f2afc568d009159f008c7734abfa3621d8455f8ab4959b308c2234abf957e2aea32dc9450cb612c255fcabf15873b5400e8dc6957f26d424188e3124b0a54135844701e21f6c38689248cb706fc32d4ab78c7a2ada55dc9b91fc52ade37e86f723aa350229ec36d0b8a17b455b918f22f62aec7fc900704d614f45a54abb8bda463c8bd89b5090649541f183e51572111c73c4ab9842632cc3eb4ab7938e3fca55ad1a120022ace00f8dd08db720ec00086db03551f0e243826d0f852ac61b691e6955f08bc29149078d5606e42c782d68a4735042918906955b11ec01a465b874215e22c4c5230b89143607c858901f913f610c8975114d134628691da826309fc42f84a9026101ae361864916b601ac1da88c309a2076432d85ab09f9179605180e080d72de45ad8585076606e461d85e5049a1884227806b0b5610041c3465b853a0a2432d81bc8d031fac929840b0ed6214c23d868103312a3e32480e68963120c13586d70961288e5118dce918306e40dd821f051a1b8c4608b149447007476e49138af2244c04c486d88f6064a39cc3b30109160613491a28adf16a44368d348a7b1c443468a8e8997202439c44778c9a284c23b80350a7911c6238856f09ca160490e44c189961324260849714de0ebc1ac48478c9a02ac38b857487f711ec1fd46af80320ee2316c5eb0dc618b43f5453d8ab614f2322c651108d0afe23d8501082902268d0866d0c9e1c743618d3b0cfa02242f2864507e20bfc15f86af0e820a2228cc0251da5125628c84948e773b4c00e8dc48acf09a439d41658896288a02dc56700b60592433c353026a1f3a20ac4cd10cd103e6fb80251b2d017e02f84152276103c89b4415882a104c8934aa19e1a00948644a9b881a182254cd037152f00846ec4a939dce103c81f4a918a1e145480947dd865e03ea2c5c65108ee17343ee45238b16148a2abcb5b16f212dc204811a88d711ac2ab91df02012a3e241899a951b08342fa4a8b899a02ac0c54a8782220aec53b4a8589aa0402214c3570469108621084288273113c22c81388267125c2b78133070d149e16a825e80fb2b7c65885fd061e01f2248c4910a4d29e662a813894ef02ac4134a5d8b461694257457f8f72145e42d85d287b7145c4b783da892312441d883868a4f168453b83f9084a29720c5c18b0201114e056887108a60dfc1d8852708e515664db8499014e15642bf920e9273157c49c4a738032275a438c5590abe11ca22bc45710e126de24c80a708e511c624b864d08e1167e23c84730c9a167a1cbc8a7150226da11fca73099213043ad841f072e08fc1c34a7396f61324260875b14e529de2d08a7387f20f6a538c01111d529be3268a130aca156c2d34a398b5e16d425783ae887b134421e467b8cf60382018c3b300611d6e1f98a38820f297c0838a8880db0bf41fa85a10eb632c41ed8001072e01b252ec96f06b10d461c3838d089a0d4252bc3e30c45295610688a69347194c5a6430d8ef60c344d146c58ca21e62353c15d12f9148e3538ab487f3148c36243ef87f20fbc1ac4a539db200746e54a47948e21124efc5c9051125c65a88f028e2b1c540cc41dd83ba0a224a3c01d1bb91b661cd921d09a61b6248ac1d303aa0a222dfc1d303aa16fc13e82888343279460f89708097386400e81a0808f011c48a804b13bd011e023804d128d25fe387897f22651d262c5874885a7120c169896887b30a341ec47b789061eda51ec01f1b05287e3e48288912f25a444b8a6e943b00747374a0d94d6223409b44ab81b22d4c2554a0b8046009c734406580ca0502355c6ab156e48724f4cb010281273602080ad0831271e53585c081a7003c0694967864e) (ReplayFast.packedGroup 6 0x110c044814b06da171404483b7144602ac9148bdb08d610244fe83a11516273c09f8e808887180c5ff80bb899a48a45ed8cad13120e8405d43bda03a3b5c20983cf0dc6110c73c43438ab62d3a118c23123420cf681780211ba102fe05f8eda8533009477142318056288c1c2902106da171476f8231208a084631e8b8b045e2adc69c87d3042207d2118c5ed082618248c08e7d07c62ae204fcfed00563f9c8d08ff706e23fd451185c51da6024601b8ff101132abc4a640378fde104c8b586e3079e087c3068e748057288c0158091011200dc04f81712016401c28785ef0f0e188c7b883e3002e1eac1c64137a36611ec14c403794460244044900b0bde3f8c0158ffb006e08c428781371ff617bc3248a8f1ffa0e8c34081c71b8d08c68008ffb201611247fe8a230bde0d0c19e403781223fec5118089201617bc015809f08be143c0468037026f1efc80340379fc63fec80181370d86402c28785ef0f5200247fc8231006e0d6e28187ea806f400c36188fd0d0e3dc401b88cd021e262c1de423180122d9c3e44137a0162a3c80380ed8906143c2f78a951072158c4ff409f81224004527802a811300ac3278b4d013e02447f180890056193c7fd80ed200e08c47fe88311026203c3f2883f10c604dc7fc4231a00e3fec2418fe30c9e3fe413585450fb620e450640ed9ff62a3c7fe83a3144600d438e847b06f6203c408883f131a119c2ce9004813f024407640898122400c015864f013e193c51180ed010e022480384830b8a00141b68ffd04621b52044c64f23ce26145118089046308c42f6900481db4684800409f969a3fea048c0ed144602442ef88a5013e177c0158a23003e0d6c6ed456f8c9e2d3226ac40d073d0246048836b0f5200aa1bac403252d0cbe520869e80a301440e2c76b135103b6048802b0e7245b2059c0a309c102460158a230bbe027c059809101da3f9c8159023201a409c2f7925323121a7c6e540ed944615bc0e2835b203a414c56c905c8123177c059802b144619240488fe72056408c80685ef0386494c40188531eea03b4051832f010a1ab41d087e6812300ac324809f0bbe02cc51185bd012217bc1ad8b3d03860cec31183750d010cbe26a8625195a2644087832f0f3d16f622f8a231fee1fd47f285ef2366463c2e0847b22d622e41e882cb0fae39d22b7c45f14463fdc3fa856f1fe5077e204839e8167177c04f802b1446077c7f3902b0bde40342de902704d61fac3b580b31b9516f62de902a83bf177c04f802b144622ec60d88f103bd249616589138fae39ea0efca230a1e17bc0ef48f186b6288a474c3e51cf10d6e1ad839e917702442dec5ef0b82453c8da8aa3067609d423d84b7117616f4386872b0ea502465478090919f09ac24191b88d5b08ec26a86ac83bf1efc0ef409f8bbe00ac04f8a22914b14640e2c0910bde2ba204fc1c5149e027a0e2c36d0f52039c32890131fda412c82385ef04d6494c8c481c48a3314647f4462589aa07822efc8a500551676280859c84630024518864f01ce1cf431e86251a8208c450c921b0bbd0fee80781372069022601a83fb0111229632780e722d9225e23d8483006a3fca330c6b70cc11d462218e7c8b0f005c14cd179071900ae0158dc700562ff20e0c3b317b500ae5678299005626e40e0845f0b0e19545a645879446161c511801f1ba6376c6e481c30bde143c8d9880308f636b452b92968b0f1d441d981d11836007c6e48dad04d234ac3f191b50ae907064dc82990056288c2c388971446070400f88a50bde376a452c01f0fd61f94452802716fd229614a8dc88383288c0e08559989e0dac26685592451161e5598299005626e42c387c781561f1a2c3ca230b0e45b244bd04b208e404c410c5ef15c1161e2c389fb038307042f7801f1b92375c6d682950ec9070680e8ddb1f0a0a544bb81c10b21161e55980318766125c0188b790b0e0e1a21bc40d086d1f1e24b8769113629bc510429985322b3a260d00f0042372214cc02b137213044bd8299038626d407a88e28a0b0e241ce85050735172e1d389e489832b3c01589b914460dac90b916d076626d400f8dc9052a03d413581bf00c215e4238c5ed1ba90b4e2608470805746c4568802b05a6288c196900b0bde023c2e58ffc8f630e7c2048c6304e91d460488c95011f17bc04745758aea0e7238cc3e50dc115d625b8274811f12ec047456f8bde1efa169c02b05a63fd4824905f20120dc451185ef0b8a19343f5905b20361dac13580b31bb1148e280857485a700ac511832d2016400416990032316234c3b58fe31ff21c5c32690070d3e371a169c32d200200ac5118fe30e32148c7fe900b0bde1b9c41088d30fca1dac146837105a61714802864d0e5a10348038ff90ade186a291cfe32016288c2f788d30dce1dac3f28821051a0dc480582d30b8a401432690071ff209ac9148b7d0a451c66196900100563f8c2e383712016288c2f78c89190a171432690071ff209ac2358ffd0b82234c8b587e505f6096c16587d71daa39dc345c3e519310bee13585ef24a646240cd8199047a463c456828f052600843e382fb059a1ec434586ea88d748a453b858d23b211aa2b7c26b043e148a15ec64d057914f61f292548a47096c0cd84f5859607f40fa432d80460cb2235d22914ee13340a6858d195a)))) (q (q (ReplayFast.packedGroup 6 0x9ac1de802503be40ca1dec2311dc5081e260897b0779023601583930e7600dc4bd802b07f6288c04684470bda113c103826b003a08c4238420792f6081c82a444f92f63b9412d8ee2888f00ac01b897b0e76023420dc08f003a256c6eb408f92b63b92046c02b15aa00dc4bd83fb0e76288c80d9013011a17b41039016811b4064373885b011e023400b83a10a090fee4b68b5b07722de422780010b0a15542194207845e1e5410386410b1e07d43c685770bf50f66361891c8727022c15189bf0476284454243458146005c24c929701b60f8c49d89b685f718f42fd42d3905e3dda018c03105a503be44e8bb4811f023c3f5876b01de0bec138848700a90bee7b9869f1b5903be80a841b1769023e80c8dd7209e3e040e38802811b372480a86b9038e175201bc037011e00ac76c810905f500de0478037005603bc04642998eb20a8c045850d049223540f44257804200946c940ef9446024440d8298812317b412b408d805600dc047845f01de02340488a23021240e444285ef201e0d1481a83930f510d161a288cf07ca24921c9cedb144600242aa9033016e104c47b40ef811e024401b802b144603bc8078edb03be193c81985ed131a26a42099253236a1f94304918110aa0fec73d833d87c610fa077c02b0212023a048c08f005604247f4408f806e024440f8a2301de023c82f8a2305eb143c2f785c122e646d41c98274811f023c2b140ef8056288c0778a9684af103417a86d508c245ca077c257004a0cf477083a312e61edc077433d8bda3b8c108c555042211b212bc4bb0b8246d401284650e2203be23d80351dc9024601b802b144602440779037203e095c81c88850bde0cf4819890d0fa239ea19ec5ef0fde27648b582cb07a2244a12bc02b1446403c19e90330bda095c76d433da01e077e4a685551a3e0a3400481bf0b22485c0ef42578826494c3f591810c1246243f283e31cf6142c21f81df84d640d2077ca5307b200dc12b80870056288c0ef901b20be3b9c2f7850f1332415c2aa8173121a08bc4a68d1f00023a0c2ca828d037e0f9403d8591112603bc7c141df867a111c4a686ab03be059a077c26308f603bc06f444786da021c223862306760f94242846a899308bc483894c8957104c1cf43d9806e095c0158a2307b20cf41b685c50112111c771801d1ba9111e28789d90c460e7c16583e508261f5c72f43d99dce00746ec433d9dd200746ed4257805600dc3b083d9006e00ac3b08447144612ac6719015067a17b412b9016895700dc0158761010e111c22f8a2320320cf42f690550aaa05cc117894d1a3e165400087d3051a06fc03d85911f02098c07784ab0d3503be077879e888f0db490b8447144617b419e444786da17141089217133e338c80b43d9a0b6338c80d433d8b8229ac4cf4091806e3f9c7f480911fde00ac1b6808708be288c19e8ff70fea17bc2e0916b236a0f446218e75027e3dba19ecff5112e1d847f983490bda3fc412bc94d1a3e06fc223409180560db47fa8a230b8a3b4c12b80911fed095e1b685c504ae17b41088ff084af225c1a4403784ae0cf401b810900550d0e32785c5001228c422d88c305120a7432c4257949e00da04fc269189900de0158a23006e3fb404f904b067a17bc2e0902106da404c12b8bb504d23dec09f87191cf9027e19e836d242e411c809826b176a17b41189044806f027c8d08037153200ac511905f0bde3fd480d8bb504d609a482d8f830c9a126c066859b0686284a05dc6ab0c4d00de8d0809f0056288c01b80bb2056408c1ec881f203d0f662f7900d0cd21c5c26692290c9a102481391730d7209ac2808a2d133502ee511802b013e468401b80bb07b211de2f7856320710f660558a23163a170426087eb0ed620441b887730c9a16741ec91eb004a0f9472f8ee5027e27cc75c43d98c4a11dc81a43bd92b62cb205dca230056027c8d0803706e20f6405d85ef0296407411792491a3e253482e81bf0d5609ac31381990c5e15fa05dca23005600dc1b885c1077a02ec5da80a704d61714326889c817702ec015447784d619dc68f444384d618b21ded16b077a405c48688e90dc102ee2668bdb017632b40b98d1f0f3e030c07d43d99446405482983d90bde48a45ed8409074218b44e7904d121a39fa1ecc26b04d2413c43e8f7d0b36126c2648476806f3f9c7f78ff70a3217bc373889110b60dc476980371fe2492468f894d1fe606fc1ec42fb804a407a12dc26b0463347c381894c813f110c19e84430462027c0158a2304b6407c814902b06e217143269027201a09ac0449025081a18b212dc4430462027c0158a9906e2288c2e2864d0b7a17bc2e381ad011218942e088d322d61f9434090171946329c82a826b05f6096c16587d71dc61a2c74046818bde103437186090042087c3068d788c4b403c2efd033206a09ac31684131db516f62e28a23203a1674044814a8b3b256c82e45638042376a221c2310056288c2219021209617bc824836d0b8a3b7c044904508261b8c30487508a8b108c36c4443805608c422190291446417c2f7836d0b8a02247738a2320ae104c1db836d015648a45ed87f107422a2c4e7813f1d05110e118809f088640ac015836d1446171476c87770112409c806902504d6104c316446b9d0204fc7bf444380560db41188a230b8a) (ReplayFast.packedGroup 6 0xdde266839d074248742048847195a02ac1e383710fe22624413818b082a0a3409f847b08a60ddc4d6882322ae0dec00e8de088a71f4c229837b101a204c3b187e50fce00745a58e5a8fcf442c1e78ea28fa726b4411882922d6455c8bd837b154a1fbc8744453803a3892031c3c706e202b401f800d12aa133490e8cad173210cc4c489bb02f204ec031841486bf13342728453189e2a2c2c6835e8fa313343e4ccad08661f1e2d281e08f6f300c789457b8f6e04f62bd8651099a32b49148b5b01562624219841502f2167c41380fb0576032c152832502790d7e1af851b12dd1ede211851b10e21eae3c484148f3303d45b14773803e3792299c0ad0a6504de28881368eb715bc71e469584d2121434a475198da00aa3a4cfbf00663eea39fc5ed06b51c0e054802a8db30f94356c5ed13411aae0138ca086130c241f3848522091a6e01383e88abf157c256468b8bda2a6a343c1fd23191a0624388488c5b009c8e545df803e36e228cc3e5239105560138d3081eb021407a802b01520552245d1e71b510eee2808a42836b479c7184155804e008c1dd8155003e15bc6d441558afe055401183bb06d6021407a802b052a1dec06a821f03fa29940da92171eb906d60e181b482ab02142bf83bb004603d4015848b0a320ecc1b5877b23ce485c4b6839b073a161432181548a3315bc7a0448b852a0dac00f80d503fa2994316444584d2200c0d980608777177c011857f010a03d401583bb01aa07f4844836d242e3cc4532829523ce3cca1ddc08501ea00ac1dd853309150eee2bf808501ea00ac0138129088a0db400f80d5242e07f46d38d7709060f94135925086cf0d9c30c4247807e0b9c3bd824701a90cde38e864b05ce1dec1618705066e1d32183cc6b060e118a19bc64b0e3a0cda07ac3bb015602141dd868101ea008c245885d0a32070c00591e719d2028c2a085910eaa0a544218b430e7e3da207ac00b1776008c7a381c323ce3d3467480f51e951a061dd80ab004e1a0205ac40d01691a061dd8023003e1a046ce83131b350f8620983e08d03021c0118f3900663c6a1ddc027003e0eea0c4c65302ea133429284750fba0624662834d12c519f601a8f3e8777008c1dd8ad51b3919861b892168c4b12fc48b82888777009c1dd416f8cc205ba0b4c28d02d10eee01b80230776021401d87d705961604288862506da007c09f800d1b32364400982691856366a312c03b0c4a261c79346259e2e1f5c16588cf1e7e10fc01a83e308f6471a1ddc0370c4a021401180ef0ade16043b083bb08221afc33e801f1b5119f607a885c877706b44b6863d0cfa17b478f8f651ec60eec07a467d87662aaa1a2c345241519ee325867c8c4b1894282467795520f3a312c6250b3519662f687be8c4b18942ef462da42e369a312c3e5006e14448e48023003e471c23d80351b4d177e042859d8046160600f8d9e89c709c4419432d890a120c7e44085810a0cb42a8855d0a6a00dc05684e289ff0de41be83a108f613fa046c087121d02162bb808d1372009c04685810b3a0214077855d0bbe1542042cc950046010c08380b309b20ec475c8ee1010a070c4688ee68b3b16042ce855d0aa234c42efc4250b7b1d6c11284b28b3b02344714581811a16048d48577815201042bb4581808616022cdc02322c5165e0118da48b0f121413492508b030cb40438576865b0234196457f804621722bbc5350aba0b9c06a81430bee05dc4994107817e041a2b4cef1084e3be2083c75b020d158e0118d948a9f0d340be452988f6118433d408d804e1c040464519803e368a282c01f0046366a046c0ef017e0234260c3ef020d0236077808d003e008c6cd8499898e2c7a046c0ef017e02340898373010e04ac263801b021e1f7223bc5010f5511c600788ea88cb0a547a0441b8f2220d21a2c3a11a69077e051813e8297028c7dc40ef8046111205fc4250a521f3a047c01f1c81023634480378046122a018c4a9006900ae0158031103600dc018808f0e7603bc0468a23068a288c1b5814b08e2077c05f43d986ae093c1dec2e903e90d1680b8ed7203a2a444cc40ef949e00c2047c02b0062023451182a31036023c39d80ef0296106a077c64907b102fe3d48ee4811f00ac0188393098100c60778031011a00ac511808f017e40dc82f904915260e7a05fc46b017d023e0778031077a023401b802b14460d14264814b110e11c4232808e88e300746ed8dd109563752232cee91dbe3ae428784a90b0d0d16015808d006203bc2648a230fea3b4c4cc8ff081df00ac01b8a23011a0ef401884650f8e146423b9253231e0d148c4917b0a9e03ba235c22f10021e54525858f0e923092232c0370056113e272855924522a2c169c1730fe100c604680370056288c01882d31532113c05fc0bf004a3ba477184371dbd0b4e0188a99011a00dc01582d3089f02245a642d3805602341de844f006200dc511814b110e0b4c23280251dd23b947718597088511962ef903885a719343cc82d2889f1464018c03700560ef40468a2316b60c4c4fd83b916f212dc00085850aaa10cc3f883fb075e0ed4018847b0d6e247c07c828d0e76113c82485811f05113e0a5896a888f00846c943bd9dae00746e44207843e15a20efcee1065e364a046c08d0e7600dc0158a23098225ec59682070bda)) (q (ReplayFast.packedGroup 6 0xfe600e8df885a7020416986d3070b109c1758645099a0e7405d844085a702042138029003a2b5471f41898f7a1f8c0cb84f504c1020604082c900060004266836d03110ad60f282b507a90b260018001099a32b45ed9229084a0b24298856507f10ad610f84090dc5062638b8cad2452062421984150b1a21a42cf418988de48746568988827b09a42934081810202ac095408181560624014813d031200a446e818915aa00a41b682b51e0e3d3c7a485eb0c8a00347a6803f01010ad6014818915aa0b4c15a8645004600a42f5836d21ae003401f802b05aa461c4ec852321a904f609e8ef285a7008c86c418995aa00a40c4909720e2427405585eb06da003401f802b05aa48a416988f314ed06260558188857f17ac443418980520afc56a836d0c8a00340c490ff21f243f42f588c10fd606fc3b5819703fa2f6c91488610919062601f802b00520e140c48f4f1e921ddc2f5895b1e95062601484cd195a2f6c914877713120e8423981890b310e1688e91210eee17ac16a9187223d0afe055836d15ad06263f2876b003a142c1358e3a82eb3c1c07a8ef2827b008c832411184da41a207dcf8704d63e82068c11101f50206504802a80cf0b5428a8806805311240148067035a020426680ab2292062426691490156194c0ba85250fba11d41c280d081031ddc2ac83c701f615ec2ac81c3005206b41e382bf1e5e3cd47998f151e621cb414a80811e5a04f491485831db10afe2bd855903860afa2c1c409154d15661e3811100ce4684073864d078e31f42669229073a32b4187854f931e153a088c4cd131e0442068c015021a0344272c1a9126206aa1afc019041a131408a85fb04aa253a07dc0ab099a32b45ed9229022213941af8b330b1a15644b080fa8a9f153c33987dc8a9f00fc563820d030a231c56244dd841a1ecc08a42bb8c7a25b2033cad500cd0a962f685ef227d019e3bb806683870f1c2a7414d8a020be2063c5ed0bde429a033c4490b0600a40d683c7018e0db426680ab195a2f6c914898908662ccc20a858d14ee03ec15d82a506960d3c3948b130bf217ec033882a818f160c014814d0af63c8c78e8f251dda3c840e185ef018e27920a6c58300520f1c266898f0222008c26e802917b60e842ed81c3029a09ac0cc87b92312216c9298d350bde3db20a6cf31029a3daa2edc0291ebe3d844108f5c8b0700a40d683c7099a48a45ad8409061e04f401585830da245cc15f851521d9160e0149229078e133465684330b1a29dc14680230a9e45f415f82d51e690c3e91484d9015613341b6863d084621c446287890bf20c3c4af84148a9f17bc29d4111a4522f6c05584cd09ca0d7c3ee8559150e153c088457b804600a21e0c3c10355159627d87dc8a370f944d04497837a06e414681bf034100a656a802880c717b44ad4029889200a40318079078e110691484cd195a02ac23584331312163422083770b3d01e63bb81e306da042c10685c5162617ec2fe856500f2299c394410b841a1554117894d12aa1b6a014cad50892160c0318f0b02163c4428d8f03003215ec3268497005115ee78985ef1e1e1ae42bd458388922b54031801d1bfa1ddc00e8e031c021ae42a4857ba45210245ed83a10dce45cc8c0885b0a020f8c2e88965082915262f78e0486c717b4786410b95aa112408582839e220074701414d8bde0afa085c37b0a360a0c05584cd0fd61dac0858f011e063bac3b48d970d3e3c3a085c2830fd61f9428d8063003a1ddc6ee8df306c6380414386b9015613341358b4b051a29dc07e814d02162bec3478af486c713346fa80170d4226dc1b1921c8a370afc1bdc5ef0f6d0afe2e0916b102213341ce9229074210241bd82bf07a5018e1e38063076e236403183c70a360ede0eb83b722a206e42dc80150b062e64914877715161b344fe86210bc1146e1c280630a361abc4b8451b8892018c914840917b60e8426c80ab099a0f1c2a4851b003a3c4c76a8185135a398c41183e51745146e2048e031c0a371c553820d0a3637fa2a4d2290eee136405584cd0af5146e46288710845018e1c280628873152430743c988720f221bbccad06ed0c261b98308854f0fd43c0407d87ea01f2069c03901a50a5e153829687db0b1440242c9859248a2046c08d12350d461f68350889f29d453c43f387ea18021edc3f307b50b1e2f78a3681eb064407a40db8146036a0a4c2c702910dde051879e85070a0c1bb83c70883133490e839d06be113a1bbc06311050a0e1418063078e0c9626687d124390a0e03187170ca211ac44141c185aa222c4d640cb88822de2031c1c100c60f1c26680ab0e2e48741ce8cad108e194420483a10a3604f44c48433005610542c6859f08f6209c07d810d051a0a0c06582a5064a18dc2ed8f0106ee42e22edc7d320d609ac871451b899a0e741d0921d0812136403184230a363c4c78185ef139e30f4731451b80c6235c266921d0812211c03183c70a3600ac60182d5135a20a400e917b1bba460c700451b899a02ac26c921d084621c4423851b0f55114e2f785ed21c10dde2f790a9216642dc20986e30c12087c3068e9080c707041db83c706e2018c01584cd015648741ce8cad066610241d080bb0fe226241bb882703161054146813f08f60f1c3e98f350a76273c73840bb845e347c4a685db0175) (q (ReplayFast.packedGroup 6 0x1cb4460850f0aea1ba42ee8936865f0b6c671899d005200cc3b0832f0bda162400e82111ec516261088636865f1d8436983c706da31b40158955065e00742ed8ecc865f0db46d38dbf1ca604fc2c441db865e183c19782d705b60f1c4ad85cf03b6255405d8aab0055076e16b832f05b6256c2e783c718da00ac00e803f0a56116c79a8f2f03b63cca2e7c7610dbd0cbe16d83c7065e387c4aa802b06da08c4636826b0bde1714710864b1c490cbe16d836d0bda256c71092171c4a143c2f685c122d6285c6cd42d785ae0cbc2e782db119600a4019836d038e1a54258801d1d7a3c3c09f92171cc613d478945cf865e0b5c246c01d1e050cbe16b8dfd1bea380c16d832f0bde38143b08e01125a1232197c5c1060e35f41f2853d0c4611ec2418e05006a3802183c02900660db409f893f1b610b5e16d830719c626740148033065e173c16b85ed0bde0f1c00e853b0ec23d8a2e7c3c706da31b42e0802b236a00744aa8225096e09d42e785db827e11ae2e086e107ca176a197c2db060e338c197863705af08bc68f82d7049e163c23581f50dfa039a31bc5ed0bde394c3b08e568c0f0db401d813f0aaa36f2197c2db060e338c4ce802900660f1c1b68c6d0b8200ac8da8955044a12dc13a832f027e153e2e086e107ca153a197cdbd065e370a183c2db060e181c307c5ef0bda00747978f3504621d841358f308c0f0f1c63685c10fd600ac8da801d0ed625547968abd044a07f425b80d504ea3cd2183c3070bde17b47128e1f04621d841358e20860f0f1c6cd82db18da256c0158e2112aa089470f84ab1332389428083068bc300bc54e45db9cde1d84738402d84d2121401645cf9d9a1d8476845898bda104c304839f0a9f362c3b08d8e8853387c4ce8dbc865f17b4197899d19c61d846df432f910e36d216dc029146a032e065801f065e032e16d80290852153c0658a290b0715542c0c0010771032e2a782db078e2d6c5bc858513f60ecc014836d14b6032c219838715ba28e42bdc66b0b890fee1b691e70ec20fea2a7c4290052153c2c18a288acb18f445e88c48a9f00a42a790bd0066162401490db0bda170437083e51d2e178413485ce8a9f00a42bd82db0aca230c2c080330b1200fc22d852b0a9d16060148f2a8acb15ec2c085db0aca15ec16d80290066162401f845b0a563d4c7ab81db825e230411681db0511176e0148f588b0300a43b08f5300c63d522bdc01d08530b6c1e380291bf6160401483b9000215547218b5b16f2161425b89fb06da032c2198add14721adc03592171c8e017472442db85b60ef600f832f80521bea16dc02914560b6c1978955045e347c4a6879505420d5c525824f13260ef2197c57b0bb60cbc21485db803a15ee16d881b0052390c01485ed05b616044438dbb07260f8601f80a509c10b6e01482db145215ec16d802907c208bc68f84c912f625343ca828d049e07d416582610fb600748c48f510d3e3d521f0c57b05b60074197c3c700520db47a88f530bda167c1978ec71eaa005c2549217071a0f8c1f0803f0bb613822bdc2db005228a42bd858392aa0bac2c4457b85b60074214c02906da3cac7a980330bda160c28d813f1cd90b6e1e380291bf6391c2c0857b007e00ac6d082db1c8613244bd825b1c890b6e214806305b515ee0148555016615ea2c0c0291bf6386c01985810b111786014836d03de3e722edc88710b1171e2a288c485b700a41b68e45242e39220f9c2db03e516062f0802912aa390c20985ed0b0218246c34599882618222c4c0290aca16645158029146a00a41b685890bc239b41f285c71ea2171435685db1ea5171e1f2802906da171c4d78a7b04d620447aa898d0726485c2358f528bc300a46d04589803a00a41b68d8707ca162472085c50db2390c2edc21101111626014836d0b8e0f5c7218231129a08bc13585950f2a3914588858f242e16222ccc0290b3228aa2e7c87b0fad167e0e289a48b3300a42cc8ef5005228ba2ccc03b0aaa0db409f80290b32167c1348c4d1ea5167e0148ec68b3300742c04583805217b44438ec68b0300ec2aa836d027e00a42bdce43013e36ea2b2c0290ab3386c00e8f2a88e7121c239454f8dfe04ba292c2951629148e1f28622891b29ac246450b8826181a27ac5ef099b143c1f2916f183e0652248c95b1e6112364468c4888eb121c2e7447384da0152237c26314a9117624385030b9d11261448441845a2c221ebc41307ad0f868a7876307c21ff48b2442988262a9a0c4c1bf0311105671c85eb1c7d0fe60a38515023d0f2e1ad8f96876f38fc58a8e38870b056c0a043259352383a191d2530646463a187c6bd23990b2606383ca8223114c86985eb21b103ee86185eb217d034607d82690221020639689f4805300a41b6804301560b24006407980861eb41a98327085225f2014c02901a22b5403c85811e0d01e604083b700f10346068802301020c3c1db802907f10c3e1928081099a02ac914839d195a153a11fc3e30bf908963e4921c829b1c340a64081810208940688080844b08fc248839d243a109411242d3883e2fca040c0290102109c1698f19070a276a169c0290102109c1698ef3070a05d478380ab0eee19147a68f4b052a09ac2c8830f08b90e160408ad50709049e00e8de481bb049c06e42d38102109c01482d30046) (ReplayFast.packedGroup 6 0x23439d420785b642520cad1bf23261e6a046c56d0b02092c01f811305b60654046831511ca081c28785ed1b5e378462187bf107a37b455187d7151e0b2c3cd8dee862b044c01f808d05b6154c18a8daf1bc236541f5c4850a150c56287801d1dde3aec2428c43107a20e455191570fae084c06082cb13763bdc3cd88c31df9023600d808c8593081c2b1408d86da02340064195849616040ca8563032a081e00e801f1dd5065616d85ed007e154c28781951b5e1e1c6f68a8f1b2a37bc103812e832b0b6c28785ed007e007475d85570f0e3bec0548a8f0a56116c77e812f162608b4144829b11aa03f425b8275032a20f41f18aa30bf21c3417c424b8b02147c12582c91f1a42541f5907e849714242ed83150b5a092a2edc01b0b9f02a40954509807e079415884510a12006c2c4812b20e6021c8364509862a16b428445cd815216f646a84c7053603f22c4c01b14b21d2a28fc51f0b01158e2b18ddc8a3f15d41ea84250b4216f4544851f09320d622c0c2d706c115d60938ef28adb239c6ef454f80da2d6a1b0cef1003a378a0a8c531128504ee021852b109a14c41b08c6f02a204ec4f58434826704cc23a454580262b5a14cc08b0532089c240450788b61202125c94304260ff4306824b00e1133e5cc804316121a92240cb99089101be00984031216084c306899700dd11e62878639166246ca23ac92303e201f409c843486cb144c16a836487b7133c0458d49141e1ac21d6c5cd08f105a623d85010f1d033e32884cf019e249a090c16902410d1632882a3099e289a183c4bb0d2d0b5e0108c0e82670fd452683db02650a9615287d6856712fc50f42a587fa250c109856d0c0104ce09989228527004c47540db9dfe1cb477e40b9811202e406d428f931a046e8da87b081b726fc1518a688173235415185e90eb10226017801f05b60b5c017c089050600bc05c808905b6036c00e811b005e02e41e383fa8237155c7b640db805e02e404482db078e155c1fd8e5c817302e404480db003a3c4206dc0b90112036c01785ed02361324152411b803a08f47b240db81b6022405c801d05b6260c7b640db811202e44ad801d0ec23da205cc089005e380c05c85ef0bda397411e8e54817302241e38e03005e0b6c636888700560f846e04089805e0a3c5ad8b79081212dc06d80b905b6022408d8306811300bc14780db01720074149808916990a4e443802f0172036c147801d13f63b442ab82da851f0a3c06d829305660b662f78f1285670b6c2e091b50f623c4a147c0db01720a3c1e38887003a0aca147c0db078e0a4c14782b38bde132429d428f81b600bc16d85c1236a153c3d88ed081b70acc06d80b9005e0b6414742ed8d1a266a16cc2db05b216045ad84b70a0e2e2216cc01d05b611d478542b3851e036c05c802f056627ec16c42b381720acc16cc01d1d790ace05c802f05b60f1c00b829307c200ac288826b1e16071c34f8a7f0f7211ec42d83448527007405c428f81b602e43b0826f803a3c3a06dc0b901b609a401782db176a15ac2f68843111e25ec00e826f090e2e2459484b716b60a3a137c2311ec5036e01783c707f602e413780db04d6256c2f6801d051f08c47ad426f81720b6c0e380db04d60eb42b585910596210c437888f051a34d469381bb037a24041d0870d03d20e741cd834d096e27bc4a040db817200bc4bd80db003a3b3206dc97b05b6153c2f680db047b0cbc5a640db803a3d8a05cc02f01b602e42f785ed1c0a395c2c184c88173036c16d85c1231e494c3c891b522f622b48c4826f04d2200c05c806104be066c0df828d051e0a4c11e82ed03762f6470292110a1e0cec13a82b30f0e1204347871b0ea509be16d802f0b8246d42a787b11b85036e01782d901b617b401782db04de37fc3b08e0108ea0aec6fe4475890e09a41e38a7f16521444447802b007e140a137c2690bda0f1c1fd82310ad618dc23a8e4a81b717b416d83c701b636c46ff801713f60f843b08dfd00563804496851114fe11ec94b894b0802151206dc5ed05b60f1c1b683fb12f6171419786371c9624842b5882d1b7a0f1c00b83e10056144453f847b252e036c1f1826e85b30b6c9299189231e45ec2e087910da615d4134880301722ed4030819b04be2f641478293047a0bb490887f318da0b622bac02f05b6153c6d8895b12f636fa2a7c3c709630f843a8432f845e347c3ca824f0b1e1bf40fa402f865e00ba1bdc01f004636a2197c01f05b60b5e011898301ea36aa0edc4830a7900be25881db005e0dec16b4307803a3c4a16bc02900660b6c1b685c10dae121416b801d1d7a04fc78984cd1cc50b5e7028307099a35f2017c4b103b60b5c16d8761065e17b42a7801d1e1e00bc788454f9c06380432d8dfe865f1d84014803305b60f1c1b685c118da1fac197881114d600ac3b5892d01a2035409f81fd1d3217840cb44b183b625c2235c2d5192d0cbe1e38c6d0fd600ac3b58be901a900be258802f1289076e16b82db06da076c671832f08d617142a7801d011302240e1454f86da1714044863688d70cbc16d8ce3133a00a401983c718da17045da802b0dae098c23d854f003a15d42e091b50f6211aa2bac2131381153e4aa85750b12153c2668d768b13153c1cf84cd082636222bad18f115a17048da836d03de181c6e08dc31b7e))))) (q (q (q (ReplayFast.packedGroup 6 0xcf45cd83e10056049c1fd823d0a2226644e2433d8086109c270808d1f210cbe4bd83fb005202bc04682931df23bd477b8efb129a15bc14687c31df90a4e1fd836d00f60cbc2e2407b815e018e04689c4805b00b403d8063041f12640834063805a01ec031818d83ca089c1168577017e4764095801b041e277a03dc02d0052018c0c683fb12f60a4c19e8ec51e963d146cf8f47090e071c2b388db126a01ea149c33d052600746dc433d87f602e2149c26912f60fec014801d1c6e38ec71a84870ad6223c594875a831b00b40c681ad0ec216ec102c0291e963ca46718f44831b00b43b081ad003a16ec078c0291c3238d46718e3a805b018c01680f1031a3b0c10282931cd108162bb8edb13923ce402182690faa1e448cb847b090e19f20c6c4e3031a27242bb89f7008625ec307801d1c52373420d87d481e300b4078818d00de39a2078c063040a00b419e8f391d863cdc134897b1e7e03c4118802b1e7a00fc39f433d867a138e13489f6867b27dc4bd81c4863f00ac311801d054738a43fb8e2c838b183c1188623054600ac06a81fd003a066c0e28e2c854703c44bc4205934600b20c6c01d06d615146c14173806a19ec23d82cb109503c628884e2805b018c01682a3139227e4079892a805b0a8c03191a1031a27e40b9802d01e2341c00e803b1c5238bc242850310260cf41be40f182e627e40168657050e0d1c078402d9e723674734802d00761f52078c48904d2007411880b701e238b20b9c9f902e606341f28205005603540fe8587125508161348737090a24aa0b9c533031a09a439b847b136600d44f140f380860c7a075c04304d615ac421881301d63ddc80f8bb9205d03ae32b8347050e09ac0758fb90d024442075c657050e09ac07580f31f7d03c62098ae280c71644078801706d6018c4fd897b09c204fc1f0812b040a0a3405c81731d6d164602280f1002e018c4fd897b09c20f8409580b9040a0a344e8817393f609ac0b98591003a071c7a34205837624040f6c3ed03d105ce4fd826b0ad6223c4378231059238dc2b78e3d11f61ae469383a10baa1c340df85fb03da06e20abc2db0c8a3d12031c0f100c6005c095818c80c70f1c07891a112560f84015806302ae0dac31c406384d608c4303806282af00c479f406384d608c40318f3c81e346840b980f106da04fc0ab8cf919c60db409f8205048a28746c5420582120224735801d1b09055e1b6813f05b6194c75a40f192560a8c078836f0bd103c6683820f027e170c0788157031b389c00e8f3682af083c06c802b040a055c79e8f3f067a06320abc0d9041e081432840d9841e003c3bd80d502ae08b411387e910fe0362328c02b0c0f1444173c01d0533266471640f184d6120c2b58843111e119c69685010e1a1c24173802b053214440784205840a08bc240879482e746840b986070ca2194c4518f288ca31944329c0bf03ca15dc8ec81e5044e08b402185c9104919463288f4519c61d847a546518ca200743b08e3a8ca3338c322c01d1c69181e15186071e723cdc05e836f242e3cfa303c6230c0e0dbc31cd2170c1d18de518850681e344ac13584830ad6210c44789691a5a1994386868d01e1181e05e897882e705cc0d685bb821200ba0b9d1a102e510c600e83d71c5905ce0b982a3906e3c9a0b9c2a3078e05cc015877b045e10c479e85ed12b60cdc79f4431803a19dc716417387ca05cc79c85110a32471c5568f3e82e716ec0b9822f100217240dc84310c0e002490b4607846209ac30745bb8c0e0f9400e818d1c510a8e1e382a31e723c9c1f2881b0eb23cf40df85ed0b7600ac01f80d505ce07f40cb87bd0efa45ac029915d07a116ee0c68f3c854720dc1e382a300561dec06a822f03fa00747168759079e06fc2dd434384c615aa151c11301160a8c3ac82270a1a0b141a181e88a6714cc4e4802a8c470074713460f803a38ba303c01d1c5917a609f8d068bc30b2c34345dd901229ea1c2c52106d20e122edc5110a31168e89485ed22710b0e32580350e3a0b0c2d54563a11a158c04644f1935644ba1f9c197148e066a092c3f3024a2b7a184c47b006a0c22075c0eb0e1e13c20c1c18310c916267d388db21d5160604690828ac702bc427451f853e0402103c20720e5142e8b591b5116226b2278c56b012d015e25d805689af08642fe418b8b4616b426b818a88d717b4832408d8c0602321a2c0ab1a91045e0558344811b045c8d0808c84970fd40ff4117822e15b20a8c01d1bbd045e2c0808d08d6045c16d85ed0ec2240c0a88413049636bc6f089951b8a14f40948d7a849717b416d801d02a31d8448183491ddd045e2c0846b05b617b4046815112f6092c00e8daf1bd221446f6848713361d9445480550d6e0a3425b81171bdd092e2b7824a88d71604046846b0aea010c380858888d7160423586a31bc911ae00e86a31de50fee35183fa859313c412a8b1284973aec77d8ef708e63bf20a8c3c716b62de42c284330ec228e2046c2d7011a00a41b0413b815a00a40a8813a82cb2d4c0b2408d8ada1604046824b0fea081c2a982c90056142c00e8de508d61422285c02b1de60c5623582b08497092c51a42b187263bf2125c08d0b02154c12582c905aa144c02181e50562087c204879d173a0db440e8315003a14261c98dee862b3bec3d48efc8497) (ReplayFast.packedGroup 6 0x38620c3c0830052061c16d8644830f020c0a5802d030e007405c8e39038b25541178d1f0f2a0d3c1ec41878c06089425b801d0c0606b40b080b901e238fc8a7918f176a22a4551883f04c611ec5cf8a8f1c7a1cb41db805d052e1adc49b86ea810700a401684270106061c455801d0052392415a83331c8d061e041814b005a061c0ed801d084e338c72981e5038a0f520edc4271191061e0c381db0666338c0f283d5003a0ad40e28e5883b7338c0f283d5003a396c0e2c425044e0686169818d89b212041ac872707de2fb20c3c01d1c4a0ad40e24083829600b4041409d8bd617048a78bb50dae2774132826708fe11f430c861b0eae0272041c083003a00a42138e491c860ad42f58e470bc6256c7224083803a020a0c0c5eb12b5020e2138029010610a470f8033017a394c0abc3d5084a0794113822d02ad020e041836d1c3a394405e82b51c9a1ea4727408387aa10240f2821f031a17048a7895b176a1dfc4ee826504ce186430d87570c6618c40d082b50e5e1cc40e286d708fe11f45958181030e020a0e2c1091c4506865fc8e251cb61b5c2f1847f08fa397439a87330f5d06361ea842503ca089c11680290bd638944ce8033017a370c72d815782ae05f429585b30b7a0a220abc5e307aa109420f81e5044e08b41bb85c9098e24a4144835907de129c372414b8296055c5ad8b790b0a0db42c1804b08660ebc2bd83b482af052c0148157029600b400e80b9031a054471c418d82c202e471f88871b720f8401582d50a26461c4ec8e3b151e38f20b0c5eb0bda38fa0a8c955072613220a5c54f005a04be21382c906da0fd417e8adf097a1e02094c0291779049e2118910822729ac09340138026205207bc3f50ab903867978ce31ec5016e199802e80a309b445a404b805227ec5ad8b7914721be2016c02d0232012c016802900a2016c03dcf1b010e3c5202dc029003a38340438e0680a3012c49e8313001600b4175921700b60144776405b809600b4175893d0e0600a403d8bbc809700b408c802d0096194c02d8f1501c23c7407b82111e3d03de78a8f190bda3c640148f1b18da1704015871902523992070c36d242e366477681c700523c6c7908483174a2ac4791405b8ca600a402d80e121ee03dc108910281ef00a4873836d082617b48c086090b8a0f8c55c8e9e81c3016c108810900b61d8432980e1005600fc3bd822d044e2e6426c8481061a1b341c28179076a0d62070c01d1c16381c7078e110a22196202dc029177a1d84084865300b600ac4aa822501ee0a6c0dd81bf01c241d48368ddf20ee32f483c40f78ef6089c116830d03d203dc0dd40e192aa1dec11680d503fa089c4f0852b05120a6c0dd81bf032e1dac00e832480b7054403d8113005215541178d1f000200ec3ca81bf049e0d5c525858f045626c40fa878d0de617fc1f1816500b6053c07081e1096e1624184889e824f0074708404b805a15b41fd897b00961a8c11e80519e3a36640e38f1900523c6c78f85ed135231b43b5802b03320f842a0404b87f600a4107804b21ee08f44bd8029220a0fec88180510ade441a028c5ed0052440470681c706da06840288497051a3eb411381bb002e04fc1f081ec80970fec11e820f07f625ec03d802b07c203540fe83f32312494c02589e080f72784636804b8bda1dba016c02d009601ec175856280f7000c003802914b201ec17580eb8146160203dc2eb00f63be4051808c80f70bac014893d040e0a4c5cd83e1005622843fb8782809700b403d91a1009603ac1758127025e021c88785ed222904be89285ed2261049e09387ea81d71a2402585730aee33a4003812f010e44cc75480eb13d904be003911702963a94075c0af108203aa093c75504d2052c04389ec80f700b4055802d127a012c00582eb024e3cdc79e85ed242e01ea093c12700de0bac7538ead0bda04ba093c00b23ce0bac0b081270fd626043074161866e0c7a093c2eb0b4609ac31181c5024d04be17587eb0eaa09a43118127803a0a8c45f407b92b63cfa025c00b23ce000c003802914b2022403d804b00f6001c014800314b2156403d8007025e089c116800b242e00a40018a59024e3cc413582a51462399c2bb82891db22ebc0518ec1068e0584340412781460bac00591e7000e04bc11680bf0e9a01ec90b802900062964143801d00520d1c0978db5108a387c710848715e6256c3028aed0c6e2c2a03dc02900f6055c00591e701120c4c90b807b000e049c7a68f471e9609ac2b580b3111e22d476241278146002c8f380890626485c03d8007003a36e44228e3d1c76117471b407b8b420f5408383b114d900b6016836106da0cbc03d818d1d7604fc73086531de6049c4aa8ef90bda076c084833683b73bbc0148ef503b63bea093cef300523bd4777802b0a22049a0c6c32f00520db43298207173604fc19e8955005600746f28d7b1bc2144428c818c867b0db43298b9b027e00746f28d7b1bc237ac1e788231052455c41f8571031b1d846f6407b865e00a4057808d00f63bd477785691de63be44aa8555005600ec2888e61024f14643b08efa80f702bc1978029031a081c03d89550aaa00ac01d81270a221d844818467003a20e46bd885110ad0cbe01483fb065e0cf4103841b1d763bcc1f0802b18da17b411e8ef8883700a4197833d040e)) (q (ReplayFast.packedGroup 6 0xbc025802d1e8601ec03f8ec3010200fc02d8ec281033cdc2f7802b05aa145409e87e30fbe45ac55183d30dde1024527872b1e82059c0408f3c80ff01ec017802d00963d0c03f80a7012614c40414093805e012c016807b00fe029c7a18edb05aa010c05c8f3d010614044ec83db1e81020e02180b91e7a1f3c067858b08123cfc2218f4080ff3d0c761826900fe04f412e8edb051a253409d407f80863d0c3ed917b2312066c0fe8a49181a3cf203dc02d005e012c03d807f1e72024c017802d00963d0c79b80dd07c2020a049c02d005e012c03d807f1e6e3d0c015809301bb034c734409381263cf416a85ef11e62532049c2d51e72143c4ec8f4101261d640df80dd02e23cfa06ec50f0bde09ac32f87bb0331024e79c80838a463c9a03fcec31e6e3d0c2f7888680f700b4017804b1e7201ec76180831e86037476d807f014a010c1b78c3518720f8479380bd1e7e1ea47a0872d24a6453c8c489dd01260b2c16682d105ee0d4c10f81fd0dc6185c0cd8197081210ec121826504b20aac58a84b91655024e3018043012645f4280828d0f9e31cc21a858d11bd037679c8f430a260b5403f809393b23d04021836f0f523cfc05e80591e4d020e7a185eb00ff020c79e407b9e86010c02dc0f101263cf2025c04b06e2016c01780dd00f601fc1a0807f003a360c2f780e1007e0f842aa8e170b3238b2070c02b0a2a0a64118880b04d638ba03fc01d1b6e09a411882bf1c59019e1298162809700b4017805b00960374089803f005603844a6828d038201fc03341138aaa0386070897881a7003c01d845b04261f5c06986a70d3903c6134823081c3143c17340dd80b600bc31140cf8c9a0eb43c740bb8e92021c7dc40b9845e29244a68d1f07ee0bda02dc02f0ae6016a04ec22f1492178417b405b80b600bc03d809d003a38bc04181811c590276405897880b700bc03d805b013a020c00e8e2d1c2e17ac04387ef231e1e948da917b099e2e64090822d044e37342958288813b020c021809d00b227da04ec04300d71f548da806a812709a404e405b80f6016c017802d012502762f583228127024c04e8083008600747148e2d1b6e17ac053914f231e2a8c8bd812b061e033c131826b1c6238bc326849b019a0534341409d815e006c00e812b015638a2049c083008600740998e2880f700bc016804a80b700bc016804b00b601ea041c0430aa901ee00e80430aaa385c0798db7017a38bc021808706de38b42f5845b0b821fac8a787a90f4a46d43f289dd1c620c3c13181211b9a14ac049847b0f2a087c116812d0512102446a85c901ba1f3a02dc02d005e012c00e805a80d70fd40218a5f151207c4280843508ce11ec1a8405b8086016c1ad80b31b6d016e02185eb0aaa38b2025c01d1c6500be017802906da00b40258f251e36016c78c806b00f63c54041802f009600b4792805b1e3200a40358f150bde133478d40839cca04fc43c8ebe80d700bc025802d00b63c640148f1b1e4a155c025802f005a016c7928f1900523c6c14781511e3d016e79284271e3e1a8c15a81091e45012e035809d009600bc1b6805b010e020c01d813f0aaa00747058db307d6383a041c02f0105016e025809d00b600bc3f6802f003a155c705409d80b6012c017801d084e383c15a83331c25016e02d806b805200bc5de405b805a00bc025805b00d5020e00e8e0b09ea35fa035c06b003a0544707406b8956278202dc12900b600742138e0f0bd60ad42e08e130bc6044a02dc12f0fd9012e016802f003a3852017c02d0106027402580b900b60384035836d035a02ec01785ef0f52052a05dc06b133a00a40198f491d8a25544a6855501e208c4015828d00021e9436b826305aa14a418b405b809606b402d8f290b063d2205cc09d017207147a4404b8176012c07085eb00d60db40a587a900d617ac0a5808903b23d320a5cce3133a00a4019837306da081476684cd027e39ba070c1ad00b63d3a025c0bb009601ae01482db1e89012e30180e10bd6012c0a5806b0d86226479483b5096e10f413a8a030686210a0a5c0891e5227ec4438ec4809706b4025805b1e5103860d68f351e9e012c0b8802e8177180c01482c901723d147a78d9f1e8e17ac4ad88870b821fac8c78f4b1d8a20443b58abd03fa02ec794823f14f502ee2f584a907c200ac16a8513117227643248f4c813b00a421380bb06e602747a980e103ca0f5411384250342109c01480331ea62674765837302ae038204ec0bb013a00a40a58f59056a0ccc7ab414b82960ad41998ce307aa10940f2822705a606347b4414b99c60f5421281e5044e0b4c0c68f6a813b00a404e8f590bd60ad47ab85e312b63d5204ec3d50812079410f837302960ad40848f5f189602720a5cce3133a00a401983731da2055c7b540bb884e02ec3518f2e8177052c79a85eb0175052e2a7812e81770ad479985e30921020e016814b0106061c0ed801d0175048616a8513173e048413040f1845e253468f828d031102ee0d681e900b600a41b680f11c7238d44aa894d0f5200ac05d828d073a12dc18b41db805a020c0c381db029600740d6816103d2016c07881ed066638f20f6c0291c6a07663f788c10fd62ed436b81bf03b21dac131847b032e12040fe872516ee17642fd41e9835a016c71f41db8296020c00e81ad0b76) (q (ReplayFast.packedGroup 6 0x6c6242833b085a49520d0ceab00aa3ac20ccc1870a99047e0a38511023d065e20084a30719063e3258984831b0fd411041898002000c20c4187829e157a0c1c02308ca01820c0c54b0815035e09480d681bf005413b80de82f300544eb4175807e12fc06d416f802a09dc1f681a882db25d40b1c647129e16bc4708a8281b707ec06d81f682af120c0d84133804e04ca0a8c087025505360118d98827f15e4503809881af00dc06b813f002a052c1b6832113ae13ac011801f102e369c2ed8d92829701ec282414982ee04020a1c215034d04fe05180150256167206bc6ab004e04fc0c280d70642282c00a89d700463cfc2ed8eda827f009c0518015003e04ac713410784320f0206bc07b2395027e7a284831e5101ee03d80f5014a15fc03d80eb01ae041c04f40d7802e127c4a5409f81d6005c06b809f0046007c2ce80e10bda369206bc0d7052a252452a40d786f615bc03d407581ae094c03a413b84320772099c02907d104be16388890a4d01ee03d8129805203aa03dc07b064201ec0d68129002e04544eb8a5518fa061410683ed12ea063c0f3412993f603aa03dc07b025104b621380ea8253167401b80dd0bde12c40754125817232a206fc10d01bd032601380c88237049c1e141138d6e1a12078c0231b3d029e254885f03a21aec435827f026217dc05340eb804613a2070cc0b024e2d4c4a540dd8046007c6d540db84060b8414440d986aa0e12069c0011785033e00c8396819b0bc421c40cb8052081a063c02d02e902260c88088817306440654033805200ca059c1910059029e27c8148814b029401686c0814b008c016894681430db40ef409f8802129494b406d884e0bf403682a716b6113c01783570ed902768c788a910c618ec25b816e812717f431f86211621020620284d90b8d016e21b8d9e805f2b7c09c8124805b00bc16b802c8097070c29d85eb1e9100f63178366805f00b4040805b005e012c01e802d0126202c04e80211b42366c6d585ef0a1e22cc6d4809f1036369204fcdab0bde2a6c43c8d7701a6364204ec0211b42366c043803f0ef608bc6d2840d0bda18241ad8d7701b23642049c05b005e012c01e8093015a293444d8501005a00842aa8a431b49024e02d802f009600b44bd80211b4236ac2f7850f116605c46d4405b8096202c02d803d007e00bc04985551e91024e01e802f005a008401f80b91b49016e049802f009600b402d85e300fd016e017803d005a016c052809d00fe463c44a866f004200fc301838f1b5636a418388b3051a14043e78c73086a05e446f409d805e0274016405b807e02741ad805a813b17ac0314093805e00f4016857700fd012e016803d005e012c041807f013a00840498da4813b09ac2f692532312066c0fe802101aa06046d54093807e0282025c03d005a012c4e68531071e2a2429589590082116c295853118e61f3c056850701721f843ca84350bf627ac0f581428097012c01e802d005e01042bb8083185e027404986dd0cdd024e79a86131e5d012e016803d00820e3c07b804b08e900f601e802d010300bc03ec0211b31012e491807d0c8218f43108794807b00b412b803d005a012c04980250102029c0108da51016027a053c02105aa36946d08d9f129a142c30a4081804a0b5405380808127012c16a803d005a010c2aa802501264534053c0a70bd6461c0108da7019a0f6c28089d91b51024e016914d06de0b5401685eb230e00846d08da706ca1ea46d4404b805a01ac017804b005a468404080930c9645342368554813f096c6d34093a29a096c041c0211b4d020603f8a430a2219ba03fc0211b3d012e01e802d005e01ac03d80210096366c05e82451b4d01ee02180b2807b00f4016802f00b500f601e802d04d201ec2aa894d00860a34015825d05aa009401087e3102e0fe46cf407b804a00846c98da5027a17ac8c2403d805a00f4035c02500c700846d5403d805a00bc02d80f1005e00b401e805b8042364201ec02f005a00f402580211b3e027c6d2404b80421a246d0403d805e00b4223802f005a00f40108d9f1b4a05b428885ed1b361e1c4bd8da6807b0e3c02180f3004201ac6cd402f804a00b60178361005e15b402d802f06da00b40f780390aaa012a016c02f007a00a401687f50056081c03d805b007615540318ef3062a3be2031c02f00b600ec2aa836d03be018a01ec05b005e01fc111803d005215a4777808d001e296203fc029044600f42138063001e11c452c80ea80b700bc03d805b084e01fc2ba405b80f6016c017802d01060b6c063808107c2024c00e8e61099a3bba049cd7b099a3782040c2db023622bc3f1850f018e0f1c01582d50dde098414681bd043e020400e8ef90726036a040cd951bd6104c0404083805e020c2ba81e5044e08b41ea852b0b661734144408380f600bc2ba802903ca0f5410f84090102007477a85691da6144c16a879d056102060148de71bd6371428982d50f3a142202dc02f011a016c154807b00ff17bc16d83c7129a25541468183005501ee016802f0aa5016e017804b084e15d2025c08d055100be0178119005e012c03d805b005a3d0c03f8f370102029c2f7837106820f847348f2701060af479f4083807e15540c08f3c810300ac79b8f430a2a0b5404082311016137a040cf431e7a27645278f4080b7) (ReplayFast.packedGroup 6 0x1e633c83de807b02cc46c8211032200f403c8a8f021e02d405f80ed0ade044408980d1003a1ce407141139bf236c46cb8e011c0a104c28787c0817f064401e810f016a01e4076856f002e044405f80d1003a11e478940ed80f200f41b691e7007a043c0c880b500f22a3c089826f091a1edc0c880b501da0342089cdf51bf238140768e00821f01e401e86a300522a3c515810f12e22a3c05e826e821f37d405e8e0081c73af42cf8f0a817f37e46cb84ab1c0902d601482db219d00f65508013802602fc03c866d002601e401e90c50bce010c191826b0bc6432a01ec013021e00f42f580e2807b010c03c83230bc600845ac4013954201e409c8013007a15bc85d403d80f204e400985ed007a0f5c782403d87c60f9474a87d7087e0542009c03d081a17b41e38191002617048b58881005602a41dd8246807b2f5c08985ed0b8245ac20683c7032246048b983e30a0200f4123802b016a42f43458e9682a30ce4865403d842618342fe821f007904e6550807908a604e42e0916b02a243342878a171e09054626a80e28027009400986c51e1104e609c90c7068a14044cc8f0482732f34089c3bb068901e60c8802d00f2236205fc957218901e605f80790112064401681039bf2034600e8f06809b009420e4013979a02ac0c8804d16de00ec00980d106450136055840d0b8245ac3f587e50ed61e4c0c8802516da0f4c1f185010b4e0344030825f03360c8c14682cb03fa013401f81f50a1a040c75e410f804a3c1a05fc191005a236402cc191005a01641108078812f36c4702813d1b8d01e60c8802d01f5016603c8043012e0164658847705f9016602c807100f2064401680430796064400d8150812f016403c8191005a010c05f804306b6025a05fc35b1f31025e0108db080b30644016804300b2025c11880bf080e06b204bc191005a025c07dc1b701e710747824097832200b41088079032200b404b87b70506010c02c8191005a2b0c0ed925322ae03cc28080fb12e103ce92991890e5a269c079867481f7028c3e78a890b660f8c364810f098e13fa079c263231e22b444a872d134e46cc17c829708f61c340898692812f064401687b70a260b544ec828280f30644016820500f245d2038c60d0f160ff44a191f10ab611440384079832200b4102807901f6025c3448bcc812f1a248634079832200b404b80790e02088c07940798e02084c1fe817f00f1025e0c8802d040a08fc22f8043012e07c44918cb101f6147421a83f50b6a04e41a883cd095d03ee0c8802d040a08aa04bc191005a081411f845f008603cc2bb8a31012e192c01a871d05e611ec24784ad04c60a042d2834d0a861d342808c310e0903ce07d80f3040d08fe115823180860164118823d998242ea118c0bd048a3c3c01290ca84572a842f580e3219908160c8802d040a2362113c01d1e0108160148191005a08145154225803a37ea110c029145502fe05f84c080db168403681f10b560bf2102c191005a081410ac7b70bd608465818f0c840f3e7c2f58fa4840b1a8c1b7921703b7064401681ad92e202f406bc26f1c01025e0c8804301a21e5c06b87d50a061e4404b8e93232e3fea06bcfa1017a3e5a066c0c9011a2f54064c0d70382032410687ad01d6109c0d68353064e033406b880b036208d41268ac507c60f74011801f0a0a00dc6d28dab090a17ac92a41b1841a0f741a987ad00860eac179824d04f21bb20ccc463065631aa064c0d7038216740648199019a1abc1de850506da485c0c28023003e36ac24285ef0a1e2a5441e876307a235da0ccc185019200a406681ad041a2a3c0c18001003207e40c782cb0332007c01480230362366c1f281db0bde36aa0edd255233a121472341b19b1e29f46c64199803e35fc7068e070a4638520c1c20d022a275c0d58c7f04aa09f41a7824907220ba441d41698c82079a064c1850d36032406680d7023e0324013862d147a0f940b481db036232820b4cc7d019a076c92a816922c9047e1068035033231f410683ab092a21d42a640c98b3a0064066820508be009c52a89d704c634c40c1811f059619ec01180c905aa3b6a08fc25f00461f8c08f8eda830700640c189d4840b0064066802718fa205465040cd81ae03340e041c5841a00643578a55038a1a420f6ca8105dd033606681ad03da109c10681ef8f5a0d4c1938235049228fa0f6c0cd004e360410683530596010c0c68d3103ca472a0f5c863063a097a0f4c2c503490796244815584da05520eec20d00f103360c280cd0b39055629f825f0e1a1f8c3858a82819b0334099c023082103360aa81330b3608340ee8023003e00dc6cd848704da0f9428c873706fa204c40787e510c6033458741dd8266035c1f38ca90676007c70385190a22385406a8dc88307007c011881682ab006406b81ad02a9033614880cd04bd05561068a55022a033c5408877050a299c18585fb0c7a079a066c0cd0ccd04ce0aa8132825f098c1f1812e82ab055401480271b0105561b8919f02aa09b40148a4f004e060c0edc5ef0191019e00880e5043a100c033890a838b071463f41d9a3ce3d020e8c48b1b5507161ae887709c90556014815483870a2432084d6828717ec379862a81d300440a140498e821ad2023cb0101d2011c024402f87ea00bc1c687750be90706011801f1b21)))) (q (q (ReplayFast.packedGroup 6 0x7c2063c0cf0146031c089840301f20444016816f024f078c29c8243045a20ea067c0cf024e044400c811306d6083490b8214819f049c088811302ea25ec10d80cf02350446085811102c5049e0858111005a058a089c0ed003e044c08880bf027603b2089c02d0032044c0ba821b03560bfc08dc22f1075044e00c85b90222031c1ff811506be31f452a823706160e2c48a83c3053e1ed2088c0c707fe100405f811b0226042c088802d1476039c164835f041a295433889748227031c20083ff0236049c064807b01ea02340894127818e10041ff811b017e03e40b48189033a062c00c86af07160d7c63e8a55024e331c3e587dc833b13440164189818e10041ff811b06fe0e041d8803506b2134c0c4802d0f9a48742c68a55175e067410a80a30a3e081a0c5c46b20cd062605f80c708020ffc08d818381da00741b18f0682d3031c20083ff023600f2093c4d324160e6466389ca8237038409383810965031e1b580bf01da031c47f8387252e05a40168183006a479c0c4802918160ecc1d88287024e046c39081fd0bf218bc085818b014a0fcc04487b90f0a42c485b85172169062e0e790651f36434486a90cf04e2071c2438a508313031c47f8183005a062407a81628313031c47f802d01da042c01090628307031c47f802d017e03b4085824c82d3031c94b88ff02d2042c0c14169818e23fc01640c78216031c0168169017e05f606880ec818f031c54641698bde031c085802d0f6d04ee0108252818f268c1b5813b021603e40b480c7242e479c0d880010006005c1188a5d069a05f425784f709da1f720beca5d01f200b4076817d0312062a0d8c10b0276031c0b4802d03ba2d341c484f3036e06c20eec36b242e479c07682bb02a906c61c4836b23ce06c41e141b788b2113437841b1805a03b40c4c0a50112089a08dc5fd0c0218fc390811a82d304ec00c8135041a2b1408a8a81118a05a2063c13b021602fc07680c7003204d401090c501c2158454140c781da02fc063413b821602fc09d84c5005a088209dc10b098a06da09ac1750436270a05fc13b026a04ec05f822301f2077209dc0bf01f204ec0fd40bf817e02140c48228817f021401e80bf041a029205fc1890d12010c1b780bf153e06c40f741e9858207a20c4c04301f200b40c48c7d041a0a6c572850d03ed05d657c880105120a6c0ba4215950206ac2dc8877050a1c8c4a94211853608420bac801122a06ea07cc1750aee03b400f80ed02ea03e40168167042905d6076801f01f2029407680f9005a093407680f902ea031e00e80c682eb05d407c802d045708ac0b1423580423c120bac0ed01f200b41134135814a03b400f803c81f303e409a820d1375058e0aa80ec826b03e4064852b041a05d406a821481fb07fc1ff82c281f300fc0b181d501f2032410680d504a903e607c8015062103e60b181d505720b1411a8427031a032405480ed041a2ec407c80fd03f2219c25b813508422a2426183e3091a03b40108771218d08d60b181d506ba0d3411a820d0f59058e1aa835d0152083426e80d5034a09e415b82c112ea03e411f8257188212040b1425781920956076824d803a0932129d0cd0bde4312126c2d91e0d08fe106820310ce18840f7422982ce03b20fdc0ed0216059e2138155804232d209dc043045e0c040b082f715820ba2074c011162e16fc074410b803e03b608581550b3a042c07685ef01b9042e085815501da15246fc410b82aa03b4016810b027505860168a49045e07ec56484db02cd0556114816101da38142f581551bfd08a60768223805a080e0f18043188208343d6835309ce079c4b381d5034a09e40b641e7841a25445414161819204b40b085eb0b2e05842f5802d1bfd058601680ed1c0a03b406e413b81da058420a85ef1cad03b609d802d01da04ec0f2c2530313078c121875e827703b4042813a830700f40c14085819202120c1c08d20cd04ee076813b1bba00f40aac427081d04ee0768043062208340c68189002a0d4c6fa8dfb036236c41658df3090a055470040ed8276093407680c9041a31f40c280d502de2a046d88001003207e46fa811f059637cc0f28e0082770934076813b030608c4106883b0002069c11484bf03ce1c8c17d418381da093411f413b849a03b4064822301da093416e824304060954004800105c60b2c0648df301a604ec32091e704c637f40c185fb1c06097c700870d0fb62154693425593a608fa126c0ed03c6093412a82430b250956076825383aa0834127cbaf034909360768001049a075408a424d81da09260f18243048f20ec0f1822d045e299c144424385ba298211fc0c90445088601e9064836f17b4016822120cd03b607681b6846328c4159834f0c4906de0168ddd1be600b46fc8d97036e08ae1b691e70111088e6fc85ed1bfd088607a803c843f2804327813e84030804108c29f0431081e48a8219160908163fd81f1802a041e57c8801020d076e40080190f9a03840ea84010e420864300413f9402075c3258099159604fa0d6c01512b9054600c8b1704321a44453827d122904e606480a48227032407a8bd4821f0324076c0f50149038e064907d01ea446a012c3a30976463c2e088a9107e2064408802508fa11a41ca83c906f102fe04280b5807a0292059c7a90111015602a8b3f13c9) (q (ReplayFast.packedGroup 6 0x10ac01483c50b5a14dc27d84ef0002000c00a8b0102ea0c140a087dc812300b404180910126109c04c8621118d0266512839a812300b410d81748107109c0eb8a3b1802323404c80e50aca08cc565821880a300640708401026900968d0802500a219bc02a405180964684016821f004a3d443b08ab100ea3d5c1178496804b00b401281db00a1017e02586e680a3012c012876100ea00b4558821f00ce463c2e0886300b23ccc7968051040a3b0202cc0590dad009604f91a100be0154016821f0c0600940488083013a3cca04fd1e70e7a00240b040918096468402f80551b3601640c04025809600846cd8da3178e2f2c012406780963c5478e8d9900b21a6202fc05500fa00c4016805500be0d540ba405f92f601d4016836b043e1b4c02f802103a1017e01680190ece012c016802108e6041c6c84055809600b4018821f1e723c5c79d805f06d600644bd81d900ea11cc76187fb020d00c601680311e7201548f3836b02a6017e7938059019d0156018802d1e72017c793846f00623ce478b804b00be3c9c048806100963cec01680191e820a3403381bf03aa015408280750262054401a81ff01fa0664662849d07fe15f45224067805a006408a405f80963d04016837300b2033c0a992171e2e01d4388805f05da018202fc02d04c609b40918ec28063017c018866f00ce02741d28da8813b012c02c840a80cf0164025819280b311ec2418058806319bc167802d006228ec3ae40318eba012c25d914d005a0064033809d00ea054432580fd0e3a07fc58b80310496066417283e3020a140433f838304c639ac7628f1902e6288a04ec04b005a12ec436801911fe0e2c1fa83a1013a08e47a3409d8096170435c918f0dce206444a885b072a1d3c30585d0812328ec016405f805a479c3368153229a0dac1df80b700be366c7948083081a23ba02fc04b06d60efc05b854b11de103402f8d9f0d3211ec04f8059806a01d2029c0d100963c2402c8f0701423c0c78080531e2602cc03a810b09063c140c98f11013a024478640b3809602cc78280531e2600d423d80d11e12028436a8f028167014c3b08f1280a73c040508f0300b23c1c05a836d0216014c05980a4816b3c140688f0900b20bd478340a18096034478480591e0e02d4789850f01420dac07980a51e0202cc78287a911663c42079cf01016a3c4c02c8f0714e62954546812f1da902d64bd80a180ea016478380a101e501660218059016a06347814059814a3c0408f8d9702ce016208fc0a5023e3c0c02180b4823f010c780811b04d605c403a411b80960c8a06fc04b24a50286780865702163c0c050873901121abc05240a18cae042c78180a101be03447848b4d0476193c204839f1e25037e02580d11e12121c75e801708f63c2c6cb8c271e22022435c80a50fd6463c929816b11fe0e2c06f87e510c6225442983e3074213948b2918113ca1744131846103960724693825f06321d3a050c04b1e16195c0858f031e020344784811b1e2211cc19f8ebd01423c4a08dc04b01a23c2419f856f1e2502861b691e7009603447848f010112029400a80a11e0604dc5398ed48143012c0688f09090614f40508e6282271b5c07c410b821601d2088ca6b01f1042e02580d1138e3c22029c04b021601d40688f09010e143c0c28e6307ca0f4441188290ef220fc6218ebd04fe217c0fe8053028a298c233410b81a2305c78440b58096034478480b51d7a121413940f98096170205acd97046a0344784808706de109c3e280b481db012c13940c180961112041c3a5074e3cb203ac04b01da020c7aa8075005a029478780f51ed617048da80270f623cfa03ac0f90182019e0338ba101ca242c201821d00ea0dd207ccda701f200b400f8f0e81f3369c07c80c1003239bc1b5810b1d9a044477280a90399044602580c91e1e03043e681d501da020c7aa851110ca1e9c8df82cb048d042e0648f0f0b6214e414f80b081f3008479f40ed81da3d2a041c029010503b60768f6b0182083c041c0831e7d03b606086d301da032400c8f0f0b720fd409a802e81db00b420b40c1882e03040768e6e8183012c0418f3f00523d540168f31010e0db453880c11e9631b477240ed80963cc40418f3f00523d54076804b01063cfc0148f55005a3cc40438a1b0a36010c7a540ed85160d2204dc1d703c6083404d915107e20692068c02901e5033e0258d9d1e4e1a6479d40c783aa093a060c039160d02fe0d481ab04362452040c1f703f208b427381e7060a24540d283f10925012e076801f009600a4088816280970444076810b1452044405f80ed01a2044407c80ed003a3b5408880cf018e03b400e8f031d7a03b400e85110222012c2428c43238e20e41f29157018205547318f0b04260202088c04b005a31040ba811b05fe034a025c10b009602fc0c1404b805a044405f80ed003a012a088c0cf018e02fc0c2811f041a31f407c81e3042a00040fb81f904860a6c0f4850c819f042c08880bf019e0952088c111017e033c0c141118226029408880a3018e02fc07c816f041a16c425f883b05c6090c0e18641118e050a089c0cf01da089c08980cf0455044e05f80cf02f90446076801f01da02840aa80cf819e061401640cf81f2028c067802d02de005419085b903c60834093816d0355033e051802d02de) (ReplayFast.packedGroup 6 0xb401c808b000a193c4c281ab15020a1439180a70e1100168d0802d002600e40458095027e01540048005001606ac5408af9050a1c8c0324055805a04fc2e280550002000c57c80c7016e019600980a70e0e18042fd806502821d0c0a784550512056c1ac4055a34200b409f8013007206ac54081a7050a0d2c3918055014e1c1c30f81bd051a02c401040958026468401680390122322c01680130002000c05f80a70e0e02cc300409180ce024438784f081170b2c16f82e5122a027c0d240758026385c00e802080cb0d3c30085fb014e253c3a28706807300d42a6885f030d004600980651d4a02d4016801101ca2e845408c8b03a60da4061809d00720a140ac869c80cb022c1f18065013201d4016809d015a3efc04a913280eb00d4016847b01d20664280807481330f8c016801101ca2e845408c8b03a60da404c80c38c961c7407483910e0a1d144a74099810e00e404e870f050a471c0ac890480cb022c1f183c7002646840168ea9010e02647558c8b1402075c8a880bf0002192c0d28a3f07e2029c03240998132360a045c54d016a3abc30091a1005a3aa404384831b0602fc0458eaa817f322c5008001002a1bdc05bc6f513d102d604e802d0a9a00445d0860115021c8c14240ada3a2452427680ad0026027401c8011043a2e843308a8110ee12d406c8284802703dc539802d0ade02d40878103016e02fc061808900264322061c0bf016e29cc01680f7021e040c05a856f215642cc6f980c321621d844b683b30c860e6c37c839c818726a43b580c2817f02dc08780b50ade29cc016897b017e42ac15d8df32162037c8c480c3957a07f406a40bf816a043c2b780b714e600b407b8103011232d205bca73014902d60138a73005a0132059c54713cd02c600e81b51c5636dc7048e290f8638ba053c6010bf61154502409f84c600c412f409d8426175c0bf84570c19012e02584728137012c0d040998096177204ac04b0e25024e02581368117012c34c40838096146a040c04b0c6901fe025886480fb012c63640758096456a035c04b0a5d019e025925480c3012c03040638096460202ec04b229d016e025835a80a300a407d403180964612017c01d00a5009602588b6804300bc03a880b00a200bc03a8025005a00840188f3d162e06141908249040627544eb82471cd23b0c7a182ad00123b6c16581950f523d02028c02f00ea009401487610062014402d802d12ba13440538151032e02541d880c306b205ec269829f01fd014601685b9006300b404d8051005a0064018802500b70b24016820300ce2b1202bc20d018e26ea028c02d002a00640108f391e4e3b0c2428083019d00c60178075004a1d840184021804a0e3c0188021000a00bc03a87a9044600940284021871e0094018866f005e01d402b85e3004a00840358da509aa367a02bc38f004a00c403e8051004201ac2e78da51b4236a41b28d9280a300840358da51b42016c6d4402f805e46840288025005a080c010804b030a36946bb8d9f081a46041f183e5151a366a017c051071e0094018802d00ae28ec32b8019005e01fc337804b08f2018a02bc051004a017402b8d9b0042014202bc04b00a20e3c0128031231e170444a88110cde00b42d483a10a960e944f881d71b561adc3ac80571b5101760258f531b4a055c7974051804a00b4028800100b3078c106808080a3014402c802d0cae00942dc82c900b9019e04c8a5b0b0a1f1a02ec20d17d50166025836d23ce020c014805d0b820164049808b00cd024e0258657005a3d5c6d08f2b07521a644f282af037e06b2045c04b06da00b48f3808300ba170402c8a6b1e6611cc76087fb049101660148f5100b23cb202ec02d0f9a0754124405583aa245410c88f880a3012c32b802d00a23b0c3fd80150b723cec0458f410d96453c35c87a11e2e012c8c7883f22f6022c7a08025005a14e479e80a3053e01548d08f4300ba1cb425b810102ee2b9c1948edb05aa2d5202ac29f004a3cf479c80551e86017409084b702923b6a045c02d0a720d2c15080b080a3012c057808300a2045c79c80551e2e463c24387871e8609b48bd81ea8107026c0164051804a3d040168f170096463c4318f3b0d7209b443986631e4e1c341af402580960144041822f012601d40128ec3037a0a343b28f16804b08bc04582cf0096024c012802d1a3e075c03a822f03aa06fc041809f1b4636442e089e5013a46d41d0854b0c5e334c6cd84fd0c4e18a46d0801907120e2c3a3844b1271027e025809f012601d468f81bf0b96012c01680931a3e075c03a80831d92132c7968019100202fa04fc093004a00b468f81d700ea06fc12889750c5e1d9c04ec04b035e174a049c02d012620040a84093805a347c40581d70106014404e80930ecd027679c8ec31e4e121406740938eba012c1178d1f005a05d440081bd23d6086c1f185f0810708140164051805a01440738029004a020c0848654810700b4041880101d10246025923a810700b4041842701ce00a41b68025012206e40de8595162210ac04e8093029e059451981e10d5205d432a827d16ed02760cf82008127024401281bd01ce06e43008093073a1aa404e88010be102760148654812702442ca802d0106039c01283c50b5a024c0d5867111c1024e2138025005a020c04885951622))) (q (ReplayFast.packedGroup 6 0x64000802300be224402e8aa301ea008402180bd023603b46d28dab0266098c23d8a8f1b520a5439685250d26118435b893705f1008607880008013000407580f9078e02245358a8f0011007e000801d01ea007c0108025004635dc2918daa804b000400d8025003d008600f801b00020084012c0c905b603aa010c01d000200ec02d83c70046008400c807d1b22027401a4021878e00040648025005602746c8401f800216740968000803b04e4000401b8afe000200cc0ef0001005e18186c6802b04a40004011802a004400581188023000c02d8010802b003401480110002005400f8e350172383200ac0030022005402d8016802b000c006800101ea121402d801f1c160cec70a4011819a0002006c0010192029400180010086021400a802900da003400b80f9102246d45dc80111e35005e47a8000802b0004001800b006634c2009c0010086021403680710192006c01c401180460002006c04300b6000a005c0270001001600f800080070704000c00b000200140018b1703c600341048448801b001400581e30002000c58b81ab04fa1122001c00d0002002c00285b900062752006c001000a002c0f1822f129a00340d583f103e90036106800a8007000400180050016078c10681e703da034a000c0050002155402c800a8007002c00a800503c6000c01d820b0d3a0574006827708910036005820b000a068c4848914800700140058003007e14e43fd822d0061000e002800b00060d2c29c4003801600540068003000a078c224400386aa0434001400d800a002c0f1827704f60a242208004801700b4002c04d0026002c0818011000a00ac03e8cb4800b004c052800b196a0db401f800d0022040c00280210a1e005c029801d010237cc3ea8db0802f32d41b6801703be002c65a89710206004427a802f1af900460098cb5001600440814013996a00640288191002628aa00cc047196a014c01e8aff0032002c0818053003a024c1f08dc6807b0644023801300de064402380130032014c1b6800d007e00740208dc7007a35f2020c191008e004c02083e30989011e0288a2a8083014c0288225015e0644009801901c2065c0e2403d8016040c288814700d6208c41487790f46013c08e807700a500ce13480328007000c3ff4039800604aa006c0030019002e01c800b1456002c02840398072002e005802c8073000c01c812b0322006400980fa8073029401e842701f500ce021811a806300c406d402180421eda018c03f0091008608780dc802725c4052820d014a014c00e8113090a120c06b885f1b61001e2db80de800702ac003800300260324018892f004219a2018c0130006001c05180ab00623eb401387488063004c0648007015600c4839803317c900c602380ab000e32a4009402191da246407a82690062448a009c04b0156001c0018013217a00cc5e840038006001c02580ab17a2000c00380ab0d55000e0038003077202ac010808f000e0084064804100aa00e40654055800e02ac01084271429010601080c90146023449e803981be4624003804b014602ac38a812521ee09a47e24021800e012c05582250141001e02580a90006010401c80071ff201540498102800f0084001800713aa0292010c041127a064401c80410042012c05180a902061c0c044807f0fca15bc04b801d014100e601c8055927a010201cc0c9004202a401c8bbb0192028c02b80550ee5015e054803500fa008202ac0c10bbd0106043804111ea028c06480a5008e1c7a020c04b010e25c2010c0870096010411e8041009624f4081802100a90106013804080ab0104013804b0152462a020c04b0152001c0208ffd0c22403c064805b1fd10106043804b014602ac02a90e5017642ec06480e3008241f202ac93d0096028c63e8021210e040c8778fbd01ea09a4018912c809731f40164049841207ca023c00700b500c60188526808b09a40304041806204f201cc07d005500d6064802a8043000c049401180520b6c857400b83ca080a002c10f001600440058005196a03243cc4005804e002c002800b22e1004e85780872151002e3ec802c800b0134002800b00230db490b80d7005200440888a2a8023002c00989708017015c01640099c76020c6c54005996a00b41068009002200b48d08021007200d4002855d0a6a1544020808b0152279c0a0858d160217ec00587070c3a1aca01cc01307c615742a686010bfa443c7539125068e0cb40234035805a28040088013234200141b7824523ce024401c40058022004c0108009000a443a010c02d2342002400980c5016a443c04c9124802305e4016400b85ca1c1c1988335037900261e3800b005a002432580350e3a280400885390ff609fc25082e50cfe1c143a086ce802300b43258a010e3a00d44058217043a004c0c3818f079a2c5c10c836903321c1429087410e8a0c6c2da84ac8013002c016821d078e004c00485390022008407c916b003a360c71683cf1c2d0046172874523c234e42f9863f0e0e14b42174009801600b4004821122a1002600591a1005a0874009821b042e00240088039a22e444c7dc911100964462008c97f00ce0f947578e7304da026a004c29d037607540048914801700b41e38011008a01d41f280050a72008421891e10812018a004c64f05420122002c0132342) (q (ReplayFast.packedGroup 3 0x3ac0048005003a2a3c000807b0046000435f8541000d002639c8005800600040a5801b000203240528001004e006400980890b39000e0028003029a0002001c0010192001405280010012037c8c4800b001e000c02281b30ff1002e00f800900760dcc0088001001203d400580f922d6032404e800d002a03c40358034802b00540158e490cba38d2006c009013a000407a83e3042600ec039801703f1002e00a80df231200ec00080f5001a0274007800b0042179423d848f00ce0f8c03c4021800203d41318241033607f4363400b802a027401d815d02be1b1c03480788013002400a80370001002600f80090016) (ReplayFast.packedGroup 0 0x400185050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37815 : (runProg 6 (evenMask 217) (s37815,get4 s37815 0) p37815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 60] [15] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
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
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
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
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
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
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h71 h75 h85 h89 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s37815 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3617,Z7416,(R u65 Z20 65)⟩,⟨(R Z1121 u54 54),Z5227,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1967 118),(R Z6032 u71 71),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6815 u68 68),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z320,Z3829,Z7524,Z320⟩,⟨(R Z1354 u89 89),Z5416,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2143,Z6294,Z2143,Z2143⟩,⟨(R Z2996 u114 114),Z6942,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4728,(R Z7712 u89 89),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u96 Z1547 96),Z5661,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2295,(R Z6512 u89 89),Z2295,Z2295⟩,⟨Z3150,(R (R Z7096 u71 71) u89 89),Z3150,Z3150⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5022,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1751,Z5830,Z1751,Z1751⟩,⟨(R u112 Z2430 112),(R Z6721 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3392,Z7199,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3660,Z7446,(R u3 (R u1 Z92 1) 3)⟩,⟨Z1167,Z5264,Z1167,Z1167⟩,⟨Z2006,(R Z6110 u71 71),Z2006,Z2006⟩,⟨Z2823,(R Z6845 u68 68),Z2823,Z2823⟩⟩,⟨⟨(R Z405 u68 68),Z3861,Z7551,(R Z405 u68 68)⟩,⟨Z1404,Z5530,Z1404,Z1404⟩,⟨Z2178,Z6328,Z2178,Z2178⟩,⟨Z3032,(R Z6986 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4779,Z7747,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z5701,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2331,Z6569,Z2331,Z2331⟩,⟨(R u118 Z3192 118),(R (R Z7125 u71 71) u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z926,Z5069,Z926,Z926⟩,⟨Z1818,Z5864,Z1818,Z1818⟩,⟨(R u48 Z2471 48),(R (R Z6741 u68 68) u71 71),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3445,Z7224,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3704,Z7467,(R u65 Z238 65)⟩,⟨(R u32 Z1218 32),Z5309,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),(R Z6144 u71 71),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2870 118),(R Z6863 u68 68),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z486,Z3881,Z7594,Z486⟩,⟨(R u96 Z1451 96),Z5576,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2217,Z6368,Z2217,Z2217⟩,⟨Z3078,(R Z7043 u71 71),Z3078,Z3078⟩⟩,⟨⟨Z669,Z4857,Z669,Z669⟩,⟨(R u32 Z1633 32),Z5732,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2347,Z6608,Z2347,Z2347⟩,⟨Z3250,(R Z7143 u71 71),Z3250,Z3250⟩⟩,⟨⟨Z992,Z5126,Z992,Z992⟩,⟨(R Z1868 u68 68),Z5951,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6762 u68 68),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3498,Z7262,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z289,Z3769,(R Z7490 u89 89),Z289⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5368,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2084,Z6198,Z2084,Z2084⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6887 u71 71),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z510,Z4236,Z7629,Z510⟩,⟨(R u85 Z1506 85),Z5614,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2253 48),Z6418,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3119,(R Z7076 u71 71),Z3119,Z3119⟩⟩,⟨⟨Z718,Z4910,Z718,Z718⟩,⟨(R u96 Z1654 96),Z5778,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2386 112),Z6664,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3318,(R Z7162 u71 71),Z3318,Z3318⟩⟩,⟨⟨Z1037,Z5160,Z1037,Z1037⟩,⟨(R Z1923 u117 117),(R Z5992 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6796 u68 68),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3559,Z7292,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3632,Z7421,(R u65 Z30 65)⟩,⟨(R u85 Z1126 85),Z5233,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1977,Z6044,Z1977,Z1977⟩,⟨Z2791,(R (R Z6830 u68 68) u89 89),Z2791,Z2791⟩⟩,⟨⟨Z356,Z3842,Z7532,Z356⟩,⟨(R Z1358 u89 89),Z5483,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2156,Z6299,Z2156,Z2156⟩,⟨Z3005,Z6951,Z3005,Z3005⟩⟩,⟨⟨(R Z590 u11 11),Z4737,(R Z7720 u89 89),(R Z590 u11 11)⟩,⟨(R u96 Z1557 96),Z5681,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2308,(R Z6530 u89 89),Z2308,Z2308⟩,⟨(R Z3156 u117 117),(R Z7100 u71 71),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5057,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1761 u114 114),Z5836,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2434 112),(R Z6727 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3397,Z7205,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3666,Z7451,(R u3 Z146 3)⟩,⟨(R u85 Z1178 85),Z5272,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2017,(R Z6118 u71 71),Z2017,Z2017⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6849 u68 68),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3868,(R Z7578 u89 89),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u32 Z1419 32),Z5547,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2182,Z6336,Z2182,Z2182⟩,⟨Z3041,Z7002,Z3041,Z3041⟩⟩,⟨⟨Z650,Z4783,Z7773,Z650⟩,⟨(R u96 Z1601 96),Z5705,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2335,Z6574,Z2335,Z2335⟩,⟨Z3207,(R Z7129 u71 71),Z3207,Z3207⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5077,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1834,Z5868,Z1834,Z1834⟩,⟨(R u112 Z2475 112),(R (R Z6746 u68 68) u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3452,(R Z7239 u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z262,Z3715,Z7472,Z262⟩,⟨(R u96 Z1232 96),Z5336,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),(R Z6160 u71 71),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2921 113),(R Z6868 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z497,Z4028,Z7601,Z497⟩,⟨(R u96 Z1458 96),Z5580,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,Z6380,Z2226,Z2226⟩,⟨Z3094,(R Z7047 u71 71),Z3094,Z3094⟩⟩,⟨⟨Z677,Z4878,Z677,Z677⟩,⟨(R u32 Z1642 32),Z5745,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),Z6620,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3260,(R Z7148 u71 71),Z3260,Z3260⟩⟩,⟨⟨Z1008,Z5138,Z1008,Z1008⟩,⟨Z1873,(R (R Z5958 u68 68) u71 71),Z1873,Z1873⟩,⟨Z2645,(R (R Z6782 u68 68) u89 89),Z2645,Z2645⟩,⟨Z3512,Z7269,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z293,Z3793,Z7498,Z293⟩,⟨Z1315,Z5372,Z1315,Z1315⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6206,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2973,(R Z6892 u71 71),Z2973,Z2973⟩⟩,⟨⟨(R u75 Z542 75),Z4496,(R Z7693 u89 89),(R u75 Z542 75)⟩,⟨(R Z1515 u89 89),Z5631,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2260 48),Z6428,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3126 u57 57),(R Z7081 u71 71),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z724,Z4920,Z724,Z724⟩,⟨(R u96 Z1658 96),Z5784,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2390 112),Z6696,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3326,(R Z7170 u71 71),Z3326,Z3326⟩⟩,⟨⟨(R Z1041 u68 68),Z5183,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1948 u54 54),(R Z6004 u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2680 u114 114),(R Z6800 u68 68),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3566,Z7402,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7436 u89 89),(R u65 Z67 65)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5247,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1992,Z6080,Z1992,Z1992⟩,⟨Z2801,(R (R Z6836 u68 68) u89 89),Z2801,Z2801⟩⟩,⟨⟨Z363,Z3852,Z7537,Z363⟩,⟨Z1371,Z5518,Z1371,Z1371⟩,⟨Z2164,Z6312,Z2164,Z2164⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6960 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z617 u68 68),Z4755,Z7734,(R Z617 u68 68)⟩,⟨(R u96 Z1561 96),Z5689,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,Z6540,Z2313,Z2313⟩,⟨Z3168,(R Z7105 u71 71),Z3168,Z3168⟩⟩,⟨⟨Z883,Z5061,Z883,Z883⟩,⟨(R u3 Z1774 3),Z5849,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2456 48),(R (R Z6731 u68 68) u71 71),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3418,Z7211,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z158,Z3675,Z7455,Z158⟩,⟨(R u85 Z1189 85),Z5288,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2026 u71 71),(R Z6130 u71 71),(R Z2026 u71 71),(R Z2026 u71 71)⟩,⟨Z2846,(R Z6854 u68 68),Z2846,Z2846⟩⟩,⟨⟨Z471,Z3873,(R Z7582 u89 89),Z471⟩,⟨(R u32 Z1430 32),Z5563,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2186,Z6344,Z2186,Z2186⟩,⟨(R Z3049 u115 115),Z7007,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z658,Z4822,Z7778,Z658⟩,⟨(R u96 Z1605 96),Z5713,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2339,Z6588,Z2339,Z2339⟩,⟨Z3226,(R Z7134 u71 71),Z3226,Z3226⟩⟩,⟨⟨(R u3 Z942 3),Z5095,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1846,Z5872,Z1846,Z1846⟩,⟨(R u112 Z2479 112),(R Z6751 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3460,(R Z7244 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3759,Z7477,(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z5345,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z6174,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2933 113),(R Z6873 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z501,Z4132,Z7606,Z501⟩,⟨Z1479,Z5585,Z1479,Z1479⟩,⟨Z2232,Z6394,Z2232,Z2232⟩,⟨Z3104,(R Z7052 u71 71),Z3104,Z3104⟩⟩,⟨⟨Z694,Z4895,Z694,Z694⟩,⟨(R u96 Z1646 96),Z5749,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),Z6632,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7152 u71 71),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1015,Z5143,Z1015,Z1015⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z5964 u68 68),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6786 u68 68),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3531,Z7274,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z297,Z3820,(R Z7514 u89 89),Z297⟩,⟨Z1327,Z5393,Z1327,Z1327⟩,⟨Z2130,Z6222,Z2130,Z2130⟩,⟨Z2979,(R Z6900 u71 71),Z2979,Z2979⟩⟩,⟨⟨(R u75 Z550 75),Z4584,(R Z7699 u89 89),(R u75 Z550 75)⟩,⟨(R u32 Z1523 32),Z5636,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2274 112),Z6444,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3132,(R Z7086 u71 71),Z3132,Z3132⟩⟩,⟨⟨(R Z747 u11 11),Z4929,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5788,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2405 48),Z6708,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,Z7189,Z3335,Z3335⟩⟩,⟨⟨(R u85 Z1082 85),Z5189,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1954,(R Z6018 u68 68),Z1954,Z1954⟩,⟨(R u118 Z2774 118),(R Z6805 u68 68),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3589,Z7407,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3649,(R Z7441 u89 89),(R u65 Z71 65)⟩,⟨Z1138,Z5260,Z1138,Z1138⟩,⟨Z1999,Z6096,Z1999,Z1999⟩,⟨(R Z2810 u51 51),(R Z6840 u68 68),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z378,Z3857,Z7543,Z378⟩,⟨(R Z1385 u11 11),Z5525,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2171,Z6320,Z2171,Z2171⟩,⟨Z3026,Z6968,Z3026,Z3026⟩⟩,⟨⟨Z628,Z4767,Z7739,Z628⟩,⟨(R u32 Z1576 32),Z5696,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2327,Z6558,Z2327,Z2327⟩,⟨(R Z3182 u54 54),(R (R Z7120 u71 71) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5065,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1812 u115 115),Z5859,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2462 48),(R (R (R Z6737 u68 68) u71 71) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3434,Z7218,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3697,Z7460,(R u65 Z225 65)⟩,⟨(R u32 Z1209 32),Z5303,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),(R Z6135 u71 71),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2865,(R Z6859 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3877,(R Z7587 u89 89),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z5570,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2201,(R Z6360 u89 89),Z2201,Z2201⟩,⟨Z3054,(R Z7038 u71 71),Z3054,Z3054⟩⟩,⟨⟨Z665,Z4831,Z7791,Z665⟩,⟨(R u32 Z1627 32),Z5720,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2343,Z6596,Z2343,Z2343⟩,⟨Z3235,(R Z7138 u71 71),Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5110,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1856,Z5895,Z1856,Z1856⟩,⟨(R u112 Z2483 112),(R Z6756 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3489,Z7248,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z281,Z3763,Z7485,Z281⟩,⟨Z1255,Z5359,Z1255,Z1255⟩,⟨(R u112 Z2073 112),Z6184,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,(R Z6881 u68 68),Z2958,Z2958⟩⟩,⟨⟨Z506,Z4168,Z7611,Z506⟩,⟨(R Z1490 u21 21),Z5601,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2243 48),(R Z6406 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,(R Z7072 u71 71),Z3109,Z3109⟩⟩,⟨⟨Z705,Z4902,Z705,Z705⟩,⟨(R u96 Z1650 96),Z5764,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),Z6648,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7157 u71 71),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1022,Z5147,Z1022,Z1022⟩,⟨Z1906,(R Z5979 u68 68),Z1906,Z1906⟩,⟨Z2672,(R Z6791 u68 68),Z2672,Z2672⟩,⟨Z3540,Z7280,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z308,Z3824,(R Z7520 u89 89),Z308⟩,⟨Z1348,Z5411,Z1348,Z1348⟩,⟨Z2135,Z6227,Z2135,Z2135⟩,⟨Z2988,(R Z6935 u89 89),Z2988,Z2988⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4644,(R Z7708 u89 89),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u32 Z1533 32),Z5649,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),(R Z6500 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3141,(R Z7091 u71 71),Z3141,Z3141⟩⟩,⟨⟨(R u75 Z763 75),Z4986,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5816,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R Z6716 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3372,Z7194,Z3372,Z3372⟩⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5203,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R u118 Z1958 118),(R Z6025 u68 68),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z6810 u68 68),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3613,(R Z7412 u89 89),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z7417,(R u65 Z21 65)⟩,⟨(R u85 Z1122 85),Z5230,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u118 Z1969 118),Z6034,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2787,(R Z6816 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R Z324 u5 5),Z3830,Z7527,(R Z324 u5 5)⟩,⟨(R Z1355 u89 89),Z5417,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2144,Z6296,Z2144,Z2144⟩,⟨(R Z2997 u114 114),Z6944,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z565,Z4732,(R Z7714 u89 89),Z565⟩,⟨(R u96 Z1548 96),Z5668,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2300,(R Z6520 u89 89),Z2300,Z2300⟩,⟨(R Z3152 u117 117),(R Z7097 u71 71),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5053,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1753,Z5831,Z1753,Z1753⟩,⟨(R u112 Z2431 112),(R Z6722 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3393,Z7200,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3661,Z7447,(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1170 u21 21),Z5265,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2009,(R Z6112 u71 71),Z2009,Z2009⟩,⟨Z2833,(R Z6846 u68 68),Z2833,Z2833⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3863,Z7561,(R u75 (R u65 Z434 65) 75)⟩,⟨(R u75 Z1406 75),Z5531,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2179,Z6333,Z2179,Z2179⟩,⟨Z3035,(R Z6991 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z646,Z4780,Z7753,Z646⟩,⟨(R u32 Z1582 32),Z5702,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,Z6570,Z2332,Z2332⟩,⟨(R u118 Z3193 118),(R (R Z7126 u71 71) u89 89),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z930 u81 81),Z5070,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1821,Z5865,Z1821,Z1821⟩,⟨(R u112 Z2472 112),(R (R Z6742 u68 68) u71 71),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3446,Z7225,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3706,Z7468,(R u85 (R u65 Z239 65) 85)⟩,⟨(R u32 Z1219 32),Z5311,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),(R Z6148 u71 71),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2878 118),(R Z6865 u68 68),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z488,Z3882,Z7596,Z488⟩,⟨(R u96 Z1452 96),Z5577,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2219 75),Z6370,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3080,(R Z7044 u71 71),Z3080,Z3080⟩⟩,⟨⟨Z670,Z4858,Z670,Z670⟩,⟨(R u32 Z1636 32),Z5733,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2348,Z6614,Z2348,Z2348⟩,⟨Z3251,(R Z7144 u71 71),Z3251,Z3251⟩⟩,⟨⟨Z993,Z5127,Z993,Z993⟩,⟨(R Z1869 u68 68),(R Z5954 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2518 113),(R Z6763 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,Z7264,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z290,Z3771,Z7492,Z290⟩,⟨Z1307,Z5369,Z1307,Z1307⟩,⟨(R (R Z2105 u9 9) u33 33),Z6200,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6888 u71 71),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z511,Z4308,Z7631,Z511⟩,⟨(R u85 Z1507 85),Z5625,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2254 48),Z6420,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3120,(R Z7078 u71 71),Z3120,Z3120⟩⟩,⟨⟨Z720,Z4913,Z720,Z720⟩,⟨(R u96 Z1655 96),Z5779,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),Z6668,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3320,(R Z7167 u71 71),Z3320,Z3320⟩⟩,⟨⟨(R Z1038 u68 68),Z5167,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1924,(R Z5994 u68 68),Z1924,Z1924⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6797 u68 68),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3560,Z7398,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3633,Z7422,(R u65 Z32 65)⟩,⟨(R u85 Z1127 85),Z5236,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1981,Z6046,Z1981,Z1981⟩,⟨Z2795,(R (R Z6831 u68 68) u89 89),Z2795,Z2795⟩⟩,⟨⟨Z357,Z3847,Z7533,Z357⟩,⟨Z1359,Z5505,Z1359,Z1359⟩,⟨Z2158,(R Z6306 u89 89),Z2158,Z2158⟩,⟨Z3006,Z6953,Z3006,Z3006⟩⟩,⟨⟨Z591,Z4743,(R Z7729 u89 89),Z591⟩,⟨(R u96 Z1558 96),Z5683,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2310,(R Z6532 u89 89),Z2310,Z2310⟩,⟨(R Z3157 u117 117),(R Z7101 u71 71),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5058,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1762 u114 114),Z5837,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2435 112),(R Z6728 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3399,Z7206,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3668,Z7452,(R u3 Z147 3)⟩,⟨Z1181,Z5278,Z1181,Z1181⟩,⟨Z2020,(R Z6120 u71 71),Z2020,Z2020⟩,⟨(R Z2838 u115 115),(R Z6850 u68 68),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3869,(R Z7579 u89 89),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1420 32),Z5548,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2183,Z6338,Z2183,Z2183⟩,⟨Z3044,Z7003,Z3044,Z3044⟩⟩,⟨⟨Z651,Z4798,Z7774,Z651⟩,⟨(R u96 Z1602 96),Z5706,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2336,Z6576,Z2336,Z2336⟩,⟨Z3211,(R Z7130 u71 71),Z3211,Z3211⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5083,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1843,Z5869,Z1843,Z1843⟩,⟨(R u112 Z2476 112),(R (R Z6747 u68 68) u71 71),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3454,(R Z7240 u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z263,Z3716,Z7473,Z263⟩,⟨(R u96 Z1235 96),Z5337,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),(R Z6161 u71 71),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2924 113),(R Z6870 u68 68),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z498,Z4044,Z7602,Z498⟩,⟨Z1466,Z5581,Z1466,Z1466⟩,⟨Z2229,Z6388,Z2229,Z2229⟩,⟨Z3100,(R Z7049 u71 71),Z3100,Z3100⟩⟩,⟨⟨Z678,Z4879,Z678,Z678⟩,⟨(R u96 Z1643 96),Z5746,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z6622,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3261,(R Z7149 u71 71),Z3261,Z3261⟩⟩,⟨⟨Z1009,Z5139,Z1009,Z1009⟩,⟨Z1879,(R (R Z5959 u68 68) u71 71),Z1879,Z1879⟩,⟨Z2646,(R Z6783 u68 68),Z2646,Z2646⟩,⟨Z3514,Z7270,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z294,Z3794,Z7500,Z294⟩,⟨Z1316,Z5374,Z1316,Z1316⟩,⟨Z2110,Z6208,Z2110,Z2110⟩,⟨Z2975,(R Z6893 u71 71),Z2975,Z2975⟩⟩,⟨⟨(R u75 Z544 75),Z4512,(R Z7694 u89 89),(R u75 Z544 75)⟩,⟨(R u32 Z1520 32),Z5633,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2261 48),Z6436,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3127 u57 57),(R Z7082 u71 71),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z738,Z4923,Z738,Z738⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5785,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2402 48),Z6700,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3328,(R Z7171 u71 71),Z3328,Z3328⟩⟩,⟨⟨(R u85 Z1070 85),Z5184,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1950 u54 54),(R Z6008 u68 68),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u49 Z2692 49),(R Z6802 u68 68),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3572,Z7403,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7437 u89 89),(R u65 Z68 65)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5253,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1993,Z6088,Z1993,Z1993⟩,⟨Z2802,(R (R Z6837 u68 68) u89 89),Z2802,Z2802⟩⟩,⟨⟨Z365,Z3854,Z7538,Z365⟩,⟨Z1373,Z5520,Z1373,Z1373⟩,⟨Z2167,Z6314,Z2167,Z2167⟩,⟨(R (R Z3021 u51 51) u57 57),Z6961,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4757,Z7735,Z618⟩,⟨(R u32 Z1573 32),Z5690,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2314,Z6544,Z2314,Z2314⟩,⟨(R Z3179 u54 54),(R Z7106 u71 71),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5062,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u3 Z1783 3),Z5852,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2457 48),(R (R Z6733 u68 68) u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3420,Z7212,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z159,Z3677,Z7457,Z159⟩,⟨Z1192,Z5291,Z1192,Z1192⟩,⟨(R Z2027 u71 71),(R Z6132 u71 71),(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2847,(R Z6855 u68 68),Z2847,Z2847⟩⟩,⟨⟨Z472,Z3874,(R Z7584 u89 89),Z472⟩,⟨(R u32 Z1431 32),Z5564,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2187,Z6346,Z2187,Z2187⟩,⟨(R Z3050 u115 115),Z7008,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z659,Z4823,Z7779,Z659⟩,⟨(R u96 Z1606 96),Z5715,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2340,Z6590,Z2340,Z2340⟩,⟨Z3228,(R Z7135 u71 71),Z3228,Z3228⟩⟩,⟨⟨(R u3 Z944 3),Z5097,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1847,(R Z5875 u68 68),Z1847,Z1847⟩,⟨(R u112 Z2480 112),(R (R Z6753 u68 68) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3462,(R Z7245 u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3760,Z7478,(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z5349,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),Z6178,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),(R Z6878 u68 68),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z502,Z4148,Z7608,Z502⟩,⟨Z1482,Z5586,Z1482,Z1482⟩,⟨(R u75 Z2233 75),Z6396,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3105,(R Z7068 u71 71),Z3105,Z3105⟩⟩,⟨⟨Z695,Z4896,Z695,Z695⟩,⟨(R u96 Z1647 96),Z5750,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),Z6640,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7154 u71 71),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1016,Z5144,Z1016,Z1016⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z5970 u68 68),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6787 u68 68),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3533,Z7275,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z298,Z3821,(R Z7515 u89 89),Z298⟩,⟨Z1330,Z5394,Z1330,Z1330⟩,⟨Z2131,Z6224,Z2131,Z2131⟩,⟨Z2982,Z6908,Z2982,Z2982⟩⟩,⟨⟨(R u75 Z551 75),Z4588,(R Z7702 u89 89),(R u75 Z551 75)⟩,⟨(R u32 Z1530 32),Z5637,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),Z6448,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3135,(R Z7087 u71 71),Z3135,Z3135⟩⟩,⟨⟨Z748,Z4932,Z748,Z748⟩,⟨Z1712,Z5791,Z1712,Z1712⟩,⟨(R u48 Z2407 48),Z6710,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,(R Z7191 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),Z5191,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1955,(R Z6020 u68 68),Z1955,Z1955⟩,⟨(R u118 Z2775 118),(R (R Z6807 u68 68) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3591,Z7408,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z3654,(R Z7442 u89 89),(R Z87 u68 68)⟩,⟨(R u118 Z1139 118),Z5261,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2001,Z6098,Z2001,Z2001⟩,⟨(R Z2813 u51 51),(R Z6841 u68 68),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z379,Z3858,Z7544,Z379⟩,⟨(R u75 Z1394 75),Z5526,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2172,Z6322,Z2172,Z2172⟩,⟨Z3028,Z6970,Z3028,Z3028⟩⟩,⟨⟨Z634,Z4770,Z7740,Z634⟩,⟨(R u32 Z1578 32),Z5697,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2328,Z6560,Z2328,Z2328⟩,⟨(R Z3184 u54 54),(R (R Z7121 u71 71) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5066,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5861,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2465 48),(R (R Z6738 u68 68) u71 71),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3436,Z7219,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3699,Z7461,(R u85 (R u65 Z226 65) 85)⟩,⟨(R u32 Z1210 32),Z5304,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),(R Z6136 u71 71),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2866 u54 54),(R Z6860 u68 68),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3878,Z7588,(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z5571,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2203,Z6362,Z2203,Z2203⟩,⟨Z3055,(R Z7039 u71 71),Z3055,Z3055⟩⟩,⟨⟨Z666,Z4837,Z7804,Z666⟩,⟨(R u32 Z1628 32),Z5727,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2344,Z6600,Z2344,Z2344⟩,⟨Z3236,(R Z7139 u71 71),Z3236,Z3236⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5116,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1865,Z5938,Z1865,Z1865⟩,⟨(R u112 Z2484 112),(R Z6757 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3493,Z7250,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z282,Z3764,Z7486,Z282⟩,⟨(R (R Z1275 u9 9) u17 17),Z5360,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2074 112),(R Z6190 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,(R Z6882 u68 68),Z2959,Z2959⟩⟩,⟨⟨Z507,Z4172,Z7614,Z507⟩,⟨(R u85 Z1500 85),Z5603,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2247 48),(R Z6408 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3113,(R Z7073 u71 71),Z3113,Z3113⟩⟩,⟨⟨Z707,Z4903,Z707,Z707⟩,⟨(R u96 Z1651 96),Z5765,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),Z6650,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7159 u71 71),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1024,Z5152,Z1024,Z1024⟩,⟨(R Z1918 u117 117),(R Z5980 u68 68),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2673,(R Z6792 u68 68),Z2673,Z2673⟩,⟨Z3553,Z7281,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z309,Z3826,(R Z7521 u89 89),Z309⟩,⟨Z1350,Z5413,Z1350,Z1350⟩,⟨Z2136,Z6228,Z2136,Z2136⟩,⟨Z2991,Z6937,Z2991,Z2991⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4688,(R Z7709 u89 89),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1534 32),Z5651,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),(R Z6502 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3143,(R Z7092 u71 71),Z3143,Z3143⟩⟩,⟨⟨(R u75 Z769 75),Z5001,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5824,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z6717 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3375,Z7195,Z3375,Z3375⟩⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5211,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1959,(R Z6026 u68 68),Z1959,Z1959⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6811 u68 68),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3614,Z7413,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7419,(R u65 Z23 65)⟩,⟨(R u85 Z1124 85),Z5231,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u118 Z1970 118),Z6036,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2789,(R Z6817 u68 68),Z2789,Z2789⟩⟩,⟨⟨Z353,Z3831,Z7528,Z353⟩,⟨(R Z1356 u89 89),Z5436,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2145,Z6297,Z2145,Z2145⟩,⟨(R Z2998 u114 114),Z6946,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z586 u11 11),Z4733,(R Z7715 u89 89),(R Z586 u11 11)⟩,⟨(R u96 Z1549 96),Z5669,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2302,(R Z6524 u89 89),Z2302,Z2302⟩,⟨(R Z3153 u117 117),(R Z7098 u71 71),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5055,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1756,Z5832,Z1756,Z1756⟩,⟨(R u112 Z2432 112),(R Z6723 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3394,Z7201,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3663,Z7449,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1173,Z5266,Z1173,Z1173⟩,⟨Z2014,(R Z6116 u71 71),Z2014,Z2014⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6847 u68 68),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,Z7562,(R u65 Z437 65)⟩,⟨(R Z1408 u89 89),Z5537,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2180,Z6334,Z2180,Z2180⟩,⟨Z3037,Z6992,Z3037,Z3037⟩⟩,⟨⟨Z647,Z4781,Z7769,Z647⟩,⟨(R u96 Z1599 96),Z5703,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,Z6571,Z2333,Z2333⟩,⟨(R u118 Z3202 118),(R (R Z7127 u71 71) u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5071,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1822,Z5866,Z1822,Z1822⟩,⟨(R u112 Z2473 112),(R (R Z6744 u68 68) u71 71),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3447,Z7226,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z247,Z3708,Z7470,Z247⟩,⟨(R u32 Z1221 32),Z5312,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),(R Z6156 u71 71),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2879 118),(R Z6866 u68 68),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z491,Z3884,Z7597,Z491⟩,⟨(R u96 Z1456 96),Z5578,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2223,Z6372,Z2223,Z2223⟩,⟨Z3081,(R Z7045 u71 71),Z3081,Z3081⟩⟩,⟨⟨Z671,Z4863,Z671,Z671⟩,⟨(R u32 Z1638 32),Z5743,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2349 48),Z6616,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3252,(R Z7145 u71 71),Z3252,Z3252⟩⟩,⟨⟨Z999,Z5133,Z999,Z999⟩,⟨(R Z1870 u68 68),(R Z5956 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R Z6779 u68 68),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩,⟨Z3503,Z7265,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z291,Z3773,Z7493,Z291⟩,⟨Z1309,Z5370,Z1309,Z1309⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6202,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6890 u71 71) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u75 Z539 75),Z4348,(R Z7688 u89 89),(R u75 Z539 75)⟩,⟨Z1508,Z5628,Z1508,Z1508⟩,⟨(R u48 Z2255 48),Z6422,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3121,(R Z7079 u71 71),Z3121,Z3121⟩⟩,⟨⟨Z721,Z4915,Z721,Z721⟩,⟨(R u96 Z1656 96),Z5781,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2388 112),Z6672,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3322,(R Z7168 u71 71),Z3322,Z3322⟩⟩,⟨⟨(R Z1039 u68 68),Z5172,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1931,(R Z5996 u68 68),Z1931,Z1931⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6798 u68 68),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3561,(R Z7400 u89 89),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3635,(R Z7434 u89 89),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5240,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1989,Z6048,Z1989,Z1989⟩,⟨Z2796,(R (R Z6832 u68 68) u89 89),Z2796,Z2796⟩⟩,⟨⟨Z359,Z3848,Z7535,Z359⟩,⟨Z1360,Z5507,Z1360,Z1360⟩,⟨Z2159,(R Z6308 u89 89),Z2159,Z2159⟩,⟨Z3009,Z6955,Z3009,Z3009⟩⟩,⟨⟨(R u75 Z594 75),Z4750,(R Z7731 u89 89),(R u75 Z594 75)⟩,⟨(R u96 Z1559 96),Z5684,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,Z6536,Z2311,Z2311⟩,⟨Z3158,(R Z7103 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5059,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1763 u114 114),Z5841,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2436 112),(R Z6729 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3412,Z7207,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3670,Z7453,(R u3 Z150 3)⟩,⟨(R u85 Z1185 85),Z5280,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2024,(R (R Z6126 u71 71) u89 89),Z2024,Z2024⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6852 u68 68),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u65 Z450 65),Z3870,(R Z7580 u89 89),(R u65 Z450 65)⟩,⟨(R u32 Z1425 32),Z5560,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2184,Z6340,Z2184,Z2184⟩,⟨(R Z3046 u115 115),Z7005,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z652,Z4806,Z7775,Z652⟩,⟨(R u96 Z1603 96),Z5707,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2337,Z6580,Z2337,Z2337⟩,⟨Z3222,(R Z7131 u71 71),Z3222,Z3222⟩⟩,⟨⟨Z936,Z5087,Z936,Z936⟩,⟨Z1844,Z5870,Z1844,Z1844⟩,⟨(R u112 Z2477 112),(R Z6749 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3455,(R Z7241 u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z267,Z3756,Z7475,Z267⟩,⟨(R u96 Z1236 96),Z5339,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),(R Z6164 u71 71),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2927 113),(R Z6871 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z499,Z4104,Z7604,Z499⟩,⟨Z1473,Z5583,Z1473,Z1473⟩,⟨(R u75 Z2230 75),Z6390,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3101,(R Z7050 u71 71),Z3101,Z3101⟩⟩,⟨⟨Z679,Z4880,Z679,Z679⟩,⟨(R u96 Z1644 96),Z5747,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),Z6624,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3262,(R Z7150 u71 71),Z3262,Z3262⟩⟩,⟨⟨Z1010,Z5140,Z1010,Z1010⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z5960 u68 68) u71 71),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2647,(R Z6784 u68 68),Z2647,Z2647⟩,⟨Z3515,Z7271,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z295,Z3799,(R Z7512 u89 89),Z295⟩,⟨Z1317,Z5379,Z1317,Z1317⟩,⟨Z2112,Z6212,Z2112,Z2112⟩,⟨Z2976,(R Z6894 u71 71),Z2976,Z2976⟩⟩,⟨⟨(R u75 Z545 75),Z4536,(R Z7696 u89 89),(R u75 Z545 75)⟩,⟨(R u32 Z1521 32),Z5634,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2269 112),Z6438,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3130 u57 57),(R (R Z7084 u71 71) u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z739,Z4924,Z739,Z739⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5786,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2403 48),Z6702,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,(R Z7172 u71 71),Z3331,Z3331⟩⟩,⟨⟨(R u85 Z1071 85),Z5185,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1951,(R Z6014 u68 68),Z1951,Z1951⟩,⟨(R u49 Z2693 49),(R Z6803 u68 68),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3574,Z7404,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3644,(R Z7438 u89 89),(R u65 Z69 65)⟩,⟨Z1133,Z5258,Z1133,Z1133⟩,⟨Z1996,Z6090,Z1996,Z1996⟩,⟨Z2807,(R (R Z6838 u68 68) u89 89),Z2807,Z2807⟩⟩,⟨⟨Z366,Z3855,Z7539,Z366⟩,⟨Z1375,Z5522,Z1375,Z1375⟩,⟨Z2168,Z6316,Z2168,Z2168⟩,⟨(R (R Z3023 u51 51) u57 57),Z6962,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4761,Z7737,Z621⟩,⟨(R u32 Z1574 32),Z5692,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,Z6548,Z2315,Z2315⟩,⟨(R Z3180 u54 54),(R (R Z7118 u71 71) u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5063,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5855,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2458 48),(R (R Z6734 u68 68) u71 71),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3432,Z7213,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,Z3680,Z7458,Z160⟩,⟨(R Z1199 u71 71),Z5293,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2028 u71 71),(R Z6133 u71 71),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R Z2861 u54 54),(R Z6856 u68 68),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z475,Z3875,(R Z7585 u89 89),Z475⟩,⟨(R u32 Z1432 32),Z5565,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2188,Z6348,Z2188,Z2188⟩,⟨(R Z3051 u115 115),Z7009,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z660,Z4824,Z7781,Z660⟩,⟨(R u96 Z1607 96),Z5716,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2341,Z6592,Z2341,Z2341⟩,⟨Z3229,(R Z7136 u71 71),Z3229,Z3229⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5100,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1850,Z5879,Z1850,Z1850⟩,⟨(R u112 Z2481 112),(R Z6754 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3465,(R Z7246 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z276,Z3761,Z7483,Z276⟩,⟨(R u96 Z1245 96),Z5353,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z6180,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2942 u89 89),(R Z6879 u68 68),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z503,Z4152,Z7609,Z503⟩,⟨Z1485,Z5591,Z1485,Z1485⟩,⟨(R u75 Z2235 75),Z6398,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3107,(R Z7069 u71 71),Z3107,Z3107⟩⟩,⟨⟨Z697,Z4897,Z697,Z697⟩,⟨(R u96 Z1648 96),Z5751,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),Z6642,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7155 u71 71),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1017,Z5145,Z1017,Z1017⟩,⟨Z1899,(R Z5972 u68 68),Z1899,Z1899⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6789 u68 68),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3534,Z7276,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z299,Z3822,(R Z7516 u89 89),Z299⟩,⟨Z1333,Z5408,Z1333,Z1333⟩,⟨Z2133,Z6225,Z2133,Z2133⟩,⟨Z2984,Z6932,Z2984,Z2984⟩⟩,⟨⟨(R u75 Z554 75),Z4596,(R Z7704 u89 89),(R u75 Z554 75)⟩,⟨(R u32 Z1531 32),Z5640,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),(R Z6496 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3137,(R Z7088 u71 71),Z3137,Z3137⟩⟩,⟨⟨(R Z749 u11 11),Z4971,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1723,Z5797,Z1723,Z1723⟩,⟨(R u48 Z2408 48),Z6712,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,Z7192,Z3339,Z3339⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5192,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u118 Z1956 118),(R Z6022 u68 68),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2776 118),(R Z6808 u68 68),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3595,Z7409,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3656,(R Z7443 u89 89),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u118 Z1140 118),Z5262,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2002,(R Z6102 u71 71),Z2002,Z2002⟩,⟨Z2821,(R Z6842 u68 68),Z2821,Z2821⟩⟩,⟨⟨(R Z403 u71 71),Z3859,Z7545,(R Z403 u71 71)⟩,⟨Z1395,Z5528,Z1395,Z1395⟩,⟨Z2176,Z6324,Z2176,Z2176⟩,⟨Z3029,(R Z6983 u89 89),Z3029,Z3029⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4773,Z7744,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),Z5699,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,Z6564,Z2329,Z2329⟩,⟨(R u118 Z3189 118),(R (R Z7122 u71 71) u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z920,Z5067,Z920,Z920⟩,⟨(R (R Z1815 u67 67) u115 115),Z5862,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),(R (R Z6739 u68 68) u71 71),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3437,Z7220,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3701,Z7462,(R u65 Z227 65)⟩,⟨(R u32 Z1212 32),Z5305,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),(R Z6140 u71 71),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2867 118),(R Z6861 u68 68),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3879,Z7590,(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z5574,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2211 u11 11),Z6364,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3075,(R Z7040 u71 71),Z3075,Z3075⟩⟩,⟨⟨Z667,Z4848,Z7831,Z667⟩,⟨(R u32 Z1629 32),Z5730,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2345,Z6604,Z2345,Z2345⟩,⟨Z3248,(R Z7141 u71 71),Z3248,Z3248⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5120,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1866 u68 68),Z5942,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2485 112),(R Z6760 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3495,Z7257,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z283,Z3765,Z7487,Z283⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5362,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),(R Z6192 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,(R Z6883 u68 68),Z2962,Z2962⟩⟩,⟨⟨Z508,Z4184,Z7615,Z508⟩,⟨(R u85 Z1501 85),Z5605,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2248 48),Z6412,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3114,(R Z7074 u71 71),Z3114,Z3114⟩⟩,⟨⟨Z714,Z4904,Z714,Z714⟩,⟨(R u96 Z1652 96),Z5767,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),Z6652,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7160 u71 71),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1028,Z5156,Z1028,Z1028⟩,⟨(R Z1920 u117 117),(R (R Z5986 u68 68) u89 89),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2674,(R Z6793 u68 68),Z2674,Z2674⟩,⟨Z3555,Z7288,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z310,Z3827,Z7522,Z310⟩,⟨Z1351,Z5414,Z1351,Z1351⟩,⟨Z2138,Z6230,Z2138,Z2138⟩,⟨(R Z2993 u114 114),Z6939,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4700,(R Z7710 u89 89),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1535 32),Z5652,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),(R Z6504 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3144,(R Z7093 u71 71),Z3144,Z3144⟩⟩,⟨⟨(R Z774 u71 71),Z5007,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5825,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z6718 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3378,Z7196,Z3378,Z3378⟩⟩,⟨⟨Z1095,Z5217,Z1095,Z1095⟩,⟨(R u118 Z1960 118),(R Z6028 u68 68),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z6812 u68 68),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z3615,Z7414,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3620,Z7420,(R u65 Z28 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5232,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1972,Z6042,Z1972,Z1972⟩,⟨Z2790,(R (R Z6829 u68 68) u89 89),Z2790,Z2790⟩⟩,⟨⟨Z354,Z3832,Z7531,Z354⟩,⟨(R Z1357 u89 89),Z5459,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2146,Z6298,Z2146,Z2146⟩,⟨Z2999,Z6950,Z2999,Z2999⟩⟩,⟨⟨(R Z588 u11 11),Z4734,(R Z7716 u89 89),(R Z588 u11 11)⟩,⟨(R u96 Z1556 96),Z5671,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2307,(R Z6528 u89 89),Z2307,Z2307⟩,⟨(R Z3155 u117 117),(R Z7099 u71 71),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5056,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1759 u114 114),Z5834,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2433 112),(R Z6724 u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3395,Z7202,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3665,Z7450,(R u3 (R u1 Z104 1) 3)⟩,⟨(R u85 Z1175 85),Z5267,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2015,(R Z6117 u71 71),Z2015,Z2015⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6848 u68 68),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R u65 Z441 65),Z3866,Z7563,(R u65 Z441 65)⟩,⟨(R u32 Z1414 32),Z5543,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2181,Z6335,Z2181,Z2181⟩,⟨Z3038,Z7001,Z3038,Z3038⟩⟩,⟨⟨Z648,Z4782,Z7770,Z648⟩,⟨(R u96 Z1600 96),Z5704,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2334,Z6572,Z2334,Z2334⟩,⟨Z3203,(R Z7128 u71 71),Z3203,Z3203⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5072,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1828,Z5867,Z1828,Z1828⟩,⟨(R u112 Z2474 112),(R (R Z6745 u68 68) u71 71),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3449,(R Z7238 u89 89),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z261,Z3710,Z7471,Z261⟩,⟨(R u96 Z1229 96),Z5330,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),(R Z6158 u71 71),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2891,(R Z6867 u68 68),Z2891,Z2891⟩⟩,⟨⟨Z496,Z3886,Z7598,Z496⟩,⟨(R u96 Z1457 96),Z5579,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2224 75),Z6376,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3092,(R Z7046 u71 71),Z3092,Z3092⟩⟩,⟨⟨Z676,Z4869,Z676,Z676⟩,⟨(R u32 Z1640 32),Z5744,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2350 48),Z6618,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3257,(R Z7146 u71 71),Z3257,Z3257⟩⟩,⟨⟨Z1005,Z5137,Z1005,Z1005⟩,⟨Z1871,(R (R Z5957 u68 68) u71 71),Z1871,Z1871⟩,⟨Z2628,(R Z6780 u68 68),Z2628,Z2628⟩,⟨Z3510,Z7268,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z292,Z3774,Z7497,Z292⟩,⟨Z1312,Z5371,Z1312,Z1312⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6204,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6891 u71 71),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u75 Z541 75),Z4364,(R Z7690 u89 89),(R u75 Z541 75)⟩,⟨(R u85 Z1512 85),Z5629,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2259 48),Z6424,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3125,(R Z7080 u71 71),Z3125,Z3125⟩⟩,⟨⟨Z723,Z4916,Z723,Z723⟩,⟨(R u96 Z1657 96),Z5782,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2389 112),Z6692,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3324,(R Z7169 u71 71),Z3324,Z3324⟩⟩,⟨⟨(R Z1040 u68 68),Z5173,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1946,(R Z6002 u68 68),Z1946,Z1946⟩,⟨(R Z2679 u115 115),(R Z6799 u68 68),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3564,Z7401,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3637,(R Z7435 u89 89),(R u65 Z66 65)⟩,⟨(R u85 Z1129 85),Z5242,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1990,Z6068,Z1990,Z1990⟩,⟨Z2797,(R (R Z6835 u68 68) u89 89),Z2797,Z2797⟩⟩,⟨⟨Z360,Z3849,Z7536,Z360⟩,⟨Z1364,Z5508,Z1364,Z1364⟩,⟨Z2162,Z6310,Z2162,Z2162⟩,⟨Z3018,Z6957,Z3018,Z3018⟩⟩,⟨⟨(R u75 Z595 75),Z4751,Z7733,(R u75 Z595 75)⟩,⟨(R u96 Z1560 96),Z5686,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,Z6538,Z2312,Z2312⟩,⟨Z3164,(R Z7104 u71 71),Z3164,Z3164⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5060,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z5842,Z1765,Z1765⟩,⟨(R u112 Z2437 112),(R Z6730 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3417,Z7208,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3672,Z7454,(R u3 Z151 3)⟩,⟨(R u85 Z1187 85),Z5287,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2025 u71 71),(R (R Z6128 u71 71) u89 89),(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨Z2840,(R Z6853 u68 68),Z2840,Z2840⟩⟩,⟨⟨Z459,Z3871,(R Z7581 u89 89),Z459⟩,⟨(R u32 Z1426 32),Z5562,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2185,Z6342,Z2185,Z2185⟩,⟨(R Z3047 u115 115),Z7006,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z654,Z4818,Z7776,Z654⟩,⟨(R u96 Z1604 96),Z5712,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,Z6586,Z2338,Z2338⟩,⟨Z3225,(R Z7133 u71 71),Z3225,Z3225⟩⟩,⟨⟨Z941,Z5091,Z941,Z941⟩,⟨Z1845,Z5871,Z1845,Z1845⟩,⟨(R u112 Z2478 112),(R Z6750 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3456,(R Z7242 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3758,Z7476,(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z5340,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),(R Z6168 u71 71),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2930 113),(R Z6872 u68 68),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z500,Z4124,Z7605,Z500⟩,⟨Z1476,Z5584,Z1476,Z1476⟩,⟨(R u75 Z2231 75),Z6392,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3103,(R Z7051 u71 71),Z3103,Z3103⟩⟩,⟨⟨Z680,Z4882,Z680,Z680⟩,⟨(R u96 Z1645 96),Z5748,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),Z6628,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3264,(R Z7151 u71 71),Z3264,Z3264⟩⟩,⟨⟨Z1014,Z5141,Z1014,Z1014⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z5962 u68 68),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2648,(R Z6785 u68 68),Z2648,Z2648⟩,⟨Z3528,Z7272,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z296,Z3800,(R Z7513 u89 89),Z296⟩,⟨Z1324,Z5381,Z1324,Z1324⟩,⟨Z2121,Z6220,Z2121,Z2121⟩,⟨Z2978,(R Z6898 u71 71),Z2978,Z2978⟩⟩,⟨⟨(R u75 Z548 75),Z4560,(R Z7697 u89 89),(R u75 Z548 75)⟩,⟨(R u32 Z1522 32),Z5635,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2273 112),Z6440,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3131 u57 57),(R Z7085 u71 71),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z740,Z4926,Z740,Z740⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5787,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2404 48),Z6704,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,Z7188,Z3333,Z3333⟩⟩,⟨⟨(R u85 Z1076 85),Z5186,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R u118 Z1953 118),(R Z6016 u68 68),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u49 Z2698 49),(R Z6804 u68 68),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3579,Z7405,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3647,(R Z7440 u89 89),(R u65 Z70 65)⟩,⟨(R u118 Z1134 118),Z5259,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1997,Z6092,Z1997,Z1997⟩,⟨(R Z2809 u51 51),(R Z6839 u68 68),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z377,Z3856,Z7542,Z377⟩,⟨(R Z1381 u11 11),Z5524,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2170,Z6318,Z2170,Z2170⟩,⟨(R (R Z3025 u51 51) u57 57),Z6964,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4763,Z7738,Z622⟩,⟨(R u32 Z1575 32),Z5694,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2326,Z6556,Z2326,Z2326⟩,⟨Z3181,(R (R Z7119 u71 71) u89 89),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5064,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z5857,Z1796,Z1796⟩,⟨(R u48 Z2461 48),(R (R Z6735 u68 68) u71 71),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3433,Z7217,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,Z3684,Z7459,Z161⟩,⟨(R u32 Z1203 32),Z5298,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2029 u71 71),(R Z6134 u71 71),(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨(R Z2864 u54 54),(R Z6857 u68 68),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z478,Z3876,(R Z7586 u89 89),Z478⟩,⟨(R u96 Z1440 96),Z5569,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,Z6352,Z2189,Z2189⟩,⟨Z3052,Z7013,Z3052,Z3052⟩⟩,⟨⟨Z663,Z4825,Z7783,Z663⟩,⟨(R u96 Z1608 96),Z5718,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2342,Z6594,Z2342,Z2342⟩,⟨Z3234,(R Z7137 u71 71),Z3234,Z3234⟩⟩,⟨⟨Z967,Z5104,Z967,Z967⟩,⟨Z1852,(R Z5882 u71 71),Z1852,Z1852⟩,⟨(R u112 Z2482 112),(R Z6755 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3488,(R Z7247 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z277,Z3762,Z7484,Z277⟩,⟨(R u96 Z1247 96),Z5358,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z6182,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,(R Z6880 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z504,Z4164,Z7610,Z504⟩,⟨(R Z1487 u21 21),Z5597,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2236,Z6400,Z2236,Z2236⟩,⟨Z3108,(R (R Z7071 u71 71) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z702,Z4900,Z702,Z702⟩,⟨(R u96 Z1649 96),Z5752,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),Z6644,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7156 u71 71),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1019,Z5146,Z1019,Z1019⟩,⟨Z1901,(R Z5976 u68 68),Z1901,Z1901⟩,⟨Z2671,(R Z6790 u68 68),Z2671,Z2671⟩,⟨Z3536,Z7277,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3823,(R Z7519 u89 89),(R u3 Z305 3)⟩,⟨Z1347,Z5410,Z1347,Z1347⟩,⟨Z2134,Z6226,Z2134,Z2134⟩,⟨Z2985,Z6933,Z2985,Z2985⟩⟩,⟨⟨(R u75 Z557 75),Z4632,(R Z7705 u89 89),(R u75 Z557 75)⟩,⟨(R u32 Z1532 32),Z5647,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),(R Z6498 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3138,(R Z7089 u71 71),Z3138,Z3138⟩⟩,⟨⟨(R u75 Z762 75),Z4984,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5799,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R (R Z6713 u68 68) u71 71),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,Z7193,Z3341,Z3341⟩⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5197,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z1957,(R Z6024 u68 68),Z1957,Z1957⟩,⟨(R u118 Z2780 118),(R Z6809 u68 68),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3596,Z7410,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3658,Z7444,(R u3 (R u1 Z91 1) 3)⟩,⟨Z1148,Z5263,Z1148,Z1148⟩,⟨Z2004,(R Z6104 u71 71),Z2004,Z2004⟩,⟨Z2822,(R Z6844 u68 68),Z2822,Z2822⟩⟩,⟨⟨(R (R Z404 u68 68) u71 71),Z3860,Z7549,(R (R Z404 u68 68) u71 71)⟩,⟨(R u75 Z1403 75),Z5529,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2177,Z6326,Z2177,Z2177⟩,⟨Z3031,(R Z6985 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4776,Z7745,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z5700,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2330,Z6568,Z2330,Z2330⟩,⟨Z3190,(R (R Z7124 u71 71) u89 89),Z3190,Z3190⟩⟩,⟨⟨Z921,Z5068,Z921,Z921⟩,⟨(R (R Z1817 u67 67) u115 115),Z5863,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2468 48),(R (R Z6740 u68 68) u71 71),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3439,Z7223,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3703,Z7466,(R u85 (R u65 Z237 65) 85)⟩,⟨(R u32 Z1215 32),Z5306,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),(R Z6142 u71 71),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2869 118),(R Z6862 u68 68),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3880,Z7593,(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5575,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2214 u11 11),Z6366,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3077,(R (R Z7042 u71 71) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z668,Z4854,Z7851,Z668⟩,⟨(R u32 Z1632 32),Z5731,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2346,Z6606,Z2346,Z2346⟩,⟨Z3249,(R Z7142 u71 71),Z3249,Z3249⟩⟩,⟨⟨Z989,Z5122,Z989,Z989⟩,⟨(R Z1867 u68 68),Z5943,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u112 Z2487 112),(R Z6761 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3496,Z7258,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z284,Z3767,Z7488,Z284⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5363,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z6194,Z2083,Z2083⟩,⟨Z2965,(R Z6886 u71 71),Z2965,Z2965⟩⟩,⟨⟨Z509,Z4212,Z7617,Z509⟩,⟨Z1502,Z5606,Z1502,Z1502⟩,⟨(R u48 Z2249 48),Z6416,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,(R Z7075 u71 71),Z3115,Z3115⟩⟩,⟨⟨Z715,Z4908,Z715,Z715⟩,⟨(R u96 Z1653 96),Z5771,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),Z6660,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7161 u71 71),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1036 u68 68),Z5158,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1922 u117 117),(R Z5990 u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6795 u68 68) u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3557,Z7290,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3828,Z7523,(R u3 Z318 3)⟩,⟨Z1353,Z5415,Z1353,Z1353⟩,⟨Z2141,Z6232,Z2141,Z2141⟩,⟨(R Z2994 u114 114),Z6940,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4720,(R Z7711 u89 89),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1546 96),Z5658,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2292,(R Z6508 u89 89),Z2292,Z2292⟩,⟨Z3147,(R Z7094 u71 71),Z3147,Z3147⟩⟩,⟨⟨Z777,Z5020,Z777,Z777⟩,⟨Z1749,Z5827,Z1749,Z1749⟩,⟨(R u112 Z2429 112),(R (R Z6720 u68 68) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3388,Z7198,Z3388,Z3388⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5224,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u118 Z1962 118),(R Z6030 u71 71),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6814 u68 68),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3616,Z7415,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37815 ok37815)
