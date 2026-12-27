import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s17728 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372026952319524274228) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 990868890144440332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443482325) (lf 770118) (lf 16443482325) (lf 16443482325)) (lf 3293449)) (node (node (lf 94568470151309) (lf 1062947927746248716) (lf 94568470151309) (lf 94568470151309)) (node (lf 97318390243469) (lf 1153002877058138132) (lf 97318390243469) (lf 97318390243469)) (lf 135255501365474) (lf 3473751)) (node (node (lf 18143619751945) (lf 5903624711100845686792) (lf 18143619751945) (lf 18143619751945)) (node (lf 93696104730989123072213014) (lf 846764695573987360) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 132507057856689) (lf 1035933477075992640)) (node (node (lf 52229017165851) (lf 8560280116893024223240) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401697948) (lf 1062942977796128810) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 68726792364093) (lf 9372026939125384740892))) (node (node (node (lf 2483101701) (lf 8855446071655795523656) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222793) (lf 720657309608706068) (lf 101716705222793) (lf 101716705222793)) (node (lf 138553297895580) (lf 1044956066809086032) (lf 138553297895580) (lf 138553297895580)) (lf 3244315)) (node (node (lf 88520417976457) (lf 806237802122788890) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879702695) (lf 8117360110635189665818) (lf 11879702695) (lf 11879702695)) (lf 62129453998121) (lf 3244399)) (node (node (lf 1270046982634954770) (lf 6272613635771236352008) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 8120639541) (lf 129753110380576) (lf 8120639541) (lf 8120639541)) (lf 2023635) (lf 1135039057157390448)) (node (node (lf 106113677910169) (lf 720652911562194956) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221944865) (lf 1044928579421143082) (lf 35738221944865) (lf 35738221944865)) (lf 2089087) (lf 6862999535715749363752))) (node (node (node (lf 1122439) (lf 9298276037806919712880) (lf 1122439) (lf 1122439)) (node (lf 96218878664867) (lf 792714903646765076) (lf 96218878664867) (lf 96218878664867)) (node (lf 70925010214945) (lf 15570157672) (lf 70925010214945) (lf 70925010214945)) (lf 3244331)) (node (node (lf 29139004465171) (lf 1062939679999754276) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030849705) (lf 120956614574106) (lf 132503030849705) (lf 132503030849705)) (lf 139104127590573) (lf 3539325)) (node (node (lf 51131384569883) (lf 8707601867903835865096) (lf 51131384569883) (lf 51131384569883)) (node (lf 34638710399019) (lf 792723701753053220) (lf 34638710399019) (lf 34638710399019)) (lf 16712114389) (lf 8486258962213521129496)) (node (node (lf 2885984291) (lf 9445498654650347634700) (lf 2885984291) (lf 2885984291)) (node (lf 14228717700) (lf 11812061232) (lf 14228717700) (lf 14228717700)) (lf 70927023743073) (lf 6862999537914772619308))) (node (node (node (lf 110510650499205) (lf 98415418392584) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055082509) (lf 990873288056635412) (lf 26941055082509) (lf 26941055082509)) (lf 15638241507) (lf 3522871)) (node (node (lf 7822230218758660702340) (lf 1466448) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417811) (lf 90170691190816) (lf 417811) (lf 417811)) (lf 70926084202601) (lf 864783497096069160)) (node (node (lf 103914654638229) (lf 8707709954294892953608) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860085) (lf 129753378816036) (lf 68723570860085) (lf 68723570860085)) (lf 13872528070710259515448) (lf 8855446045267516456984)) (node (node (lf 88255274414894044227608580) (lf 1062926485121712140) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 893021) (lf 127555966140476) (lf 893021) (lf 893021)) (lf 141303956119745) (lf 7084360467899201519662)))) (node (node (node (node (lf 286727) (lf 9372026955618059157562) (lf 286727) (lf 286727)) (node (lf 26940786647049) (lf 9445723834631716569100) (lf 26940786647049) (lf 26940786647049)) (node (lf 12618104422856248672278) (lf 1044956066809086022) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244301)) (node (node (lf 1187975) (lf 1153019920293822476) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 6272631660065350516762) (lf 130304007577741) (lf 130304007577741)) (lf 135255434215590) (lf 3277151)) (node (node (lf 88520954912905) (lf 666607516339306504) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515671) (lf 846764698258341920) (lf 1515671) (lf 1515671)) (lf 140753663525040) (lf 1144019868133081152)) (node (node (lf 10671579287) (lf 74774173433864) (lf 10671579287) (lf 10671579287)) (node (lf 4362592315) (lf 1044928579018293290) (lf 4362592315) (lf 4362592315)) (lf 139105067180253) (lf 8855247890182446678046))) (node (node (node (lf 9463472261) (lf 9298239987019668127816) (lf 9463472261) (lf 9463472261)) (node (lf 8560118009301034123428) (lf 6272631656766815633428) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 69825498701855) (lf 1062977062656868432) (lf 69825498701855) (lf 69825498701855)) (lf 3244321)) (node (node (lf 792721505079361672) (lf 1062947928685772826) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 855780697969082534) (lf 8117414153830718210074) (lf 855780697969082534) (lf 855780697969082534)) (lf 108807751488355205353373736) (lf 3342703)) (node (node (lf 86871888846994) (lf 720650712538939400) (lf 86871888846994) (lf 86871888846994)) (node (lf 8120639513) (lf 990879886334459936) (lf 8120639513) (lf 8120639513)) (lf 2056371) (lf 1144052853481914492)) (node (node (lf 106113677893785) (lf 8707583855704349605900) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288241696) (lf 1044931877553094704) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 115457138711704186634616894) (lf 7084387486198430908456))) (node (node (node (lf 1368199) (lf 98415686901772) (lf 1368199) (lf 1368199)) (node (lf 102266125508770) (lf 8707655917696434176020) (lf 102266125508770) (lf 102266125508770)) (node (lf 15101296800) (lf 1062970465587019868) (lf 15101296800) (lf 15101296800)) (lf 3178801)) (node (node (lf 83417800140907063963435012) (lf 990890335721455658) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751766673) (lf 10335666202) (lf 106114751766673) (lf 106114751766673)) (lf 138554371768492) (lf 711652313672171544)) (node (node (lf 51129505521677) (lf 8117333079141820743688) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399583387) (lf 90165322760228) (lf 103916399583387) (lf 103916399583387)) (lf 16443547829) (lf 7084324427007554584600)) (node (node (lf 15235063971) (lf 8707655913298387664908) (lf 15235063971) (lf 15235063971)) (node (lf 1468220762355195910) (lf 8707854091473201627184) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 70926889590849) (lf 8855247897879028072492))) (node (node (node (lf 110512261243017) (lf 806234502648332300) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538124849165) (lf 81371243085844) (lf 33538124849165) (lf 33538124849165)) (lf 16443580645) (lf 3350935)) (node (node (lf 5838725143) (lf 1062970470351863900) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 765699902281170976) (lf 1466515) (lf 1466515)) (lf 70926084202545) (lf 1008900884195442732)) (node (node (lf 121508719763613) (lf 1062924286098456584) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810909) (lf 8707854084876131860516) (lf 68723570810909) (lf 68723570810909)) (lf 1153058410315284664) (lf 9297915703657241051164)) (node (node (lf 8412526040113757855906) (lf 990868890010124300) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1513271053890756680) (lf 8560280145480326545468) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 9482761497348356702400) (lf 8265006131814288850990)))) (node (node (node (node (lf 1204357) (lf 9298167925027583557696) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 1044912086746726412) (lf 31339370061833) (lf 31339370061833)) (node (lf 1810525) (lf 129749620604998) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 1433759) (lf 806241100255068180) (lf 1433759) (lf 1433759)) (node (lf 130304812884109) (lf 8707601877799440515098) (lf 130304812884109) (lf 130304812884109)) (lf 62129454243913) (lf 3457383)) (node (node (lf 720660063086346376) (lf 666607519023661064) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466519) (lf 87968312770592) (lf 1466519) (lf 1466519)) (lf 111830139851395718072385586) (lf 1080987065535823968)) (node (node (lf 35736342749209) (lf 666609715362562060) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 11409276970) (lf 12953575583) (lf 12953575583)) (lf 141304224522429) (lf 9372026940224896368670))) (node (node (node (lf 10000375941) (lf 9371981940512506298464) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 738671708118220820) (lf 1400875) (lf 1400875)) (node (lf 70925010329693) (lf 129757136912476) (lf 70925010329693) (lf 70925010329693)) (lf 3195173)) (node (node (lf 5570207763) (lf 990890335050367008) (lf 5570207763) (lf 5570207763)) (node (lf 91882494649641645491191848) (lf 1044919782925189146) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 136904835899561) (lf 3375481)) (node (node (lf 1286173) (lf 720650714552205320) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 1062937480372518944) (lf 16711622837) (lf 16711622837)) (lf 9224480056518695862450) (lf 6641530511643681980440)) (node (node (lf 123705863905425) (lf 8117306059743079727116) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197728417) (lf 990888681219424304) (lf 141300197728417) (lf 141300197728417)) (lf 140204511772862) (lf 9150485872852442087464))) (node (node (node (lf 9740205152082650513412) (lf 806232303356608520) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538393350187) (lf 8117414150532183326740) (lf 33538393350187) (lf 33538393350187)) (node (lf 15504023779) (lf 129749754937438) (lf 15504023779) (lf 15504023779)) (lf 3309873)) (node (node (lf 83418980840616371656237060) (lf 12013928496) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8855301943827497320616) (lf 1062934181703303194) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1648386740367253606) (lf 900803498022076440)) (node (node (lf 103914654638235) (lf 8117360100739585015816) (lf 103914654638235) (lf 103914654638235)) (node (lf 9224218816401005428890) (lf 1062939679261245476) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 974951) (lf 9371720692151699734552)) (node (node (lf 29140078338083) (lf 8117414146134136815628) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453641) (lf 1062946276465541168) (lf 44535120453641) (lf 44535120453641)) (lf 70926621089857) (lf 9371846803936382615596))) (node (node (node (lf 7379454317793767399558) (lf 846775145632071692) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318390292621) (lf 129752305074196) (lf 97318390292621) (lf 97318390292621)) (lf 16443547813) (lf 3211591)) (node (node (lf 14429659287) (lf 127550731649075) (lf 14429659287) (lf 14429659287)) (node (lf 64325524299797) (lf 8560054950105794822176) (lf 64325524299797) (lf 64325524299797)) (lf 70926084186193) (lf 837768496401563700)) (node (node (lf 121508719730829) (lf 990866690986868744) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138605) (lf 792726998274670634) (lf 106115557138605) (lf 106115557138605)) (lf 8523849851) (lf 8855220867485170778140)) (node (node (lf 8412526040113757855876) (lf 76973196574732) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14295916691) (lf 655430) (lf 14295916691) (lf 14295916691)) (lf 3260675) (lf 8855301945472603127860)))) (node (node (node (node (lf 1335443) (lf 9372026958916594040896) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 6493947549655459119124) (lf 128104447402121) (lf 128104447402121)) (node (lf 139103053717661) (lf 15838576720) (lf 139103053717661) (lf 139103053717661)) (lf 3293461)) (node (node (lf 11879456909) (lf 1062947928283119636) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 8117333089037425393690) (lf 1433647) (lf 1433647)) (lf 57731273269289) (lf 3309929)) (node (node (lf 32437673631771) (lf 693629114774667272) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023591) (lf 1044923081460154400) (lf 2023591) (lf 2023591)) (lf 2007251) (lf 1117019161089736806)) (node (node (lf 10625756967207516225564) (lf 84671790792716) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 140748897910826) (lf 17114325179) (lf 17114325179)) (lf 139104127525053) (lf 8264916056523206393896))) (node (node (node (lf 1220741) (lf 9298276029010826690656) (lf 1220741) (lf 1220741)) (node (lf 1342097980676988962) (lf 765693305882492948) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 70925010329633) (lf 15838576734) (lf 70925010329633) (lf 70925010329633)) (lf 3326245)) (node (node (lf 14161191059) (lf 90165322604580) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333661736) (lf 84668704227354) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1941613) (lf 3187075)) (node (node (lf 15944730714125) (lf 738665111048454152) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416524441) (lf 8707628904894762926116) (lf 12416524441) (lf 12416524441)) (lf 8389566517) (lf 6198817661073102192664)) (node (node (lf 8265006124671624741008) (lf 765688907835981836) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933327044768) (lf 120958090969136) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 70927023841345) (lf 9150620980841263448104))) (node (node (node (lf 92918464454791) (lf 98415418064904) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964965) (lf 81370169262100) (lf 59926403964965) (lf 59926403964965)) (lf 59930430971941) (lf 3359031)) (node (node (lf 117110136348821) (lf 1062952878165819452) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 9445795899922336022554) (lf 1466419) (lf 1466419)) (lf 1974385) (lf 774711504548495400)) (node (node (lf 103914386186381) (lf 846751501434454024) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 1062939679261327396) (lf 35738222026781) (lf 35738222026781)) (lf 2023655) (lf 8855247886883911794712)) (node (node (lf 88255274414894044227608610) (lf 9395814412) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15570903176) (lf 103361475559484) (lf 15570903176) (lf 15570903176)) (lf 141304358904001) (lf 9371954890327439704108))) (node (node (node (lf 95118293082253) (lf 990890333708189708) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059277) (lf 990873289264693268) (lf 103915460059277) (lf 103915460059277)) (lf 61029808365639) (lf 3260753)) (node (node (lf 7895918115861830975622) (lf 76974940848136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 8117360113933724549152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 70926084153393) (lf 864793392700719162)) (node (node (lf 8117414157133615890572) (lf 127552476479496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472861) (lf 8117414162626811232298) (lf 139101174472861) (lf 139101174472861)) (lf 17114816699) (lf 8855337961075482624028)) (node (node (lf 11342766215) (lf 127552744914956) (lf 11342766215) (lf 11342766215)) (node (lf 1531274456545771540) (lf 129749620490310) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3178761) (lf 8486511179185817124916))))) (node (node (node (node (node (lf 155653) (lf 8855301948771138011194) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 8560280119092047478796) (lf 1384489) (lf 1384489)) (node (lf 14832803989) (lf 15570108486) (lf 14832803989) (lf 14832803989)) (lf 3326217)) (node (node (lf 94568470126724) (lf 1112518859728715788) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304007577765) (lf 720660608143589402) (lf 130304007577765) (lf 130304007577765)) (lf 1108013067185963174) (lf 3539287)) (node (node (lf 10330428900450345598996) (lf 6051198663690790535176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515699) (lf 103364830920736) (lf 1515699) (lf 1515699)) (lf 141303419347121) (lf 1080969473349779520)) (node (node (lf 10805829787) (lf 8707854069482969071624) (lf 10805829787) (lf 10805829787)) (node (lf 9298023808194401632412) (lf 11409162282) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 114852675792889672658419772) (lf 8264916051025648255006))) (node (node (node (lf 1409392645) (lf 8855473093253559795784) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289417) (lf 8560009907512451268628) (lf 128104984289417) (lf 128104984289417)) (node (lf 1135030266232471708) (lf 1062970465587003472) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3277083)) (node (node (lf 97316510998665) (lf 806241100657721370) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819243183) (lf 8707655920994969059354) (lf 12819243183) (lf 12819243183)) (lf 66527500509225) (lf 3260783)) (node (node (lf 87421711769747) (lf 6493974564656153624584) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543129) (lf 140748226822176) (lf 4362543129) (lf 4362543129)) (lf 2023603) (lf 1144046256412147824)) (node (node (lf 123705863954585) (lf 87970325725196) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567473) (lf 1153014971686043690) (lf 70922862567473) (lf 70922862567473)) (lf 70927023824991) (lf 7084360464600666636328))) (node (node (node (lf 10134560903) (lf 9372063014101892137072) (lf 10134560903) (lf 10134560903)) (node (lf 837765199746654370) (lf 96766955749396) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12987084341976450695200) (lf 140753058660456) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260715)) (node (node (lf 29139004497941) (lf 806241101731463210) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783057) (lf 10335535130) (lf 106114751783057) (lf 106114751783057)) (lf 138554573168868) (lf 3359103)) (node (node (lf 18143888187405) (lf 765686708141637640) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064422427) (lf 103365099356196) (lf 33539064422427) (lf 33539064422427)) (lf 16712114357) (lf 8855193843688383250456)) (node (node (lf 6644080675) (lf 792710504929165324) (lf 6644080675) (lf 6644080675)) (node (lf 15302459524) (lf 140749300564016) (lf 15302459524) (lf 15302459524)) (lf 70927023743041) (lf 7084360466799689891884))) (node (node (node (lf 110511187370117) (lf 806225706555179020) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416805) (lf 81370169344020) (lf 59926672416805) (lf 59926672416805)) (lf 15906676963) (lf 3359035)) (node (node (lf 7822230220957683957892) (lf 2023504) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482931) (lf 8117306070738196004896) (lf 1482931) (lf 1482931)) (lf 62129856913489) (lf 1134999474738790440)) (node (node (lf 121506840682645) (lf 9127378952) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860061) (lf 11006754852) (lf 68723570860061) (lf 68723570860061)) (lf 13872496543863466164280) (lf 9372026936926361485336)) (node (node (lf 125905692598437) (lf 76973196492812) (lf 125905692598437) (lf 125905692598437)) (node (lf 761869) (lf 129754989428796) (lf 761869) (lf 761869)) (lf 141303419248833) (lf 8855247898978539700270)))) (node (node (node (node (lf 286739) (lf 8412724209487914467392) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 1044912086343991308) (lf 57727649128485) (lf 57727649128485)) (node (lf 16510542034) (lf 1062970465587003462) (lf 16510542034) (lf 16510542034)) (lf 3260685)) (node (node (lf 11745353873) (lf 806229005626982420) (lf 11745353873) (lf 11745353873)) (node (lf 103915460010125) (lf 6936714446720102334490) (lf 103915460010125) (lf 103915460010125)) (lf 1908841) (lf 3318163)) (node (node (lf 101715094446217) (lf 8117233999950018412552) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023609) (lf 10737991712) (lf 2023609) (lf 2023609)) (lf 140753663492272) (lf 1035945571703898198)) (node (node (lf 12819095707) (lf 8707908112678497615880) (lf 12819095707) (lf 12819095707)) (node (lf 4228341791) (lf 1062942977796210730) (lf 4228341791) (lf 4228341791)) (lf 139105067049149) (lf 8855446048566051340318))) (node (node (node (lf 10000343173) (lf 9372026969911710318676) (lf 10000343173) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 6493992585651732906004) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1576329145255452702) (lf 127550731649104) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 3277089)) (node (node (lf 1204243) (lf 98416626352154) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 846761399723458586) (lf 1450033) (lf 1450033)) (lf 128108608659657) (lf 3482023)) (node (node (lf 102265185861787) (lf 87970057289736) (lf 102265185861787) (lf 102265185861787)) (node (lf 12953526453) (lf 8707908125872637149216) (lf 12953526453) (lf 12953526453)) (lf 1859795) (lf 5829873772398985314328)) (node (node (lf 106113677893777) (lf 720652913575460876) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 1062946276331012144) (lf 106115691323553) (lf 106115691323553)) (lf 140754603163894) (lf 8265006128515753967656))) (node (node (node (lf 1122313) (lf 806221308240166920) (lf 1122313) (lf 1122313)) (node (lf 102266259726498) (lf 792714905660030996) (lf 102266259726498) (lf 102266259726498)) (node (lf 140752589652128) (lf 8707908158857985982556) (lf 140752589652128) (lf 140752589652128)) (lf 3211569)) (node (node (lf 83418980732527781374738436) (lf 1062947929759514666) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030833297) (lf 8560280126788628873242) (lf 132503030833297) (lf 132503030833297)) (lf 1135039063399366828) (lf 756688309945958424)) (node (node (lf 51131384602653) (lf 8707628889501600137224) (lf 51131384602653) (lf 51131384602653)) (node (lf 7010609527555859234970) (lf 11006427172) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16443416757) (lf 7379472332187444281368)) (node (node (lf 11476983971) (lf 792710507613519884) (lf 11476983971) (lf 11476983971)) (node (lf 1468229558448218118) (lf 990888682427482160) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 70926889525345) (lf 7084387488397454164012))) (node (node (node (lf 6198790635083801870468) (lf 806237801183264780) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403915789) (lf 120956211920916) (lf 59926403915789) (lf 59926403915789)) (lf 15638241445) (lf 3522881)) (node (node (lf 10268893331) (lf 120958292443228) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 765699902952259616) (lf 1482805) (lf 1482805)) (lf 62129856716849) (lf 1035922481959714860)) (node (node (lf 103914386137229) (lf 74774173237256) (lf 103914386137229) (lf 103914386137229)) (node (lf 95507501207548606221221916) (lf 990882085357715492) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1121531563521933496) (lf 6641602571436743295004)) (node (node (lf 8412490009117514285188) (lf 76972122832908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839167571) (lf 990895279497248828) (lf 5839167571) (lf 5839167571)) (lf 3162371) (lf 9298239972726016966702)))) (node (node (node (node (lf 1335429) (lf 9371954901322555981888) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 9445777877827245113356) (lf 57727649128457) (lf 57727649128457)) (node (lf 139103322218709) (lf 14764703824) (lf 139103322218709) (lf 139103322218709)) (lf 3195157)) (node (node (lf 95668115996806) (lf 846775146168942612) (lf 95668115996806) (lf 95668115996806)) (node (lf 6936768500368374268044) (lf 738675008666370074) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 62129454243881) (lf 3178857)) (node (node (lf 828750302635278484) (lf 6051225685288554807304) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564839) (lf 10738073632) (lf 1564839) (lf 1564839)) (lf 2023669) (lf 1117015862554853472)) (node (node (lf 53330676293663) (lf 81373255860236) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114341567) (lf 127554758180906) (lf 17114341567) (lf 17114341567)) (lf 139104664527069) (lf 6420241649148895789096))) (node (node (node (lf 11074117765) (lf 9150666047623862812768) (lf 11074117765) (lf 11074117765)) (node (lf 32438613270563) (lf 90169885884436) (lf 32438613270563) (lf 32438613270563)) (node (lf 53332690051105) (lf 14764851292) (lf 53332690051105) (lf 53332690051105)) (lf 3227941)) (node (node (lf 82814444134824463330082835) (lf 1062947929088426016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124826914795126824) (lf 1062934181703106586) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 128108474212521) (lf 3408249)) (node (node (lf 18143888236565) (lf 6493992579054663139336) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526441) (lf 1153009474127904800) (lf 12953526441) (lf 12953526441)) (lf 8389599349) (lf 7084252369413516525592)) (node (node (lf 123708011454617) (lf 738667311011233804) (lf 123708011454617) (lf 123708011454617)) (node (lf 7121298999747529801888) (lf 1044931877553176624) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2105473) (lf 8855446054063609479208))) (node (node (node (lf 79791760605869319544422404) (lf 806234502379896840) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131661) (lf 846758101188575252) (lf 26941055131661) (lf 26941055131661)) (node (lf 15369789603) (lf 140746079191134) (lf 15369789603) (lf 15369789603)) (lf 3375413)) (node (node (lf 117108525670547) (lf 1062947930162167856) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 8707908122574102265882) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1648379043718676526) (lf 1008889889079164952)) (node (node (lf 121506840682651) (lf 8560081958509419560968) (lf 121506840682651) (lf 121506840682651)) (node (lf 9224227823600260169882) (lf 11006509092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 974935) (lf 8855220865286147522584)) (node (node (lf 29140078370853) (lf 846753702068322316) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 12617039932) (lf 57729259986953) (lf 57729259986953)) (lf 70926620958785) (lf 8486511174787770613804))) (node (node (node (lf 7379454317793767399556) (lf 98415686500364) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304007577771) (lf 9933013012) (lf 130304007577771) (lf 130304007577771)) (lf 9003074085041039229092) (lf 3227975)) (node (node (lf 10671546515) (lf 5903588682303826657288) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025198314593337364) (lf 8707628902695739670560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 70926084186161) (lf 864790094165835828)) (node (node (lf 6936696433977169445004) (lf 1044909887320621064) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139101174472885) (lf 96768432144426) (lf 139101174472885) (lf 139101174472885)) (lf 8389615675) (lf 8264952078723155656732)) (node (node (lf 6912548903) (lf 1152998479011381260) (lf 6912548903) (lf 6912548903)) (node (lf 14430134419) (lf 120952453726278) (lf 14430134419) (lf 14430134419)) (lf 3293443) (lf 8265042163909842763828)))) (node (node (node (node (lf 89070240841860) (lf 9298276011418640646208) (lf 89070240841860) (lf 89070240841860)) (node (lf 97318121808009) (lf 693635711844433940) (lf 97318121808009) (lf 97318121808009)) (node (lf 138553499295956) (lf 901200) (lf 138553499295956) (lf 138553499295956)) (lf 3408153)) (node (node (lf 10805715081) (lf 1112518860265586708) (lf 10805715081) (lf 10805715081)) (node (lf 61026184060971) (lf 8707628899397204787226) (lf 61026184060971) (lf 61026184060971)) (lf 66527500738601) (lf 3342701)) (node (node (lf 10404224882845128286226) (lf 8117261021547782684680) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023575) (lf 1062937480238071840) (lf 2023575) (lf 2023575)) (lf 2007219) (lf 1135033559599251558)) (node (node (lf 10625756967207516209176) (lf 693631314737446924) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 990885382818857002) (lf 17114325167) (lf 17114325167)) (lf 9445872513900345000124) (lf 8486276985408123666472))) (node (node (node (lf 1351813) (lf 9372063005305799114848) (lf 1351813) (lf 1351813)) (node (lf 1342104577880981547) (lf 93468420816916) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 70925010313297) (lf 901214) (lf 70925010313297) (lf 70925010313297)) (lf 3375401)) (node (node (lf 10403111059) (lf 12013830180) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 1044919782925271066) (lf 97318524526761) (lf 97318524526761)) (lf 13429788193594314358828) (lf 3219847)) (node (node (lf 33537051025429) (lf 90169080578056) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622825) (lf 792723699739787300) (lf 16711622825) (lf 16711622825)) (lf 7852564565) (lf 6346436649659320827928)) (node (node (lf 8265006124671490523280) (lf 93467883945996) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9445602263833815416992) (lf 11811930160) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 70927023808625) (lf 9150666016837537234984))) (node (node (node (lf 110510650499207) (lf 12013600776) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538124898317) (lf 1044916484390305812) (lf 33538124898317) (lf 33538124898317)) (lf 13134604257418583777378) (lf 3408183)) (node (node (lf 6641530511650192507012) (lf 16576544838) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 434227) (lf 6936714450018637217824) (lf 434227) (lf 434227)) (lf 62129856946281) (lf 783718703803252776)) (node (node (lf 121506572230797) (lf 103363220307976) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 90167336108068) (lf 68723839311931) (lf 68723839311931)) (lf 2023639) (lf 7084387477402337886232)) (node (node (lf 88255274378863047984037892) (lf 990868890010042380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 761937) (lf 12617121852) (lf 761937) (lf 761937)) (lf 141304224751809) (lf 9150666019036560490540))) (node (node (node (lf 774704907479523460) (lf 98415686696972) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130304812884139) (lf 8707908119275567382548) (lf 130304812884139) (lf 130304812884139)) (lf 61029808136231) (lf 3293521)) (node (node (lf 1253401) (lf 8117197971152999383048) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 8560081971703559094304) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 62129454063665) (lf 1035930178541109306)) (node (node (lf 1302559) (lf 129751499767816) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 93463857643562) (lf 139100905971885) (lf 139100905971885)) (lf 70926889492573) (lf 8486511165991677591580)) (node (node (lf 15503532199) (lf 129751768203276) (lf 15503532199) (lf 15503532199)) (node (lf 1531287651155091476) (lf 7382630470) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 3211529) (lf 8855446060660679245876))))) (node (node (node (node (node (lf 286725) (lf 8855446063959214129210) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 8707854071681992327180) (lf 26940786663461) (lf 26940786663461)) (node (lf 134705007206549) (lf 15838576710) (lf 134705007206549) (lf 134705007206549)) (lf 3178765)) (node (node (lf 10671497351) (lf 98415686828044) (lf 10671497351) (lf 10671497351)) (node (lf 103915728511117) (lf 87971265249306) (lf 103915728511117) (lf 103915728511117)) (lf 1108013067185963174) (lf 3162463)) (node (node (lf 84122774184073) (lf 6493920521460625080328) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564857) (lf 8560136014899087638560) (lf 1564857) (lf 1564857)) (lf 141303419314353) (lf 1116998270368809024)) (node (node (lf 10805829783) (lf 990866692194926600) (lf 10805829783) (lf 10805829783)) (node (lf 9298010295745849426076) (lf 990885382684540970) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 114852675792886373586534460) (lf 8264925058224903012382))) (node (node (node (lf 2483134469) (lf 9150620998433449492552) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 8707583860102396117012) (lf 128105521160329) (lf 128105521160329)) (node (lf 69825498701911) (lf 120953661784144) (lf 69825498701911) (lf 69825498701911)) (lf 3293467)) (node (node (lf 97317584773261) (lf 846775146571595802) (lf 97317584773261) (lf 97317584773261)) (node (lf 11745452199) (lf 792718204194914330) (lf 11745452199) (lf 11745452199)) (lf 108807456308923179341512744) (lf 3285391)) (node (node (lf 102815008776339) (lf 6936696422425988169736) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120705081) (lf 8560280130087163756576) (lf 8120705081) (lf 8120705081)) (lf 2056419) (lf 1135043455203901560)) (node (node (lf 106113677910161) (lf 8117288045344570212364) (lf 106113677910161) (lf 106113677910161)) (node (lf 70922862567457) (lf 103365904662576) (lf 70922862567457) (lf 70922862567457)) (lf 70927023726687) (lf 8855247895680004816936))) (node (node (node (lf 11208302727) (lf 9372081028500401651824) (lf 11208302727) (lf 11208302727)) (node (lf 95669055742114) (lf 8117360107336654782484) (lf 95669055742114) (lf 95669055742114)) (node (lf 141302345474209) (lf 15838593132) (lf 141302345474209) (lf 141302345474209)) (lf 3309867)) (node (node (lf 46731190542357) (lf 846775147645337642) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766697) (lf 127553684439066) (lf 106114751766697) (lf 106114751766697)) (lf 131957302001836) (lf 3383707)) (node (node (lf 33537319477269) (lf 765686708812726280) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638576050203) (lf 8117414159328276348964) (lf 34638576050203) (lf 34638576050203)) (lf 16980549845) (lf 9150341748868272947224)) (node (node (lf 11208532131) (lf 96766418878476) (lf 11208532131) (lf 11208532131)) (node (lf 15302557828) (lf 990888681353740336) (lf 15302557828) (lf 15302557828)) (lf 70927023611969) (lf 8264952087519248678956))) (node (node (node (lf 92919001391241) (lf 806229005090111500) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538393350157) (lf 1044916484390387732) (lf 33538393350157) (lf 33538393350157)) (lf 15906709733) (lf 3195197)) (node (node (lf 7822230220957885309060) (lf 135805524607056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1532083) (lf 8707601881097975398432) (lf 1532083) (lf 1532083)) (lf 62129856913457) (lf 810742500590780460)) (node (node (lf 103914654638221) (lf 990866690986786824) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977629) (lf 140748495257636) (lf 35738221977629) (lf 35738221977629)) (lf 1153058410315284712) (lf 6641584557038233780252)) (node (node (lf 125906229469349) (lf 1152998479011299340) (lf 125906229469349) (lf 125906229469349)) (node (lf 892941) (lf 12617367612) (lf 892941) (lf 892941)) (lf 9482770506747171700928) (lf 8855274920576303972398)))) (node (node (node (node (lf 1161947396767268868) (lf 8855446067257749012544) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 31338833158153) (lf 1062926485121908748) (lf 31338833158153) (lf 31338833158153)) (node (lf 135254360342678) (lf 120953661784134) (lf 135254360342678) (lf 135254360342678)) (lf 3293453)) (node (node (lf 1302673) (lf 806232304161914900) (lf 1302673) (lf 1302673)) (node (lf 130304812884133) (lf 738675005982015514) (lf 130304812884133) (lf 130304812884133)) (lf 62129454243941) (lf 3375457)) (node (node (lf 101715631349897) (lf 8559955857719852957704) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564851) (lf 1044923081460072480) (lf 1564851) (lf 1564851)) (lf 958563) (lf 1080981567977685078)) (node (node (lf 855771900802187414) (lf 1044909887723470856) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8523341855) (lf 93465870991402) (lf 8523341855) (lf 8523341855)) (lf 141304224653533) (lf 9150666011339979096094))) (node (node (node (lf 11074084997) (lf 8855464099248444571744) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123400) (lf 6936714443421567451156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1843297) (lf 14764720220) (lf 1843297) (lf 1843297)) (lf 3326241)) (node (node (lf 1543675923) (lf 806234503990509600) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 84667764621338) (lf 62125695688745) (lf 62125695688745)) (lf 132506789388457) (lf 3473779)) (node (node (lf 102265051635858) (lf 8117288043145546956808) (lf 102265051635858) (lf 102265051635858)) (node (lf 12416622761) (lf 1044923081863004192) (lf 12416622761) (lf 12416622761)) (lf 1859763) (lf 6198808653873847435288)) (node (node (lf 123705863938193) (lf 738667309400621068) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557105825) (lf 96764405792816) (lf 106115557105825) (lf 106115557105825)) (lf 1153061709118619838) (lf 8486403086197690269736))) (node (node (node (lf 9740061028098481635332) (lf 806225706286743560) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 846758098504220692) (lf 1417261) (lf 1417261)) (node (lf 17181712544) (lf 1044956067211837532) (lf 17181712544) (lf 17181712544)) (lf 3244337)) (node (node (lf 83418980840616371656237074) (lf 846775148047990832) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 106114751733905) (lf 8707854079378573721626) (lf 106114751733905) (lf 106114751733905)) (lf 62129856897071) (lf 810731505474502680)) (node (node (lf 33537050976269) (lf 792708306576998408) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 990882084149575716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 991351) (lf 8264916047727113371672)) (node (node (lf 8338730055520019054755) (lf 846753700457709580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 8707908134668730171440) (lf 1646665) (lf 1646665)) (lf 70926889525313) (lf 8265006130714777223212))) (node (node (node (lf 7379382255801213173892) (lf 1112482575844458508) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 9932881940) (lf 97318390292645) (lf 97318390292645)) (lf 16443613413) (lf 3547567)) (node (node (lf 10671562903) (lf 12013387870) (lf 10671562903) (lf 10671562903)) (node (lf 31339638464533) (lf 93469226123296) (lf 31339638464533) (lf 31339638464533)) (lf 62129722695761) (lf 1144008873016803372)) (node (node (lf 121506572181645) (lf 1152996279988043784) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472891) (lf 90167336222756) (lf 139101174472891) (lf 139101174472891)) (lf 1153058410315186360) (lf 6862963500321660567580)) (node (node (lf 8412526037914533249156) (lf 1044912086343876620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5839151123) (lf 8707908141265799938108) (lf 5839151123) (lf 5839151123)) (lf 3195139) (lf 8855274923874838855732)))) (node (node (node (node (lf 1204359) (lf 9150666030031676768320) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582308) (lf 1062926485256241164) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 123709890928797) (lf 770128) (lf 123709890928797) (lf 123709890928797)) (lf 3227925)) (node (node (lf 9731940489) (lf 98416223371284) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488486564) (lf 6936741468317866606618) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 66527500755017) (lf 3211625)) (node (node (lf 828750302635278472) (lf 6493947543058389352456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564823) (lf 990879885126402080) (lf 1564823) (lf 1564823)) (lf 2056437) (lf 1144037460319125600)) (node (node (lf 10625612834976808796184) (lf 8707529812508821061644) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325103) (lf 129753781469226) (lf 12819325103) (lf 12819325103)) (lf 139104664527037) (lf 6641602578033813061672))) (node (node (node (lf 1155205) (lf 9298240000213807661152) (lf 1155205) (lf 1155205)) (node (lf 32438747488291) (lf 8117306064141126238228) (lf 32438747488291) (lf 32438747488291)) (node (lf 70925010329681) (lf 140752253354076) (lf 70925010329681) (lf 70925010329681)) (lf 3260709)) (node (node (lf 10134659219) (lf 806237802793877540) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 10335420442) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 132506789159081) (lf 3449251)) (node (node (lf 18143888236557) (lf 6936714436824497684488) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 765702101975515172) (lf 12953526425) (lf 12953526425)) (lf 8121131109) (lf 7379400274593406222360)) (node (node (lf 123708011454609) (lf 738667312084975628) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595545776) (lf 1062946276331094064) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 70927023841401) (lf 9371954888128416448552))) (node (node (node (lf 9740205152083657170950) (lf 806237800914829320) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 33538124898341) (lf 81369229738004) (lf 33538124898341) (lf 33538124898341)) (node (lf 15504007331) (lf 1062977062791118952) (lf 15504007331) (lf 15504007331)) (lf 3391797)) (node (node (lf 117108525703317) (lf 103366106071100) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497287824) (lf 1044919783328120858) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1648386740367253550) (lf 1035914785378320414)) (node (node (lf 86322065875085) (lf 8707655911099364409352) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 990882084149657636) (lf 1548349) (lf 1548349)) (lf 2040055) (lf 7084360455804573614104)) (node (node (lf 55528894308389) (lf 8560136003903971360780) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874249) (lf 990895278289109052) (lf 57729796874249) (lf 57729796874249)) (lf 70926084087873) (lf 8855446056262632734764))) (node (node (node (lf 1155085) (lf 12013633548) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 8560280123490093989908) (lf 95119232770189) (lf 95119232770189)) (lf 61029942616135) (lf 3293511)) (node (node (lf 14429642899) (lf 630578719320277000) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 792721500045443104) (lf 101716973625493) (lf 101716973625493)) (lf 62129722499121) (lf 1035926880006225972)) (node (node (lf 8117414157133615939732) (lf 1062924286098538504) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557073053) (lf 8117360119431282688042) (lf 106115557073053) (lf 106115557073053)) (lf 17114833147) (lf 9371756723147742019612)) (node (node (lf 6912598055) (lf 120955675049996) (lf 6912598055) (lf 6912598055)) (node (lf 117661972979858) (lf 6308888646) (lf 117661972979858) (lf 117661972979858)) (lf 3318163) (lf 8486403092794760036404)))) (node (node (node (node (lf 872488965) (lf 9372062987713613070400) (lf 872488965) (lf 872488965)) (node (lf 128104984289445) (lf 8117261028144852451348) (lf 128104984289445) (lf 128104984289445)) (node (lf 123160135106716) (lf 17180917840) (lf 123160135106716) (lf 123160135106716)) (lf 3162395)) (node (node (lf 11879456905) (lf 98416223698964) (lf 11879456905) (lf 11879456905)) (node (lf 61027123585067) (lf 792718202181648410) (lf 61027123585067) (lf 61027123585067)) (lf 66528037642313) (lf 3162479)) (node (node (lf 1270031589472165906) (lf 8707556831907562078216) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 9076653869361316282518) (lf 120957017227296) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 2056439) (lf 1144040758854008934)) (node (node (lf 88521357631641) (lf 6051252709085342334988) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325151) (lf 8707854088174666743850) (lf 17114325151) (lf 17114325151)) (lf 9445872513899808129212) (lf 9297933724652820332584))) (node (node (node (lf 1105927) (lf 9372081019704308629600) (lf 1105927) (lf 1105927)) (node (lf 1342104577746755618) (lf 8117333085738890510356) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 53332555735073) (lf 17180917854) (lf 53332555735073) (lf 53332555735073)) (lf 3162411)) (node (node (lf 7748434236364146507923) (lf 990890335318802468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 1062934181703188506) (lf 132503030849709) (lf 132503030849709)) (lf 132507057823917) (lf 3416479)) (node (node (lf 33537051025421) (lf 8117306057544056471560) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622809) (lf 8117360116132747804708) (lf 16711622809) (lf 16711622809)) (lf 16980582645) (lf 6641584554839210524696)) (node (node (lf 1335331) (lf 8117333081340843999244) (lf 1335331) (lf 1335331)) (node (lf 15369674953) (lf 127555160834096) (lf 15369674953) (lf 15369674953)) (lf 70927023808609) (lf 8264925065921484406828))) (node (node (node (lf 84122371432581) (lf 990890333439754248) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964941) (lf 1062930883168223252) (lf 59926403964941) (lf 59926403964941)) (lf 13134568226422340206628) (lf 3424567)) (node (node (lf 7822122132367603810436) (lf 120958292295750) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 483379) (lf 738678304516898848) (lf 483379) (lf 483379)) (lf 62129856946257) (lf 810740301567524904)) (node (node (lf 121508719730843) (lf 8117414143935113560072) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 120957285662756) (lf 33539064504365) (lf 33539064504365)) (lf 2039929) (lf 8265006119719660945432)) (node (node (lf 88255274414891845003001860) (lf 76972122750988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 893009) (lf 120958896275516) (lf 893009) (lf 893009)) (lf 141304224686305) (lf 9372026947921477763116))) (node (node (node (lf 85771571798148) (lf 135799082041356) (lf 85771571798148) (lf 85771571798148)) (node (lf 130303739125901) (lf 1044916484793237524) (lf 130303739125901) (lf 130303739125901)) (lf 108203214782563847118798886) (lf 3342673)) (node (node (lf 18143619768341) (lf 8707493781512778776584) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002839869819446395028) (lf 8707655924293503942688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 70926083956785) (lf 1080966174814896186)) (node (node (lf 18144022454295) (lf 9127706632) (lf 18144022454295) (lf 18144022454295)) (node (lf 7084401006900703232156) (lf 11409080362) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 70926889492541) (lf 8855446047466539712540)) (node (node (lf 15503515811) (lf 9396142092) (lf 15503515811) (lf 15503515811)) (node (lf 14832804051) (lf 140746078945350) (lf 14832804051) (lf 14832804051)) (lf 3227913) (lf 8855473082258443518004))))) (node (node (node (node (node (lf 155655) (lf 9298239979323086733370) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 990868891218182156) (lf 26940786663433) (lf 26940786663433)) (node (lf 1098999269653364884) (lf 901190) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195149)) (node (node (lf 11745239175) (lf 135799082172428) (lf 11745239175) (lf 11745239175)) (node (lf 130304812916909) (lf 8707583863400931000346) (lf 130304812916909) (lf 130304812916909)) (lf 135255501365414) (lf 3211615)) (node (node (lf 88520954929289) (lf 6936642379230459625480) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515687) (lf 8707709967489032486944) (lf 1515687) (lf 1515687)) (lf 132506990739632) (lf 1135012668878323776)) (node (node (lf 12819112095) (lf 1062924286098653192) (lf 12819112095) (lf 12819112095)) (node (lf 9298023808193998979228) (lf 93464797249578) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 141304224768221) (lf 8486285987109820284958))) (node (node (node (lf 2483200005) (lf 9150666034429723279432) (lf 2483200005) (lf 2483200005)) (node (lf 6789194545579406164104) (lf 720657311621971988) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 53332690001951) (lf 127550328914000) (lf 53332690001951) (lf 53332690001951)) (lf 3178785)) (node (node (lf 97317584773257) (lf 98416626024474) (lf 97317584773257) (lf 97317584773257)) (node (lf 12819226795) (lf 103364428267546) (lf 12819226795) (lf 12819226795)) (lf 108807751488355205487591464) (lf 3309935)) (node (node (lf 837756402579759250) (lf 720650711867850760) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825541145) (lf 8707854082677108604960) (lf 3825541145) (lf 3825541145)) (lf 2056403) (lf 1144050654458658936)) (node (node (lf 123705863954577) (lf 8560009903114404757516) (lf 123705863954577) (lf 123705863954577)) (node (lf 70922862469153) (lf 11811733552) (lf 70922862469153) (lf 70922862469153)) (lf 70927023595583) (lf 9297969753449839362088))) (node (node (node (lf 1237127) (lf 9372081032898448162936) (lf 1237127) (lf 1237127)) (node (lf 102266259734699) (lf 8560081965106489327636) (lf 102266259734699) (lf 102266259734699)) (node (lf 17181712604) (lf 1044956066809102428) (lf 17181712604) (lf 17181712604)) (lf 3326251)) (node (node (lf 46732801155093) (lf 93463857487914) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833321) (lf 129752707727386) (lf 132503030833321) (lf 132503030833321)) (lf 138554573168812) (lf 702645114417414168)) (node (node (lf 33537319477261) (lf 93467615510536) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550665754) (lf 8707709969688055742500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16980549813) (lf 6420241640352802766872)) (node (node (lf 11476967587) (lf 8560081960708442816524) (lf 11476967587) (lf 11476967587)) (node (lf 1468229559387750471) (lf 8560280138883256778800) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 70926889590897) (lf 8486313016404165951532))) (node (node (node (lf 110512261177481) (lf 806232303625043980) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477755949) (lf 1062930883168305172) (lf 59927477755949) (lf 59927477755949)) (lf 130307766132901) (lf 3277117)) (node (node (lf 2080579607) (lf 140754065293392) (lf 2080579607) (lf 2080579607)) (node (lf 1466531) (lf 738678307201253408) (lf 1466531) (lf 1466531)) (lf 70926084202577) (lf 864785696119324716)) (node (node (lf 121506840682637) (lf 1044909887320539144) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311925) (lf 990882084283973668) (lf 68723839311925) (lf 68723839311925)) (lf 9445854497302812360888) (lf 7084306414808068325404)) (node (node (lf 6641602578041397330052) (lf 9395896332) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7584096337) (lf 140750105870396) (lf 7584096337) (lf 7584096337)) (lf 9482770506747171569856) (lf 7822284274044454305838)))) (node (node (node (node (lf 1106053) (lf 9150593972437638709312) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 8707908114877520871436) (lf 57727112224777) (lf 57727112224777)) (node (lf 16510541974) (lf 127550328913990) (lf 16510541974) (lf 16510541974)) (lf 3391763)) (node (node (lf 1433745) (lf 806237801720135700) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 8117306067439661121562) (lf 130303739076749) (lf 130303739076749)) (lf 66528037642343) (lf 3457381)) (node (node (lf 6789122479188201341064) (lf 8707529810309797806088) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466535) (lf 1062937480237989920) (lf 1466535) (lf 1466535)) (lf 958547) (lf 1035951069262037088)) (node (node (lf 1318945) (lf 1062924286232985608) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 120957688315946) (lf 12953575599) (lf 12953575599)) (lf 141304224653501) (lf 9298239963929923944478))) (node (node (node (lf 1122437) (lf 8855473106447699329120) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034107016) (lf 738671707447132180) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 53332690051153) (lf 127558113624156) (lf 53332690051153) (lf 53332690051153)) (lf 3178789)) (node (node (lf 1812111379) (lf 846775146974248992) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681343016) (lf 84668704145434) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 136904835899593) (lf 3252619)) (node (node (lf 102265185853586) (lf 8707583853505326350344) (lf 102265185853586) (lf 102265185853586)) (node (lf 12416622745) (lf 9445777888822361391136) (lf 12416622745) (lf 12416622745)) (lf 1728691) (lf 6346382606463792283672)) (node (node (lf 106113677861009) (lf 90169349013516) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197728433) (lf 11811815472) (lf 141300197728433) (lf 141300197728433)) (lf 140754603131070) (lf 8855337967672552390696))) (node (node (node (lf 9740205143286557491204) (lf 806229004821676040) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 103364025614356) (lf 26941055131685) (lf 26941055131685)) (node (lf 140752589652128) (lf 1062970465721352284) (lf 140752589652128) (lf 140752589652128)) (lf 3260721)) (node (node (lf 83418980840616371454885892) (lf 98418102501424) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7084346957107568115856) (lf 990876587799576602) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 69826572574767) (lf 864774701003046936)) (node (node (lf 88521223397517) (lf 96766150443016) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150620029082) (lf 90166262284324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1040503) (lf 8855211858086892765208)) (node (node (lf 1351717) (lf 103363488743436) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 1044931877956026416) (lf 57729796874311) (lf 57729796874311)) (lf 70926621089889) (lf 8855337969871575646252))) (node (node (node (lf 7379454313395251101828) (lf 806241099718197260) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915728511147) (lf 127553281785876) (lf 103915728511147) (lf 103915728511147)) (lf 15906676901) (lf 3162439)) (node (node (lf 10268893319) (lf 1062977067421630568) (lf 10268893319) (lf 10268893319)) (node (lf 33538661720085) (lf 8117333092335960277024) (lf 33538661720085) (lf 33538661720085)) (lf 62129722695729) (lf 1080959577745129518)) (node (node (lf 121508719730837) (lf 9127460872) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021045) (lf 8707908128071660404772) (lf 139100906021045) (lf 139100906021045)) (lf 2056315) (lf 7084324429206577840156)) (node (node (lf 8412526040113556504708) (lf 1062926485121794060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430150867) (lf 1044938475025793084) (lf 14430150867) (lf 14430150867)) (lf 3227907) (lf 8265006135112823734324)))) (node (node (node (node (lf 1335431) (lf 9298239982621621616704) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 1152998479011627020) (lf 97318121824393) (lf 97318121824393)) (node (lf 139103322218653) (lf 15570108496) (lf 139103322218653) (lf 139103322218653)) (lf 3277077)) (node (node (lf 10805715085) (lf 990890334245060628) (lf 10805715085) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 765696604417376282) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 66527500754985) (lf 3228009)) (node (node (lf 828750302635262088) (lf 6936669400828223897608) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2023615) (lf 87967239110688) (lf 2023615) (lf 2023615)) (lf 2007267) (lf 1080990364070707302)) (node (node (lf 10625756950164884652056) (lf 693631313126834188) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 11409408042) (lf 12819325087) (lf 12819325087)) (lf 139104664395965) (lf 7084324435803647606824))) (node (node (node (lf 11074183301) (lf 9372026976508780085344) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702001000833058) (lf 8707601874500905631764) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 53332689952801) (lf 15570108510) (lf 53332689952801) (lf 53332689952801)) (lf 3309861)) (node (node (lf 10403094675) (lf 846775147242684452) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678120) (lf 990876586591518746) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 9150666052579048063144) (lf 3473785)) (node (node (lf 33537319477275) (lf 738665110377365512) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711688377) (lf 8117333094534983532580) (lf 16711688377) (lf 16711688377)) (lf 8121131061) (lf 8412417942723020161048)) (node (node (lf 7084274890716363292816) (lf 765688907164893196) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9445602264933595480224) (lf 96764405874736) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 70927023841393) (lf 8855473075661373751336))) (node (node (node (lf 9740205152083657170948) (lf 846775145363636232) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 24741897609229) (lf 990873288056553492) (lf 24741897609229) (lf 24741897609229)) (lf 1876069) (lf 3522869)) (node (node (lf 117110136316053) (lf 990895284127760444) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827363070096) (lf 1062934181837635610) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1648386740300070958) (lf 1080950781652107294)) (node (node (lf 121506572230805) (lf 792708308590264328) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026805) (lf 90166262366244) (lf 35738222026805) (lf 35738222026805)) (lf 2089207) (lf 7379508360984463310872)) (node (node (lf 88253503491431971867082756) (lf 76971183226892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012041) (lf 1044938474622861372) (lf 15638012041) (lf 15638012041)) (lf 141304358969585) (lf 9150593961442522431532))) (node (node (node (lf 1206988891270258692) (lf 16577036300) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130303739125925) (lf 8707854076080038838292) (lf 130303739125925) (lf 130303739125925)) (lf 57731273252903) (lf 3244369)) (node (node (lf 14429708439) (lf 630578719991365640) (lf 14429708439) (lf 14429708439)) (node (lf 6936804533563976614036) (lf 96767761055776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 70926084153425) (lf 1080962876280012852)) (node (node (lf 8117414157133615939724) (lf 120955406614536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472877) (lf 103365502009386) (lf 139101174472877) (lf 139101174472877)) (lf 16980598971) (lf 8855301932278463594524)) (node (node (lf 11342766243) (lf 9396011020) (lf 11342766243) (lf 11342766243)) (node (lf 1744981) (lf 127550328799302) (lf 1744981) (lf 1744981)) (lf 3547567) (lf 8855337974269622157364)))) (node (node (node (node (lf 1409359877) (lf 9372081002112122585152) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 8707556838504631844884) (lf 101716168319113) (lf 101716168319113)) (node (lf 138553499295900) (lf 120952588042320) (lf 138553499295900) (lf 138553499295900)) (lf 3195163)) (node (node (lf 11879587985) (lf 806232304564568090) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 96767358402586) (lf 11879702699) (lf 11879702699)) (lf 66528037642281) (lf 3211631)) (node (node (lf 1270046982769180699) (lf 693629116787933192) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 3825639449) (lf 10738188320) (lf 3825639449) (lf 3825639449)) (lf 2023651) (lf 1117024658647875696)) (node (node (lf 106113677910173) (lf 720652910891106316) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 8707908131370195288106) (lf 1581121) (lf 1581121)) (lf 9445872510601273245884) (lf 8855220874082240544808))) (node (node (node (lf 4764803079) (lf 9150666050922397696102) (lf 4764803079) (lf 4764803079)) (node (lf 1342104577880973346) (lf 8707628896098669903892) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 70925010313249) (lf 129757942218856) (lf 70925010313249) (lf 70925010313249)) (lf 3195179)) (node (node (lf 1220629) (lf 1062947929356861476) (lf 1220629) (lf 1220629)) (node (lf 106114751783081) (lf 84669777969178) (lf 106114751783081) (lf 106114751783081)) (lf 139104396091565) (lf 3441021)) (node (node (lf 51129237069837) (lf 738665111987978248) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 8707655926492527198244) (lf 1531963) (lf 1531963)) (lf 16712114405) (lf 6862945483724127797272)) (node (node (lf 2617548835) (lf 765688908775505932) (lf 2617548835) (lf 2617548835)) (node (lf 15302557896) (lf 129754184122416) (lf 15302557896) (lf 15302557896)) (lf 70927023808577) (lf 8855220876281263800364))) (node (node (node (lf 92918464454789) (lf 1062947927477813256) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538393350181) (lf 9932767252) (lf 33538393350181) (lf 33538393350181)) (lf 13134604257418583777316) (lf 3473719)) (node (node (lf 7822230220957885309074) (lf 12013256774) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 417827) (lf 738678305187987488) (lf 417827) (lf 417827)) (lf 62129856946225) (lf 837761899331797032)) (node (node (lf 88521223348365) (lf 8560136001704948105224) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064504349) (lf 127554355527716) (lf 33539064504349) (lf 33539064504349)) (lf 113643749955258445950943288) (lf 8855337958876459368472)) (node (node (lf 88255274414894044026257412) (lf 1044912086343794700) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 663565) (lf 12617236540) (lf 663565) (lf 663565)) (lf 141304224686273) (lf 9372062976718496792620))) (node (node (node (lf 94567664820356) (lf 1044933529236733964) (lf 94567664820356) (lf 94567664820356)) (node (lf 103915728511141) (lf 1062930883302752276) (lf 103915728511141) (lf 103915728511141)) (lf 108203214782563847118569510) (lf 3391829)) (node (node (lf 18143619768329) (lf 5682263782215928414216) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857884217955877012) (lf 792721502729797664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 141303419347177) (lf 1008911879311720512)) (node (node (lf 34636831121435) (lf 140746616209416) (lf 34636831121435) (lf 34636831121435)) (node (lf 9298023808194401697964) (lf 990885382684459050) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 70926889361469) (lf 8855473069064303984668)) (node (node (lf 15503581351) (lf 140746884644876) (lf 15503581351) (lf 15503581351)) (node (lf 121510330785941) (lf 14764703814) (lf 121510330785941) (lf 121510330785941)) (lf 3260681) (lf 9298239976024551850036))))))
set_option maxRecDepth 524288 in
private def p17728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11946404d19806a020a68bc2450026020a68ac029014201f22f9c6450be5344e14780330105344605282890101343e2cf860a9a1b11942064d0b866608a2684c445083d0f1e23a83c69a0f152417f4d058a06340e2c684c6802f029c017846f0506086c1e281e903d6152c00b806b0212043417d4d018ca20aca072c0e503ad33fe26284c90b1a142a67ec0b907e933ee00c81ea99f311bc66340e585d6037e072801101bd33de139824499eb04e435d4cf389fe166a678c46f0076333a63ec27318f918663228618994b09dc6524cef80120f2a676c09b008206740c3818519d71a140354ce98b1a130a630c025038201dc6308c6e99cf0cb417d4ce5865a152c17d4ce3814a3386144822e99bf0e7c0dc4cdd807611bc1e24cdb873215e42d743018d220c0266cc29f0489335e22b84c499ab025c6454ca5807611bc1e281c70a8a07bc0f5832d1949317e0868c5e99a7140423384c499a3071c1244cb1872a33022a2c46d099215141e24ca581b20bea63fc66f0bf131f6280846509891d9e264841907891af601880e28d7702bc08e46b9838208e235ac02703c2033c22b83f707891abe0de833f04911ab604b8c908d57041c34246a7815e0482352c47507951a76269868b0ce91a5e016821b00d51a3e01c840307891a1610b82210639085600e821488ff154423f447d8aa211f2204c55308110fae2a983ea8ac315342b0455f8a9a157a2d4c54f0b5119a61728cb08c1f1ad430746478cd2191a31cc6690c7117b635d85ec8c631aec31846738d561a3a059c6bd016517be35785ee8cbf1abc34b465d8d5e19ca2f5c6b90bd5196e35c869c8caf1ae434245118d5a1442180c65f0601183e32e83008be3196c18040b38c1e02ca006c5f1001917b62f6800c8be717cc00645ef8bde00322f5c5eb00190fce0a7807c81eb0fcc07a45598676195a0ffc55903fd12162ac84848d47155463e456d8aaa15b22d8c55518fd07ee2ac81fa8b57155c2d5435385ca0d4a2d7c5570b610d36172834c8ad715542b545678aaa159a2b2c5550ac914b62ab85ae817b0ba405e42fb85c60bea244c559091112062ac84808907156424144878ab2121a0e6c2e70399102e2ad840a881f156c20745238a4614b2258c2770ecd0eee25883ba8d1310ac35186a50d1111c601d840108e20f121d5c09f0212330c110821718ca0eac0db426d84da329230bc2a10c2d1a2e34586a6999f0f641e14ca5853e1d9a301c5a509a90eae632809f07560afc18e804701250c9e0508602842b32940278327042933360528c908c07059c039c02900f901c63348602801f01c4007807283e300fc65241e983e2004c0f44ccb83120c72336c6450c491986180866d0cc1187e35d861e8c0f1aec3034cc983c608aa663c03b078531661728c58998b0a9c18e4cc3808200ac035434f85ca0e5c1a74cc185ca0d3a30ec61d01961ae43084cbf842631e265ec03102aa02dc0714cbb87ae326a65cc0ed192d32de06586138bf6015e35d861280ab015c0008054862b0c541d945fd8bfa1abc32646158d5e1852313c61d0d72189a33fc04100520254037462d8cd218b22bfc57f181506661d081988c37186c33f4cb5815e0322659c03304ea020a658c5770699199635d8664995f0cd41d94c8984ea3222333c6a50ccd18ae352862a8c7b18f435c8648995b00d423583c2995702dc0944ca9812e059c03e4ca78ca219ea296c30f0a5a120a652c01d00a1188e35286229947071c0f5427f84fe0b3a650c2e905ce006a64fc2130f5d10f6616843d163d19463458650993700e420183c0992f01bc0368339022531960c281870639103601783c281eb03d420645ad8aae0e642d645698aaa15a2362c6af0bf90d1e16e8119068d1b0e36286c296b306ac1db466b8cd619b436046638d8a198a358cc9b05b519662aa833b192d195e2aa84b10acd18ee12b8b588bef155464b45278a4e166a10ac2150602319431d4297897a0a5a179c5f70cad0b6e16d82f28aeb155c2ba85aa8ac70c042b186590d8a1ac217fc2e305fd3276171832b05f5326e32a86b28d231aac3484c998aaa150c19885668c371af430d448588a2121232ac6bd0ca916b62bc85ac83ff07fc2434c978a7a159a64ac54905f90be617182f885fb0b8c17e4767838e091230bc1c50401167e352861685ef0b8c17b459d8b3e14542ce44558ece1e8c1af87a886a30b942bb83508777155429f8c7e86970b941a5433d8aaa0cf20fec55903fa115424141178a2a149c2034111822e0c2408843b787760c141db4c93902620dc2e8883a9083205442085b9108532460b38c8f806a01f2646c15f0d3300c403e45f58bea1a62645c28f191300cc03f4c87866608b4642c3130769320e018816d00f915b619b856c990300d41e1422f806a01fa078c0f1022907ee0fd8486845708ac183822e98ff0cec2b5433d867a15aa63ec53f0ac931ee30386bb0c9531e61e98c7098ef1ae431e4c75850201fa639c021041e0142322c5f50c8918de34586368c7f1aec31f4c71807e0142637c29b047131b60098c6b84fa01fa111c22300dd31a6037806d067208a2337c6b90cdd319e31886bb0bf53196362865898c7086c0374c618c7a1ae43024c5f820e0c7262ec5f918b71ae430e46338d5e18ca1f5c3eb081131661cc8579069d315e19a81a90225) (ReplayFast.packedGroup 6 0xe5c092818c9bdb0f846104147828e05345104deb808200b46504cfb802233ea59ac25b04d22cd26f4c1830255379e04f82a3030e024a661c109198537961438de38b32132a6f0c273098936ce1438db2970f25f4273897e952f2a5c6a38b869bbf2d4c12b8b82823f060408f4ddd853e091a6dec2e905ca04b2658c21f00d5231e1248cb10489156e0f7855b09911f462d287d09173152417c42df9172231c12b82de9b6304146614d9381da044a021c0a70085319604d8c648d87009c36145738aea15ca6c5c2511b610c962e4832498c3094c6304d7f803a362a248c3cf1afd123e248848e99a70a0c6694cc18056364a1f9c09707e501ee052807a8f7311143dc455b86de33022acc3731b7903d62ad80f48a7f14fc2ac42df85ba0b7c11e47298e4e1c242e4872885af029c1d682d69bb717ac2fc80509bb30b7416f825b0479375e0a9841e9bab0e9c15a44cf899e10aa006c59f0019374e0518c749ba318bc63b823c9b9f0b8416f85ea8d570f441fd404582ba1082021c04300da1aac0374043808a010c62f8685001d3736148807e8d2f042434b4223805e0f5c1114dcb88ea1c5a655c27d010519a66af816d006202dc6558cbd025a03742108547072e19a4197827505f1351e0998d469b930a3c2644d25826634926e3c5410ac93716319864c9b8711ac6634ccf8072333a06cc0d903d1319e63381d69b8302946474dbf82ce3462335c0310105198e1f7840a8ca70f4c352458380de12b46c445738a5a16b41c9838281d3109c07445338a96035c69a43a98cc6194a192c3250a660d6c2b983a90cd6160a6dec32b1b77151c17c425d84d6097459a45618a6e15826dcc53d0ac90e6e1cd852c9b6f11bc0f7456b98ee08ea17ec591083d0796196854903ca0bf22a1c46f09890cc62a183310ad52b06198854305f10dee237828d099104fe1bd8420826b04d4542813f163904d609a81491581343e68780769b6b0f6c4fa4db38b32131a63dc2b518f601da6d8c343024219b46b74daf8052025403f4dad82e2347a6d5c15b010536a60e08c6e8b2f165c2984da582ba36926d3c20904c20ae26d2c3490255368e0e0823c9b43055434c4d9f84be363268fc0331a3d3676019828b00fd347e14580828d3b11d414d869c86730ce411345df8bbe06ea35dc1330d75199619782f686d705ac0414271802204b20cec343047901ce0208073033a024a0c8c0af00ae187c33280c90237046c0c8836a802709c400946a98042347a34ec69d07f5191e26986470d511146228848080a7014c30980c898ff31fc0294c79807e0f4c63c8c7f0d4931960208221042e31940494d9b8c4a191411e407b82ca0a1403d4121868605040904d9982b601ca6cbc32d05ed36560b2807a9b2702d408280e08a1f0a342874d9189f60fa2668c27719a1004e04c829f00fe004c1224d8f852202026c6c3a10571362e0a380769b130f5c206450f838e0d2412443fb807e0f2a1fcc58f09950fae1fd850f07f103a607483ea8ac30c842b04d878b4a13423f8c2ef0fe1361601a83c480e301c41f447cb89fa0fa22b1c2ef0e61081e24d82070ac51f0600883c48f630b241db476f805e0f123b6c39d0a591dae0b88082892700ec1e243598eda0d643b583570edd0d663b6835906be1f0a247c4930f62123c3d6476d8eda1f041b287ca81df05a41c140eb81de03ac00d4d8382c6100c01c80e28d7b0b8c17486bc904b0f7442f47b982d2164421146798c4619e2361c20b05de0782305c0230c151b060f6851705f51a361ee89fa8c1733d409c86230c1601da2afc6c30d1912861ef89c2893f084c1058940893b14dc2af42f38a720da416d858505e61b02249c49f09262092248c491093a12843dc4d8187ba22626bfc3d112f135f66be8d7f07a625ba6bfcbf11afb0f3c1ea89629af70f9460c4d45805235126b3c12d1ace04a26bcc171050a02026bbc153025135d601a83c099d7029c6754d73825a00641244d71807e0f226b7c29b047533062a3857719820d44182839509620be26b6c271045d35ae2fa86749ad315dc1244c75806631d26b3c3970cd1357e018816d0105347600f8d1c9aab35541ec8bdb07b60f746af8ba49abb14046ae4d658512358e04c822e9abb00d414484651ab9357e01a8bdd1abe2f8a655c155195535860b38d109abf0a2423285011abb020c1e284190995356e19f812c9ab314042624d5788ca1a3a6aacbdb07be273a34dc1c10bd918e60528c8c8be318e434d407180e219f2059c0b30be11236249848d03b5354e0e081da9aa319b40904d4f87b232026a6cc6703b534b606c8d2c9a97082439d4d0d87ae34326a4c15b00f9157e190855e9a8f02bc08e4d458146350e144807e9a83118c23685309a7f00fc00f83d30d4a31fc68e4d3d82b634ee04a8c8e997332e40364d398056100c34780dd01c6152408582f88313024c0c4818b0d0a103e18e810b198503de07b840e9a6f02dc00d81c5063a062c15180929a6b0cbc17d4d33838e09dc0f54d318082027434b4cc5854a3312631c02d008202746314d2f82ae02dc0964d2d83d212d42624d2b8c7e08f208ec1810239332e0c58cca9a5302dc6558421025a062c33441978c4e065a693c6610d05349605780ca880b164c20284209a4733f42984d2188de1a3a68fc20f18f13476080804e9a37)) (q (ReplayFast.packedGroup 6 0x3b42718c18847f136c23a80ed813a08bc0148013008208fc0498bfd01da01ac1638716847f0274117824d0542121c15e4123825635146b48c3f1ad208fa076cc8f0052364c0768307060a06346cc812300360734295851708a6101c1e2423f87ba305a0b9c4870e2d04ae3b689af0eda27643b681731c3235a4095823e870b10dc344423f9346010404e809313ce27e423a824d13f608fc12a89f7139e00bc21b82d317fa1134387423f80820274049817b079e138c23a8993137627dc0178cd9086e0cd40e582030442332c4cc8d470c4a187c2fa8687094a10ac22b85031bc104ae6b48e1902e61db44d182a1053e0a644f389f913f609344dd825513260704271847509a61a7c31f823f067e187c4fb89cf07b6351c4fa89990b32057409583851bf20e0a3bfc3db14051db61ef8b530eda0f7c5f8476d87be195c0b982691c322f6c3b6802f013a01040498d6917fa2c4c60a847518320b4c21c476d853e377a32bcd69085b0f7c60b41738cae26bc32b817313b10ffe1ed89da82e7195c4d18657132610b46b48e19005e027432b876d13f20104271847501262ff40bd89fb13ee10dc1ff8221042e332c4cc8d470266187c343842b0a060b4c0b9877e87ff010404e8093066a0ffc14387f985de273a1ffc09d0082024c0358d9307fe0cbc281844d0ff11db614c829f0542121c4fc84e30eda27844c889b707b6276c4ee86b90c7e1a7c32086330382009c30189e50a0616346d984c313a227323b6c4e31c39195e1ef842d93ce2d4c2168bf089af0f8c5f9442d885a2c4a246c3e3162910b670c8d87008202746b4848d012600bc1f184d717fa297c0178041013a024c65c8025085a3052267c0070d4910b60e0847502f6306460984390a0616343fe8bef098618bc1de8c770cae106c35c842d099d10e62268c1d087216943b688308ffb140c169858d17b6130c177846d05fe1ff25fec1fb090e01ac1838d9289af305426ac47518322e0c609827310da34140fe844d183a10e43e9448d804a0a6414f83e31c3e2fe452a8b7b17e6070435c86410c7e18cc34f8bfd09aa123426b4e218b1a17925fecbf50b4a2ff42818e209c3f11d414c8e1f03821ae4320863f0c661a7c26984d909c2009460c8a5f183a304c710c58d17dd387e14f8b829c3b11d404e82bd8e2e0af43754d879ad2305a323c6470d711a262d286891b0d0cd60358335059d36961e78da49c370f746b48de49c330f7470ac3e513cd37961f289ec869705cc1a5407398be0a8403940c9804e051417780c89ad3027402082229a4704ec67bc3431853070412a8d9b0d4d2e2e0208de718be0a845c54bef9b66130c5ed89d188ae077e17781de84b309646a949bd80520274188831b18ca0aec03f489b9136226418e486d853e33da435c86d10d60c72332c9b704aa273231ac9bd04aa27422cfc86b04aa21c2293c9bf04aa274a28cc59f0c6910ae21585a513fd003e332800e85ab010404e82a301260e4416a43ef8a32149a031c06307dd2e2e020809d0126068416a440f9b62103a169c2870a060b4a59ac041013a024c0d082ce8b6332c40c181b9088e2cd409785150aee336c2d885e4966b04bc0948151069905862cc81608c770f946144597886e348a2c5c58b0b2d097612e863b17150d660a1814914c10d2e1a5835887ff010404e83fe904f2cd45ed43ff81260b5419ac0ed066a044a05cc3ff01720372411c48f104e208c24b87ae85af2fbc2738be683cb05a41d682870b320e1c6f281e505ad231e6b488c69a47110461e4405880a10842c48d229bc718c40eb47b58382067230dc28709890fe614383f88207186c081436f86de038a3d5c7b30f6a170c3d54d358a02378a694c5990991051e0a38bda81c30ba4070441d82de10721d7c20f1aa50b4e1d782d284ff0eb413f46978a9234d2053c0a70d2d0fbe6508c5e867b150419e416182ba107a07cc1571a5103960ab84208013002407240b581f2102c28c83ef016a33040b082f8883b107470a84209c2f0d0c2b54e158b221132211c163084537a60a98de895a7084c63c45a989be13bc615455f874e066a070c2e301c1110e2d4855f08850fce56b847515a5004600883f29b2b0d0c6b740118022060c0a781288b030a2c6ca44bb84ce160425d4da588ea12926bbc1831b4932c60c18d76821b00b40868cb09c2704dc0808cb585de32d2708c3f70195189e25a8ca2833304dc08f86270331383e26f82b49c1b31bc31e82b4819705140654e0b8202297a1c9c3930a592be61ed8af886d704dc08fc343023d03d6018827906d503c607a80e301ba0cbc0784e0989ea099c6c64e0787420ad2702c29b1979328e019827519451ade0b68420856b0a6c12882b48d231a4435b4e0382b20a52700c171052937fe23a83969bfb138c6e540b58056041405a80dc9bab13f46ea4cc584a23632092c01b016a331207cc105016a03e2079c01b0496024c0798124833306040cc4df189da13745e74d1789d613ec62a443d886e10f265ec2511be1066609b81988cd305c413c8d16827f32f40aa8d5f027e19a26fdc00b019d37e61958cca85d70bac0684df787b625926fac15b084118760808d47026602bc30e4df384a204dc1a18d6f0cda047a138c2790692056413880829be30e841a182b50ad619226f7c15b02550e5e14d84d2824b) (ReplayFast.packedGroup 6 0x600080191a620104053809d021a379c10d802d18c6088c031861705420714228848104fe1b02000c019013a04d463a89a3013a006463a813513b2068404e801918ea010408e8135043634c4000810502160624049818d13f60e4414182ce8003068404e801918ea010409a821b005a06dc069801918c60f340d1819d09c60a6423a84d30d421974352800700021a7c30f805707b602740d08c75026a34c407d81b913ee264c4fd89f51a8e05844cc41b9932627ec4e78e1119b906de00c828313f5068e04e801918ea0104111813513f106861ee819d813a04d400c8c7513cd04d61ef813481af3374141846f01ae07a20c4c0190436027412e4135803234c410d83e507c630646098cdd050611bc0f48d290a65042e00c8d3102160414020811d005a027469b40d3866a024a00cc01901a604d443b4177867e37a2069c02f013a010411180190a42147c2898319063635140098c8f08e607346c2801b01a6101c6cc80bc826b0f7c4718019826a006460d83dd13fa35146224135803204d20b0c28702c23414226413587be306a00cc041003204760178ca08087060c0974019808600646a2809d1906024404e8d45190603b61ee83db186103561f08b1481233064039c3e1182501a6647802b00da03546ba4019808601cc034801913ba0f7c5fa4019808601cc034801913ae02441ff40b584e63772048c091013a010c03980690032275c020840307ba278405a829f04e607940498ddd1a0a05dc1a740b58086006403980690122265c4d6899f136e07040f28665139a04dc1a18d9b023d0246021807300d200644eb8041005602dc00d818901da0ffa00cc3df008601cc0348091016a135c020809d053e024c07b802b01e60064201868f07ea0f945fc82731a82067412340b5808601cc0348b49004a2ab45bd8257023a135a048c04300e600ac02080b70036062407683df09ad01ce0158041013a379c66183ab0d0a088467680b480d301a409a89eb047e01a4021813513d606dc04e8041044601cc1e784750056100c3478091053e03cc049801901ee0fd41ee8a0d04e637746a0819d9a0a05de2bb844d08350246021868f08ae27ac271899b136602444df8203038212940f286950a4e274c31f819c826b0f7c0348c14823b0704021868f0122115c1018d5303ca18bc5ed8c77033901ce0dc8a0a80d304744d1811d026a279c020809d00d20a7c049817b1b6a138c23a83dd13f60e141398d0513fd01a608e89e71b6a010c0db811d026a279c1e784e308ea100c64d868f0122115c101822100d212940f288b90d26037c0988073133104d604e8041044627e208ec1b7008606840d18041013a0a7c0498223005603cc0fe8231085a11d414b8449023a2d4c6098135087210cc3bd817704de0b4c3e9826b18310a5e04e8041044610440f283df17b62d4c13483e509a906860d183df036e195c23a809d0082088c02181a108061a3c0488451077608841f281e51172330434282a301260e741c88c190872341425e8e2083430274224829703f6068214bc043008202746d88297089206340d08313090d02463478041013a36c40f28091052f024c12ec2a10546103a048c09d031a0e4404882d5052e0b3a0f2c403083906de0208043005602dc00d818901da06dc0f2423f87b62802100c3db134907966da89e6836f010404e8043005602dc00d8189044607f40db80ed037211d40f283df162d079622481e5087a1c3a0f2c3e3183d06e61ef8c268313010404e829f039606220dbc09d0082088c021802b016e006c0fe80ed089203e40d081a387be2c4a0d0c475023a04ae1f18c12823b10dc38740f987be0f8c61040ed8806107407c407398b619bc267811c8087010404e80ed1bce010c014812b00e601aa095c0411bce26f434241238cda1a9a021c0ed1ad2048c021812b14aa0f7c4c8412b808604ac5a4818587be26b2095c04301da010404e81a107ba0f7c1ed802f13c2276c0c2809318ca33b4095806a830b01046f3809d0542317c675806b030a0aec15f82c1036e08fc0dc41a18082379c04e89d716f60f941f181a1012631945fc8bf3030a00bc6758ced02572e2c59a81a30255068604e8041004e095c1f28de705320a8435c8c5f0c8218cc017806b04060aec1608d5319ae2fe2021c0ed1ad2048c02140bb87be26ba021c04301760f7c4c940bb94be010e01781a108ea01040768d69013a02ec0f284e307ba0f6c021806b03f631941608716808701046f38043013a01a462f8b8b0542024c59a8ced034627ec09589f483cb068401789e7017735a407680bb08ea01046f3809d07ca0f7c1f1820119d601ac0c281fb18ca0aec15f82c103c908060208de7008602740348c5f17160a840498b3502f633b40d1824d0c162af40958ab683cb06e4375882704ba079410084c68343386c02080ed1bce35a404e802f1b0e068404982a118be01ac15d82bf058206dc0dc83df07b6283c501823f882e131a100c58f088d06860208de7013a0614676868519d6317c5c581a103460a8416783df07b6283c501812b897e107a091c09d005e01046f3829f012631940c2818300d6317c0e5801b040202f42958480817701046f3809d0306024c1508c5f19d601ac05d82bf058216c2076c0ed0256351460280ed07ba2fc2076c12b1ad2048c11f84751a8a))) (q (q (ReplayFast.packedGroup 6 0x11bc4f3804f01f103fe2328c7d0d1e26e41f18b8481ab0004027c3d9193500660068001055606e402789e70032035405980f9820a027407c40d58556035400cc039046202fc5ed88271afe183430286450cde0b7c1108019079a0f0c2328c1681ab1194280861a816705bc2cc84030841013e141846f1ab2333a00cc25b1afe182436286050cde1834322801d007e00646b883cb03e2013c0e086b91b46154c23d820d01fe17ac14e834307da02ca056cc9b0d1e11ac1ec4019807e007412d8d7f0c1a181430486450cde1b146ec822107f6013c2a8847b01fe085414e8341047500360008019013202b408f800d19c224ba006c11f015a006404c800d19c22892006c019001a051c056811f01aa02641178021007e0264009824d05120a145798b0701a62a1c647815b07b62c9a06ac09919c22b92056c147001a006404c80130002035408f80ad02c208e404c80130002323c01a822f02620a24142819d123a35240eec3db1305058604c800103c902b60b0809d015a338453d40ad813a00841e8803f1a3a02b42fd85f91af2015c33786ab191e08bc0ad828907e6384c5f6416182c234fc6708b6e81ab051c00680190132004c06a811f03ba088a11ccce1121d088e000809907b633844c141e599c225020eec48b015a0f6c6708a7682c3338451b40ad87a200fc080801f1a3a17ec2fc86c500ae18c433786770d5635c41ed855108f611e40b08239038207942f684cd053a0b8405880ad07d210dc20486810d0619cc33082ed041a075c0ee824d08b614ec1118080847333845ce41e58c7e070411c824d045d05866708b68823f0f7400640d5828e003400c80990026000408f83d107ba035208fc019028e003404c801300020f740b080d5991e03546ae890e81ab047c6bc813102b603546ae819d92c233dc4a5416182c235745384161807e3474362867701ae323c01f8d1d0bf6187c02b8d7902b605846ae8101003e35e415581110da235541778e130d9a2b64282819c82c3056c0988d5d16722a445a383430d4d047e6ae894081ab357448e400d801a051c00c809900260004510892915be2bac01f801f006a08bc1268289050a2c6c5ed80d31506352406a40d38382034a006c019001a047c04c822f0512299c1f08a60823f006404c800d028e28c4117828517b609346478131002628e40ad8a1b0686368c3218623023e298a006c0190132003411782890121029e4b883e112e900360a380190132004c0008d79191e003449c80a7128900360ad8bdb0202007c01f8b53156a02bc709800d0c22070462d8a96828f0064085c09918e9006608589e7021600640b08147000233c4135414782c2042c00c8001028e09b467881e484db34fc678863a828f33c40a341618032042c000816119a609ae1f2897482c3058408580191af60f3467c41618032042c0b08cd303c905860b0801d007e006410e8101028634742fd860700ae01dc126846b092607a41fb82ea82c3042c00c8cd3028d042e00c800107be042c135826d19e20582136c26d07ba33c44ca426d87a200fc69f8d1d0d8a19dc1ed83dd01ae280c5078a130b1a0a0c2378503099509ae1ef801919a61a32085c3df003200040858cf104b9042e669825c8033006405d8b52820b0f8c5aa4019820a042c00c425d87ba26a2085c10b04af0f7c4d1423f88ca33a2111c13101a1042e1e8810b07be088c3628677047d091e2c684ca847f0f441ee80d707b6027434689f9047e046c280846507f2282211fc24d13f614042328c7d099608fc2c68634847f2f9c12a89c082170274000811107a20f7c11186c50cee0f744c98101021608fc50783d9050e1d2a11fc3dd01ae0f6c11f8a09140a141423283f8847f0f7408d89fa82170f441ef83dd013a00040888101047e283c1ec89d505de042a11fc00102220f7c1e882230bf618fc36286770bf219bc08083dd13f6140463e819d047e0f9c3fc8758847f1aac1e883e9099a1ae44dd4223807e34744c94221807e194a0a3c3e5163500665898105028e00644f3421b93de05e61f089e8803300847058019000204440bc81c5050e304c60b850108ca31f41fc8ddf089e307421f874c83cb0f9453341c587ca0f8c611417986b2382c5ed817904d21b1c39782cb14be305c177819d0e61051e08280211c1600640dc89e7028e046c60b41479c16008401f8bdb028e09a46bf86090d8a185402783cd14be305c177846501a20fdc1df41b99af6279a0cec2ff0a9206720dbc3db1259068e1ed88fa820b04140d0c00111f1067656082ff05ee0cb425b8517060e1222082c3df020906261ef816187ba23f209ac3e312e1046e14384651a69042e3ab82ff08da152c1df4105800225ba077c3e511ed035e22084e707d1034e05783430bde19046d140c984aa1ed2053c1311af2056c5ed891904aa0bbc05783431b46190432186150c46199c08d80c8801b0034064409d8042018e1078c7880330f4c01f820f18fe1a9200bc3df13c500060008019013a31d409a89fc80030064000809d00c6041463a80d30032086c06b826d0082029c00085210a3a144c18b8cdd050611bc00b840719f60eb42cc8cb106a603ba082c8e30001035e00c8d3104360004185831b0226035c04e8c7500c62394069c3df1105018e00083dd11c5001e269869f0d4218fc32e8cef0471) (ReplayFast.packedGroup 6 0x8b200cc01900b20f74015c3df110100661ef80590032046402c816100320aac02c830d060601741dc808511120474188802b01b60c3c435808d020a0b941718599070205bc431818d074e11046ea87e10fd2193c20a862b0fce031c0cd405d823a0c3418183110056036c02c830f10d621240468355020a021425c801905560b6417282e30b66163c09a810f0822018443281bd0ee21f8c37787e50fd61efc0b7853901520d142c2828d10c6010435f886905da328402f805d0f3e1d4c10280fd0c1d06f602c802b061a0c0c18880db061e21ac00c818d8536221209ac05902c20c3418183110056036c02c830f10d60064442829b011a021403084ff10fe148c4428865061a0c4443d818d03021e1c23a8872823b0c3418183110056036c02c830f10d6023404284b900320aac17282e30262043c20885991b7a0e0443283b9026621ec0c684370302047409a85e3110a0a6c3c241358b661e243c5878f05e61784190878c823b006402c811989d62212087c05902c10236187802b01b60064155830d0551021e65383e880b71194261402b80b2023400c808507420b9c01582e504960aac18683030766016402d826d0152021c08e405b803202141d0802b01820aac18683030766130425f83df00b20064155888509d61c0c054805b081900ae00c8059055600ac1498deb0032021408783a100b20aac015830d06060ecc054826d097e1c0c00c84fd00b20f7c444858d02c1043e02c808c80570164015808d87be21c2015c01900b2021408282ab061a0c0c1d982e705c60ba41d086e70152010400d802b0696023410a410580b2006412680c1020a043c12982651189043e187830d06060c44435825110e1041612680c100b20064187830d06060c441ef886b049e21a401d828d03c9036e13d80c185ce0b941244085837a016600c82ab061e0c0c17382e3044600d409a80851b3a0a2c0f781e708d6016411640858446010409a81050522077400c82ab026a041414881d106060c3c113882500320c44181813501b6043c1488239044608246c08021007a0b9417182e902021b2c39f804d0e7a01e404285fb0e5a049c39c811901821a6c45041d187ba22fa082c20d00320aac09a8035061e0c0c68c876b03a205ac082822707b60c44181810f1162225c42e81011a9508e613c8242841b04d401a8019049a1dac0e88263049e0f6c47482311191074609a80350ed60f6c45e414787a2347209ac10503a20f6c1ee801905560c3418183b306220b94171820d116623a442f83a1028e04d44548899021e04dc08086cf0eaa1d6c399807906ba1d22106c1d107b60064155830f06060b8c11c822704ba08344588851115a051c09a8209113e2234177813b0eca1e5403c86dc841b00640e8823906060c3c1558227061a0ecc1d0820d04d6082442d425d849a097c12882431169083617282e304ba1e8c1ae87a883a30f6c1ee8223007a0064155830f06060c4417188af11b2235c11c8147026a22dc4528893004e04cc057804110ae089c087820d04121cf4396804d0d9617ec03c85ed03a21cea136c2e505c61bcc37c83610e0d090e11182e705ca08bc043824284d708e445d425d85ca0b8c3cb845500f21b82118c2e705ca08c211dc36706b61fb211cc035051e0792118c27d049104d62018134844700d4650421585ca0ba4097420d90ae040444941df804e077a100c28502e9038601c840301c107c62c7837e83cb0b9c1718db68033234400c81bd013200d46a181dd87ba22ca0dec3df10cd05861ed8878803323440b0801883470b94171884f10aa214c42b819d85de0d0c378401991da006446f416191a20c341888161031a0f6c0c480990346320c0ce81811156006445341a391d6006446e419d834600041818311021e1b24080819c83730f7c42541a38002218400c8858833b227400c889482c306741ed8160833b36f40ad818987be21d20bcc3df10c50586468800107be21e404c81611b42225a0b0c85d086e0c0c18880bf0202043c22486d2828f056c6de413582da1af2030c15d1b79016e02d8061194104560b58698820b0b9c17480350209036e181831105c60ba40b58031022a036a08fc29101050416020801a81f3010408e40dd81ba0cbc07140d587ba0352077c20f00a9035600683e513ad029e1f28178809f16943a8400d809e000400c800d11e60f7c494400d814e03541ef8019001a03bc5ed83e5163602cc24640ef80322c6411086710c620074006800107ca2c6c667845708de2b7c10782691aa6076c57581bd10d903560538019001a000407780d5135103be4d382210cea17d44d084e319e2333c4ce8457041e369206ac01907ba2682053c0a707be0064053800d07ca2c6c232868f0919029e00c89a1001a0974232868f0401006600680010032035404c8c830062350c05383dd03b9035600c800d01de03e41ef800101aa068a07cc3df01f200040d140f980021a3c232818881df0064006800111ee03bc06a813481df000400c88f7026a000400c800d0d1e11940778974812307ec22881fd03d5006600c804f801a00c404c8d43190603b46418090803300641ef8019001a000407c811f199e11bc0278105013a1dfa027c001009e047e232868f1b6904161ed89b081ff0f6c1ee8a0481f31a3400cc00d000200640dc80ff199e)) (q (ReplayFast.packedGroup 6 0x32ba1b8c333058a0eca195c32b06e20eca1b7c53f09950d761ee8b9c810b0cdc04243598d2211f208ac09502290d3e1d182511c19091e27f824686971174286845e868f0a3426543458536180a1a0c28d1a510cd641988350b92203217ec44505f90cbe3518dc707890c9601783d71b120f0423083fd0b16107a18ec3df02722ad2179c27705e50c6e2c784ff0995011601c840300890c6613c876a85ef09d40e382f719450a4e1908292848b05c413c80808397072c152824485d3093c1744317812e010a077c3d501dd0c461ee8dec861f027c6588183002a024a137c2731a09014613783df139e00d45e9803f07a232a4581830f17c22f940068ba507ba2f8c16b846516863614347802104120fdc5278051020217ec02b863f1a4a088c5538b7704fa36aa187c3df139e00d40258ca916062f4c24583d91936293c69f8be4861b231c26343038a1e0bca17bcce703dd0bce66881c708de00ec2ad42ed8f9e33243d742eb88ea0ba614d8646800f0a6c00342e789fe340a046c08d04450b9613e8dae85c7028c100411381d6044a100c22f0402323a092c03702490b8619b856685bf105422542d98aea131a16bcd1308de337420c8dc885ab05c42cc841e83bb06f40ee881e80bf017c46742d380be2382167c165191d085e189821707710b2e1898228858f0e441c7814085830f745e442bf8ae210a41c6844282970e2c1a341418082024a09bc13717c6052c0a08a86826f2f8c59381371599043e1ee8b26820b043c08241f9801a249a0fbc9ab001a267a079c0f31046123c24a84a30f6d03ce411848f107e12643dd404983960124079401b83f2006a0f0c3dd17c507662b286a30a7a130a00dc1f700350136010804c800b078400281d884bb0afc59e825d12790afe15f8bc70412260215fc20b041e25420e6c45303990af601083ae853f05ac14f42bb86260c1411342a984f23462151c4e50d390a86201816d02f10a7e148866a853b0b8c196831c852f170c41e40cb8202032a149c5370d621272145c11d037306f442081b9103109fe01f83d11bb509be1ed8bdc84db00841048c7084d7082412ec21316bd08360c0820c837b16840de424b89ea16a2124c4f51a2d090e27a8df08473007c30e4231831e10f2116c3890649088e1278da8843f026c66142078a9a081a0c8c1450321014e00f8052842b02646a4420d9a8e10dc0998101032d03e60e38245005a010407c846f19ba151400d821f19fe0fc40928406840b070410580c683e30f5c65641e78042082402840c789ca031a0f2c3a717cd07760dc884103a306e40e841bd83ba21040dc81bc83bb16ec2e185b7103507462e68846837317442df81b8837b16ec2da881683731724422413f880604fa0d5c0951905068e04a83d8824f00bc05b8157080634e4022c127008906760ad82891a3106362c68d088313053c68a41799b0a3464260842082df0a443b54161805237320afc76900f21b8a0a8c01d00ed04d60ac8d1e824f05bc05b836f1a5d04960e38124823b0474093880f0b8620ea093c5c10baa207208ec5d10b9e16ec409410f821e30d42178c1c823316d4383410f886210d46094105987a305421d8c2c81fb2f9c27b82d681f311bc01d81ea81b7057c68a40c1827a099403b4089887e157a042c5410ad1017e1ee802a80b3025c646404382ca363a01ec20b056500ae015804300b20f7c01e826b10e900f617382e90036022418180f9061e073c11382e705d2006c01e801905c60214425887310de0f44010820900a21b742fd80c1061e0c34181831105de21c402f80db10ca0414435408586060c3c0e7822700320b9417180110462373464680850232082408786dd0dbe03f446a410f87a2043a08cc1a31099021646688c311220214451410f80420b9417186dd0dbe01442fd80fd112623144528105815e1a6a07ec2ef111e0d0c445405981f20064187830d06060c44171885f11a6016445f822704120f7c4408097191e1b74646816511360bbc46c405991a6010c07c885f00320c3c18182e500b20f7c4408097192200442c082751152236464688cb01fa0d0c11688ef04261b7a07ec51b0a5e11ac2038d8480b30c3c18182e705c60162015c019013e03f408288bf18ea00aa082c04301fa006404f830f061a0c0c18883df110201ec008801311b222a464688cb010a226a07ec01919c60622060c8631b060582030c3d518e5010e0178035008606e202fc2e505d2060c0a881268087010c01a803902f1010e01d802f006a0064187830305ce0b94171805f07be21a4021886d0182036c113886f10e22214275820905de1b743d287a1097e1e9c1ad83630f4606ac3b24043806a0f7c01d802f0086221202ec2ef0f29010e434830d06060c44187886b0382018400c805d0086027c43784eb0412031e637829b011b18f41594043861a0c0c188830f10d621a40218865010a21c41438227055221bc104829b0db5021617282e30339010e17282e9008501764348085013e0172042c30d06060c44187886b10d2089c154886f04120a6c3c9405d8a520c342d7887b05ca0b8c02e86e50dda21bc17785a510e222241d681f080c30064187830d06060c4417282e3049a0304435859f049e21bc1d6837d02d2058202fc03500550176155830f0606073c10482270db101660f781e708d6) (ReplayFast.packedGroup 6 0x30da120c24104fa10c46d7897884830f44025827d1abe00f401a8d190a8a10c40b782ff07b22f845378c4307820bbc22082df0fe508fe2188b5e81af035c11f828b06d60a44144803d0482066469e8d0d06fa2f8419c8b92848316341208978847f0a2c1b5803d00960a44144858d00a208fc20682b50c02194421982411779103664d8d5707b108fe11f8c4083332f945e08b971a7a2b2461d843703310dae6d7858d06d6140c263436b86d60b9c4bc436b807a10ac6af82b500a217ec300861f0ca2103401a8dab08662eec5b9836b153d10ce27582091b3d10361738c40856b00fc1e883f11a3a290a145c03d081a0a2414883b70516025422681e50b2e1bfa0f2c1e517860e945d2428b851610341448291056910366b1842b051636bc15ac97d170e25fc4a38051129e07041a7428b807a012c1e8803f05160a2414883b7081a0f6464d8111089a0ad2206c28905220edc01f83d1009611346ab8111056b012c02882b5081a2f0c5218441074a04043ae440d89d61074046844117310ad620682b517810a2e025844d08620f646b1850b05b200d468c822f065e0f040b7841916b20a2c62140d796be035c11fc4ff047d035e5af80d71a1a24ea217c5b90e45035e5af803d07a200fc2328d5d1aae10bc1268b6316ca035c33d86770ca21b1468e8a2b14520a6c6ea442f806a10ba218c03508ca10be3b38d18885b00fc1e883f11a3a291a215c03502dd0dc61638370883f009c069441d83ce13ac038440d888210dc629440789d6023215ac1e70d8a19dc1f487cb00422f0c5f384eb0412079c12f8ba3150217ec0e082ef1bc507e65498a89056a2a2a076c1f901d90fee0008d3b1c0636ba1c8c3a11b3e0e440cd41df804e097c0a281de87870f746184397801a263a1a6c00d189d07e61ed81f91aca003450343079a1a27e20fcc03d07b607e2120c4ff00b507e64fa81f91a1a30ba0fcc1f9006a11941e183cd04810a0e13e84c484832ee45ae8c3312ee13ac1f8808d0d8a2e3c33b827d01ae131427f8c3483cb0e840f24203921a2d7c4af82ff0742097c17787c90f861f142f1850a83f32d7c4c08c4d178e0f4427583f10d8a19dc1f48437188d07261418cdd08de0ff42648589039100f61ef803c81f3343413b80f8807b00f44d1400784a2001a007cd97001d07de2b7834c836f05c468c415f880211a46c240798f9e01e43bc403d82be07e41ee803c81d701040368c97197203ac1208140807b10340af803d006a08bc635804904f209d44978b0f15fa101c5988ae5008206dc5958507090e372a0dbcbe3006a0f5c6c4806d00de01a42568697144a043e17786f6807b103401a822f191e0934098810f190635240b88a85036e01040fb8af516222c3c5748b01053613ac6868c8b068615ac5868add0c9200f20fbcaf715da08bc0fb84eb04060a545f181f1060e2cac31f84750d3e0e5a101c29b191e04c4117824d006a3434645841d0c8231dc31f86150c921a7c1598397040611d40358b5f160a288c07d8027196907de117824d166207dc5138b091a1a070401382ef06862cb41fcc20b1ba2075a0ffc0570c621ad20dbc15f124624c44908901124a048e18383430245043e206822f049a107c0db810f15ea2c445878d0d19162c341028adc821f06dc206841f08522be414d84eb021e322c0f88b2b0a0e11d437781ff0e2d043e08784eb045e093468683f905d60fea214c3db165106de0af81b6883f0f6c577441d84460c1c56d440d82be0254495440988ea1f1a1ffc08f096107de5738c8b1661057e1ee815f03ee2c846b2815e87f70f6c592415f82be0f745904367803e1a9c62e8cbe82bf2bdc1ef89a307fe012c0af84eb09fa13ec204846507f5095e1ec82ec82bf095c58583f10d8a19dc1e883e907fe00d40b786010ca217ec31f86310412073c025815f013a088c206841d08ae11941158b05165e2bc412f858d04fa0ae400283670f39107664083d91646103e27f8ce8881b10d458f415f806a05bc0e78b0904be0ae41d18b330b1a102422b8465000a08ac1b3836502be1e72204cb331902103427f83d884af102412b440d99d22cca204c3ff05ae2b82087c3db021d101e27a84eb16610ffe1ed8b1c87f72cb42758afa87f30f6c571405d85fe097c02e41f787be07da0fcc00103f224c2046c29b0412093c04641c983d607a40e4854b0a610fd604d814087e7152c64e405180a2256a0efc2ef1bf6077a068c5b90b7e1c92066cc8f1c0208ba001c0d1000603321f8c3d104d90fb61d885e8862b312c6058475189d0c26184831487530f6c5b5414b85b60ea40a543e786ee1ec21ddc159023d0b2e199837103c60b2a19ccac51be630da032c0650671092654e834316e1090e124824317990ee62aa85570bc90e166ce81748197007c065430784a2365217ec16905f9085e183821680930a9402442a387a60a8a0e8c5c303a10c0e1468302842314f41c242078422081a069c25501a5074626c81d08767138c6d240d5831e03521d7c0211c250e6612f86c286a70e642bc8c5904f20d4a1d5c3071909002e00581d68723080c07d806a871f07041c6c20904fd0e2e1188c13086630521a4c34904f635ca1c4c4f717850e162ed82e086ff0dfc1c287d90b761f5a1c2c5c10b9e1f7a1bfc7db0fba16f43ea437d977a00044bc41a98352)))) (q (q (q (ReplayFast.packedGroup 6 0x4ee24581a314ed04de03a827b016205d4689898314ee2f8c5ce813706860d9a03dc05d007a0f6c058807b127a28d41068b6680f701d402e827b09160aac1ed825d045600d403d813b04f2346409881cf03c211d40e5848707b21eb20f0c0af004e26141b386af0719073e0588a6a827701d413d848b0556097427d803d016205d46558be306720c1a03dc07500ba09ec1ed84fb007a01ec01380af014a093c175838f130902964a4820d173501ee058890b147a0a8c53c405d87ba017405083db00f604ec05280d88277351463a8b6881b32f246458b3c814b028411780d9014a34540b28b5d191607c45f18c4b09f6313c18a800681eb19e46c840d984fa09d45b440a5966e322c5ce407b80ba0284117824d006a0f6c03d8acd1a8a34346358aa115962a6427d82eb159d01ee02e800107b62ee403d81cf00ba0284117824d1a2a05941ed80a5052a2e3c68680d917d213ec1758bea81b3070402e8d0d004e0284117824d07b60bbc1a183f9185d0296050822f04fa30c203dc05d014208bc126804b006a0f6c05881e114ee03d451a8d0d18d6291453a8a3d09f60bac53c405d87ba00d41ed80b100ba029403d8d4318ea35b45f18acd130629dc5ce8b69007e036202ec03507b602c409d8a1d15422b3448d82df1552017454c823719aa2a3a11bc251003e070416d405d95522a8450e803505e609f408b8a8f0a8a08ac12e805c83ef0bfc3ca413b87b607dc1be8237186200d41ed82df027600d416f828319aa2d72141c01f007e02bc1c78282827702bc4a8895d02760d0c04b8c8b127a26146a882228507034c5d24237806a02c4522890b14ee0b7c528834304a2025c6458a3503820fc469585fa83ef00d41ed8385015e07dc4c18bc905522f8c09d823716d2025c64441f7806a07da08bc03504fa151423283c50506132408b8cf2870b00d41ed80b103ee29da1bec035016228f45ba8949173a02bc16f8b79027608dc66a8b36846f08241f8825f046d080604c820086d734ec04a83848697059468f434989da138c5e842a982ca0aa2186c4571a9d0bc612f82ef0d690b7e0b2811e85b708241f882ef18cd0ab62a48d84846f0bbc0ff85fa8243070401380af0686048417786250c6e19140eb82ad046d0ace013869a83ef025c635407d805202546e6817500f9078653b890b022b028464540f594ee351448540b181ea012c05880ad022a07820c5c3f10bf6062c3004115822a02c207ac3dd01ea0b7c05841e1816201d41018c9b0356122c1ec418b8c6219442fa818a822b00c465440f5854202c206cc01f01a5032e13e8c6d061902c603a80cb01620f3c13d80db092102c60588001019602c406c83db0062333c22b810b0132004c6b18d4303ed036605880750c7209ea058c0cb07b602c406c83c2816301641ed80b1019600c407a80951b5e04540f0812d052a012424385070e2e0f7418a42318ca236320f0c0f5012a368408a8059007a0f6c05882e5177236bc12684fb02d62d1459b8a8f197a0a6c5b5416b89f6082c0b58d8d05662de414d8bea82d7194433d82311b2103d602c803d07b602c4065825d05e204b41608339060e05ac07a81e082d70ce40658ccf08ae0b6c0b58d1903ef09341ae806187ba2da44c1803f03ee018219cc64d0d8a0f745b486a913050c1e6cf8e0916d10bc60658ccf07b6097402c803d01620a7c1788b3d12a202745e542f188ae13ec17883071b3e257404e8bea860f24f45b58221844235ac1d942db85b62d144ae8b79038200fc0308021049e353216dc4fb198a0b6a178c4570c9a1b1432f83b3130a00fc0308b6a85b713ec59b89491b3e00fc2fe806083ef17ec31882bc816301d4058418b89f6082c6c6800509520ae429b832105b60e9c32a86b30ac104b627684fb179103666898c8b051e11bc67c8cdd199e019c06c41298416367a065c075091602c602c827a8007042c235868f022211c46d6803305ee124c1fb8dc3079a073c01e82d70d1e0f745f1897b060e056c001814514e1000e5f1897b188a0c1c01f8a71003e04040a387370bf617e41a580570cde373c33980cb00060f241e580ab01620bc42a98479025204b4288818b03ed0c1e5f18307158e0ad452484eb06710ad601f82b4867328fc7028a48860f00fc53f8ad7056b007c08081470c26349213dc3db040627d41ed83dd007a30cc006827b1896311c5e38c8b086e13ac04a898107a200fc1f4867708de333c362814714e909ee619803d04f607c44bb427b801a30c413d82b509d62ee215ac231007e0f441f486770d8a051c535427b9a260a3c23584931a5a32b20d1cc8b034633e2101c3dd01da26bc4fd80ed04060f4411fc30711f1080e07689fd001a271401e89fd13ee0c1c21b88f9007e10720dbc27b1a5105760ae834881db0f7406bc0ed01ae08fc0db820300020e5a101c203056a0b7c01a8c3f12f602541eb80ea85bf06ac4bd42b5852a05c469d897a851703ac06642039b5e25ea0dbc03f07a200f40db8c45001a0a2c13c8be304062efa145cb95080e2efa0dbc03f07a200f46b18c45051606dc5f1428b9abe080c52480351a3a36ac2fd8aa30483015c1d7423f81ae2d82101c1e70bfa10ca06bc03d01ae09f46af823f0482163417384c709b2140c14582b51b5e357c4a980350a8a05bc10142b587a201c4216428b886e) (ReplayFast.packedGroup 6 0xf400184b91a2605e40b780d708022e94245811107b20bfc6a7805d028a04ec080873480bb292c482809d1455000e00586ad007a014c0ad804900ba01846d68ba5028a000c24583490a0e0f643bc40038092002c00183dd1799018600586ad00ba012403a820307ba25545e88b3f003e018a02ec04901620f7452440498016014c0ad8d191a7a0124689805d091613ec6a7850703c60f741ec8c9f12f50176005805302b601246598d131b5a1ab401e8d3d0162000c12183dd17c631544c58b9f14f6381c01f85fd1a39012600586ad00a634f40ad8d19191e00d405880750406122c27d8d4f00ba05bc23682ff0091017603a800b0d5a080c24580531a7a353c27d815b1a32093428383dd093e095a024c24d006a05bc2458d4f07b212f426082ed00f21fdc414821304160da449a400b801601846e9806100920f7402e83db001601d40c481f1007a09ec03e828f1b5d01f60c4812d012a312421b850700f90186005810b00c2122c02483dd00ba0f6c00580b1026a004401e80e919e229dc4c18bc9025a2f8c5ce803f1a3a084c12882310c0103a66598ca5026d0186076804987b6002c1e7804903e230ba024c3cf07a20f3465689808017002c1e783db185e002c1e883db07ba25dc6868c308017002c000800b01da0f6c04c8013091600d46b18d43049a0d7418680608017014c1ed80ed00160f740248bb905ca36bc12680531a760564008803d01da03a41ed816a8093025401a8011091604b41fd8049062a141c0b9400b806a014c1ed80e901da004401e848b016209741ee814712a2242c4c184fb004e0eec005895c828f014c1ed80e901da004401e83dd09160974354809d0c02194461883bb179613ec6cf8bdc8017097c1778d9f028a192c318800b03fd03b60298075002209ea074c3db16b903360a78dc080fb1124388407b87b63132029c3dd00a6042c02980cd00fa0174058807b1aca2a4450f8027041e1aa400980990bf62a6c6bc863103822f8c177825503ad01ee029805d00ea3334101405380fa014c02e8aa305ae01ec01e807d00a602c450c80cd00ea03b469f8aa4819b01f4029805d019a03a4000800d123d03a6029807d153d03361938167122a344448e407d87ba03a40008175028e03a4066807d031e0e5c1068d3f18a105d60a380e900fa063c058800d14fd051e6b280e980a62efc01a80cd00fa014c02e816f01d2051c172819909c62eec21b8d470cf20fa20a3c0e900a600d402e816f174a01f416b80cd091602c46a7846d05fe04ec01f81471a7e17ec1208b408277122c228893312ae0bbc23a83d90fe903a602980b11485033603e818f00ea080c085807d031e01d4101803300a6017405882d714922f340f8846b12f60f141fb82b480fb0174356803c80a70f7403d803d00ba02c403e804b007e03346d682d717c60e84074848b09f6084c6a78457044204ec0808147028a18042ff86510bea18ac15b84a50952066c0fa8551086e014c568413b85ae29fa074c05d0096000c61f40cd806a01f401f804b00f600f402e80b100ea03b424584fb0426353c22b80e9019a2f8c18c876b049a04ec0a385fb0c021b1430f86310ca219dc15c8d9103261aec54882bd153504ee0c58a36819b084c27d803f074203340a385fb0c0218c432885f507320adc25284a9152223040fa8052819b033451b40e980ba01f4025807b00ea03b42458d4f08ae084c27d8035007e00f4058816f0276051c69f85fb0c0218c42fa84a50952154423b805315260e645554053807e051c36286771b2217e43378d710bf6187c0808213015e04cc15a836700a60b7435d817f02fa03a41908d26827704ec516809d14a504ee01e8a33019b097c0c5407d80ba01f406682d7158d033603e8ac700f601d407684fb006a00f402e80b102de04ec04a8daf008234ec172824d02622b0c21b80cd15162a541758aaa827713ec2458d4f11fe244c48b845704160e646e28d9e819b13ec6c8867b0cfa194431683a1072207e203ec07b007a017403e82d7019a04ec07a8c38827702c453840cd92f607c461f407d806a01ec01e82ab00ba01d4076848b00fa04ec07a8987012a03340248507090e37f4628413b80ea03b424580350162243c04a80cd009229fc28384871bf901f603d807501da122c01a803d00ba02c40b7813b01ea01f4172827d0396353c2a2893f13122f7c24282ff02e901f601e807501da03d401a816f09f62f7c5c88cbd053601f45b6417584be0bbc204413b806a05bc24582ab02760b9413e81cb19fe240c1158911120e1214105847504be1e6a09dc03d006a05bc51d8a73149e37cc53640f5886e03d46a340a588ea001a03ec20b014901ee356805d81620f6c02e807b05c604ec16080b100f904ee1ee805d00f602c41b5807b00ba02c409d8d3b1b5e09e40ba413b80ea017413d84fb00f60f6c0588daf00fa09345b48b9d05d6313a052c24f004e363417783430322192a03dc07b00ba0f6c05880a504022a82052c07b00ba00f41ed80b1014a08044a8820d178902961008a4480f70f7403a805d04f600f41ed80b100f6287448d8d3f159d01ee03a805d04f600f41ed80b100f602941798137930629dc69f8c4e814b01d413d84fb091600f405881371a3e04c409d80af014a068c4c1803f003e084c1b3827f028e08cc11a8d010c01)) (q (ReplayFast.packedGroup 6 0x1044209882b018a040c1f541bd89ce05fc2d981d9037a0e4c04f8154837b1c8c0da80f882ff16cc0de817f03ed05e62d9817883ef16cc38882c902f305e40a7c1b9029d07d667181758006005a042c57500b5020604082971021014621a85b3050e05d402880850b4a11340de408580a205d42d9828705b210d40fa844d0109078e17085f708da132a096c4350b6605e409681a30cb232643d981d78ff6074c1d4405182ea16cc14384351b6601442d28447037901466718db307be01420bac5b309ce13dc0ba81f70236075c0f141f789ce07d600181ed87b630320f2cb2d15aa26341068a7c83c70f7c508417589ce063c6d9817483c316cc2234175885216cc21a84470b660a1c16c83ad013e05d2042c5990b66106c0ac808502f106f62d981bd106e0e7c2ba839b029e0dbc16841dd85aa07420a3c1471611075e22682d483a30edc0f2880c821b04340e84187813614b41cd81870281074616383b4839f111c3884199838206620dec837072620320bfc575106d035e06b81bd02fe2eca08ec11d025a073c2e985c51085073e096811d103216f440a417f89d230aa09dc13b02fd072637e872106c21bda0dec4e109f22eda06bc4fd01ae139c5e741b98a5a16ac18285150acd068e6e38cdc82e7068c0b9871f0b7a1c8a0d1c7150e2616ec388419b858a0b2a08cc24f033502062e681188087010c040409187a2024207fc3df01fd068629a820683371394175403380660bda0ccc4e9069d064e28b85250b35064620b844a83170f7c4ec417f902e1ddc1b1880282b320cc0ac883482ab05540bf85cd0ba21c920bfc7050b8e1c1a0bec71f0e4616d43904179906e20d42dc880c82eb1bfc38885c30e2905ce2e785c10e4d05ae38186fd06b61c820b3c703085e1c820acc5b5106d04f609e81590ba2170c39341598e3e16fc39141558e421c7c2e48702829f0cd40a788390ba220420a7c5cd0b96171c40741198b6e172c40940d18e52034408c8704828f0e8c406413d8e061c142dd8708827708ec3ff8357100d04de0e3827703dd04b608e8c93106616fc40640f9837a07740dc81d10b8e207207bc54503ed021e1d08437010d020e6078ab1041a296a018c03102aa020a076c3df11e9021e04382b881d334345d440d789f60e22069c3db07be276a065c8f707a627b205dc2ff0a9611b43b74027804e0bbc1cc8519019d020613e80cb029e020205cc2ff0a96164c21040b18156356a051c31d027a286a04ec02f0212058c05c84030d1e102c05d409187a6305a033c8e311c214c2030c3cd04d9014e0b28bda805b00b4029897280bb019c0f44053805a25341058938805b09ac5d9820f167500666698cf0801711bc04e400387be0f74005803b00ba00b40c780190006014c0068001110e2854678821d0391014e02e800b0006014c051806109d6139c4e489c7178611bc2074061814628544e58a1108de13f42078a1680a7000c4fd806100ba002c0018cf901220f644fb805311f1024600189c51a1a002c67c83cd00ba00b40c78019000602c421b83e90cf61a2c4fc887701f20242058cd0d19f20f342378a0b10fa11d41a080f917be001c4df409d8b320d1a048c9fd138a37fc4dd407d8b661132031c59906f5012e1e789f8805b01f4030805d009600b40058cd300a6000c4fb40538016119c1e8800300a6024403184eb1389018e00584670006018c1f440918cf61a2c4e284eb081e0242029ccf90076119c0e3827703d612d42a1404b805a012c029402d805a034c68680b0812327fc1a289ba805b000c4fb805d091600f400580030122000404d802d0146027423a89fc813b104425c803d0e2e142c2d984450b1a1c3c38d809d0e3a109415f870b01ee1b5204eccdb0bb2175c37d8701045a1c62048c48b00a733c4005402d81360104086802d08a2024424081fd03f60a3428b81ed043e0bea005c00307be26bc0058053013a0f7c030405387b6014c1ef80d3800623e2029c00107be002c00180530147138c27d89ca80a7028c1ef800301a600f44fe89c513ee002c23a82e904160f7c1e78003086e0fa433d86510bea367c1d9845700a627d2069c0a307be000c4fe89f70016000c1ef89c5041611d41e780d308ae0ecc34985f50cde196c33d83c709a210946c840d3801611d400183df138a0ba4105809b091627d44dd876f0d1e014c0db840113260bbc17f86f503f61b7205dc4630809002e1ef800b0163000c4fc400b8006002c05d407d80061a3203ccd6708261f02005c3df00160172028c3db140d002e05183df000627f41ef8203001601f400189f70006012c03c8501004200fc6ab811b18fa027c4ff899300a226ec2d284e701a61c8c4cc839b061d028e1ee83df000627ea03ec00b07be000c0d0407988ca14046744053939e06dc4dd400b80160f7c00189c480170f7c02e800b000601841ee80790096014a03cc3dd000627e400188f907a200fc20e89fb13ee1194031c435081e27fa030c00313f901760018db480a708fc4fd4049854e061c1fa400b935e000e001800b006a01241408c751b56028c02983cd07a20f3c65689788093002c0018035199a01d410183cf042a014a001c003079e002c03a8049064e080c16b81f107ba30fa024c3d1079a124468d83dd12f5000e00580531a7a0124005805302b602c403a80350d5a) (ReplayFast.packedGroup 6 0x2ed40018baa80fb00141ee8bae80a70f845d8404d876216441dc8169088a0c9404d804c800b014c002805d8006301202dc00307be2782029c3dd000901362228169076201e43dc833d0375001660c800500b6013427780b10d5a37b2026c05b014e1ab403e809700b6029c03e800500a60134188821307a60f6402e401b817a006a053c0c500fa016c00280a701ce2f6c13383e513da275c47b80cb04260f641768cc681cf0f9417e89f2818b0014125800500fa00b411583d900da1eba058c4ef1bc901f602d807d1c29024660b8459182e304c5a98a5f097617c41cc4079888a16441f6405b800a016c1ec806d0b522c4c03c8c9b022202143af407988920e2c410406d9afa25cc0488bf680b70014125805a80cf0b1c0d4405b9c2a00d4002805b00da198c04a8c8f045e019c3868419082a05c46a4871117b6109c21286d70e460d4c1ce81c9065605aa036c0351b0a0254647822f00ce320c0b88bdb00da1c0c1d08b1280db066c1848c57008201aa033c44900f21c42019c12b13cd001670a806d000a019c2358cad079a25bc039815f1b5a02b45ed803316262fc401f83a1015a297c5c18d1d0c0219447078c1a800b385400280678d5a01ca026c3e117e5001670a806d00b62d4c039815f12de00d4002868f080605b423080f1183a1adc67e858700cd0016010820904c6057c01a81111626382c02683cd00aa17ec31880051b0a0fdc7058bf114be00fc11c8ab502b602c45c1831917b60bfc061c1450ac502c631f81c1056602c411e400584c6122c22b84ab095e12cc0ed80050e821d143a181bf0386127426f8358809b2c4c01a8c811aea115c1fb8e0b004208245f88a5f007e01342fd80570c6209640ef8b8306322f6a029c24d04ce014c68c409787c225c2004c0fb00110216705896e80db3854036807d864e01ca036ce1500d30f5c64081f1005e02540208daf0cfe01a403680eb043208940e6811280f7010404d806c80f30e2c589405d85da320202dcc1500060f74608405183e20f5c65d80351b5e0254145402b85de297a00bc5b300b600ac02e844d0aea014400180170b4a1c8c0d681b503621e0440c876303c216646ab85930826337441582ff018a20041b28a4c802f000c2d9805b005601ec00b402b80a216cc02d8575086a20dc2d2805d1a1a00ac001871100f202a401e81dd03d901e621a80510e2216cc02d8575106e169404b817480bb016c2d9805d00f201ee03d84c1045e34640d6819080f700d41e28413088d01e602e85b3089a01742d9805b0aea01440ba85a50e4606d40d681b1034e20643c087630f220c8c0738447031e040a02ec5b300b615d4028802b086a06f438885a500ba025c03d8035086a1664148811f0faa0de4096405d886a01440de85a50e2216cc02d8575005601e4054805d00f707441db814715fd01762d985990b2a159408e837906e60ddc3be87fb0faa017403d81d30f660ccc10b822880f72b9c5b5814913690176237805d19f101e621a8051037a16942d385a30a9e1c4400185b300b615d40158079013616cc6dc807b1066047423181a5035e321c416878b0ec21ecc24d80e7179e23c40d0898c80f716cc6dc8833023a06940d783ab190e1e2c3b084830f66039c194882f092e07cc23f88f1060101e62d985950aca0d54419811d06f20dcc1b681a5035e1df43fd88050f161d84061831f0a6e052a02dc05b086a014403c85a5037a00ac001807d0b6611342d981e103b201ec2968cdb07260c4c18284c3010a12140fd846f035a1084114813b077a03cc5eb40818006128203cc051086a16cc03c8081089902162d981550372059a040c43500a201f403c80030b6607e403d852d19b60e4c18284c302aa07ec0d6813b17b101f602884350b6601f4040844d0b6620d40de81790b6a05fc41940818016014421a85b300f205a40fc807b0a5a336c1c9830509860e040598c9480fb014421a85b3088e01e203dc0f9036a05f203cc5b3106a06f40bc85b50ada20ca028c02b09fa139c0018bac805710d42d9807900560214226807b106e1694028407b8056139c028c465098a0a240ba402b80f210d42d9807b0056169422681bc805701ec03c80510b6601f42ba844d086a1c440158081023a0b2416687d50f6603f42ac87fb03a62d8a07ec46f19ba34841f981e88103164c2d98564805710d438884b9005616cc040811d05920b343ea85430f6615640eb408183260fbc2aa8c990a7a084429887fb101a15dc402835707b62faa03ec07900f610d42d9844d0b6606f40bc85a102b20cdc0fb81e280f701e402884350b66139c27b80fd165a0e9403e80810aea01ec0d1811d029e0dfc0ce8a1102e609a412d82c316be12c45d0419d9a8a06746af81e4834716cc0d18c990cb208445af87ab0fde07540e9880b09821f3203dc4e709ee01ea0a7c11d0b660f9c0b94081886a16cc0408393029d020621a85b3010205fc0fa883d0b8e20ea0fac5b70b7620e20bfc2e108da130a03cc051055610d42d981f50b4a139c0bf8c7d1a1a1194042883700b607846ab8593082e104c3c0807919ba0efc1a882ff1aaa20241af880082ff07d42d2843502fd07ee23788b883f316cc0ec41bd8b6620dc1c98575029d05fe273818f0b6605fc0de85750e4606b40d881a7036a1e043b1879110320c8c07381e10207))) (q (q (ReplayFast.packedGroup 6 0xc589405580063072021c003182d00f60018b82805f000c5f8402b80062d4a005c96f0007002c0018c068017000c00540239a0e0bfc200876e8017002c03580551a1a008c0028043007a00ac1508d2119360f340598185010200bc21b8c00805f0fa433d865107be277c09489cc80570154035802b05ae062a015c02300aa01ac02e802f0016010c68682e5030a0f7c0058005007a270c4ef802b139a2774105805a80bb002c02a8d0d00462e9c6018b7d00662d2a017c063001600bc0b78d0d00ba0f7c0ae800b000a00f44e189df005626444cb80f513b901761ef89ad1386277c01989b680ab0f7402e404389d613745d5800b09d6138c07440338416017a011c0010015006e00f8cb700a9002e1ee800b0086000c005801b00460b5c6fb40238016006c01a803312d613ac155893700ce259c115820b07b62594150816f1a9e24244ac802305de097c3d284bd0f29019e005801b006a25ac019846507b625940b7806f12b2103c4a1819912d9006e076800b80ba000c603800b00d600cc00184eb00e20b5c033803305ae09ac01a816f000609f46af8dab0d5a00f4041801b169e28bc1068a8c80370f54275800300e60404077801b0bf610dc02b8bdf075e2aba039c00314b2016c5264071806613ac005806b00060b5c033806f84fa10c2035c00307b62ffa033cb4b011a2df202fc1c1049e031a02dc25f010d014e1d18da6801308240f3800900a901361ff8c8a809709dc66884b11a6604dc0e583950539012601b84b1026e0bd40924033809600cc00189628087000c4b4403380160f6c04c80131ac600d40858d65050a0f745f180330d5a320c6a4803d000629745c08b51156601061d78619019100ce6b28d63050a2f8c085801318162da45ce803f069a033402c8acd083e29da011c2ff08020ab200dc4e300e203ba00accdb0ae6163c1c1400f8d72368c14c833f01260054097400780820dc4033806a800b0014003801b001e343417e8508801f006c6868007001e03fc00d8d0d000e003c10d804d0037001c002850b05fa006c003800f1b6a0f7c00dc007001e279c00380050a160bf409540178cbe1822007c0a1059d001e0178005013601040198007001e0c9c005c0030315001e5d78bdb001e001428584450a0e16346eb809b00160c9c26c801719f20bcc1e680530146001c5568b7b14aa048c5fd40078146006c0118c1b08ea001c5c1402398562e240918aba803728e453480a514c9005e5ed800f000a142c22285070b1a375c04d800b064e00bc05d80170036309c5318b57157227ac0a6802304be082c057805b00ed006e222858d1bae026c005832713ce028c00d804316922dec6308bfa808711142c68dd70136002c01782d309b20994051801b155a236c5fb8b4914aa02bc10582ef03fe192c024817b19ea189402186208093012404d814105320a941588c5f19bd016e3068609008718dc30a82f08037026c00584450b1a375c05183cd09b2297c132809b005e306c60b8ab516a6010c23a80af05de07fc33886950d3e134c26883c7094e0a642d084250aba05042f3819f0ee5005e020809b005e01ec03783c118d2041c1fe801a8017111408481630016005a007c041013600bc002800f00670f5c2c1400f801e2ebc1ed8bb8801f001428380290312036c08a82e51b5e093400783db00be000c5a68c09040a2dfa007c00f17b500a6014803280a727c44f689d7014a26e2026cd0d0389005e2018422801f304c0268c1a801717742ef400580160014007400b975e003c0058005800a005c0018c008053000c069400b801e00142d98d0d01ae00a4029800b17b60e8c04d8041021a1c0a029c00f1a1a00a401780050b660cbc06b809b0082061c0b9817d027a16641d581b31a1601aa014c00f000a16cc68680d7013604140e7402784ca008c0a68c7a801f003c04b8027064e014a013c005004e13f4007805301420b3c0144053804e003c02d40279832003e70c8327001e012c029400f801e38640508327000a16cc1a5859d09e601cc390857b004d012e0018ba68057012c4ec400f800a386405083270b660b3c2ce83dd001d009e2788003004d003e1938053000a02841678bdb0afa036c19384f316a62f6c04883d7001e00ac3ff404396a6082c60b40298b6616745f180030afe1c82013c7210afa2f52002c029000a009c05080431a2a0594098832701b6062425c8079174a0f6c06c8a45154233dc5ba4079800a00a401380a1008634540b2832701b6045468680bb07b6017c275807900062f540878b4c80f3295c51a8a3d023229d202fc003181900a600280270142010c68a81650262036c08a818917b600a459d8b71153a29041248c28805300140138d1502ca2f6c050802900fe0934021832701b604540c48d0d0176017c03c8b4916f608145fb4079809a30845c2811916a9017e6128a69157e2e345ad8121021d013652f8b83156a02bc6c54027809a009c00189d8809b279c013c3df000a04ac03c802714822f0c02f8023088a16340268d030836375c5ed824d07ee2a7418e8ce9015e11bc59d82ef1a1e033a013c005025601e46868c1d11c2305c52f84450b1a013420d8dd717b60fdc18e8ab519d202bc22b846f004e2d4a03cc68f0212348420180e102c611b404e80df06161554473807905f10016002807d012f) (ReplayFast.packedGroup 5 0x9c40b8866900f2022c09981810e55006e015806b00160824031805d0e7608ac15d82e70a5a013c02a40119b7e0c5c008805904fa01f403c805f1a4600f2002c01700f601ac02e8067000a016c012804d1916344c147803d012a04c4005846f19f233741e683f7005a094403e829f026a017c03f8079003e02bc692801b0c2a084c31480430112009a016cc8b009a00f414d828f012a016c031844907161ef40458783030201e4018811100fe1d32013c31b00a9009602e801700f60014035802b004a01a4172802f0086046401e4025802e01ec01a802b00ba001402d806b0016009c01e8cab004a04c412f807d053e09c402f807f00f2018c1c58d470302065a013c2230066190402186c51a3601840174025802e01ec02e800504fa072c015806b0016082402d844907161ba43cc822b00ca089c245874d06660cec19680830f9a1f5c3e283a707420a4a002c06700d6001418b8cd50022016403e802b00f2017c12f82ef015e362c016803c802f0f94038806b05a601cc02e803b00b6005c2378037007a0a6c1f180671a420d0402f807d0742009c26c84e919d2015200bc06b0076016c038805d0056005c01e8c61006605240a1804300ce355c02f401780d600ac13080250076016c031807100ba011c6868043005e139410584750092005c02f814300ee1834302865118b60ae46a383a100f2057403e401780563434021820b004a1a3c64d81270166115c1e6807900fa129400b80c0808f01ac01582610076016c038807500ba002c05482090092103402f811100fe050c365815104561834328804a807701c403582d300e60174002800b00a611bc01b803d0536094c1f180671a420d0402f807d029a054430686050c8a385c023403799ba11bc01d830304ee071c01b808080a701ac002800b00e201740158053007a3184046813109d201540c6804880a700ac002800b00c601c4035805d0092103402f805300f235dc0a98de900fa063405c8cdb05de053402a85a50ee9014e130801d0272054430686510096010c569802e8097119420781b700aa01f4274805280930f8c033404780f205dc6b74037806e0124023804a80df00ac02d813f00be044403f806c808b0f8403340398072100c0ab80b7008a039405680e301ba36ea016c03504fa01bc016822b01ed00260108008800f0dd4003406f80de045a041c0bf00fd02060f58ce503dd01b60ad807d01860bfc2a3854b1be9000e001806c80ff000c042402d800600b203ec00317b501ee00189e680f3000c55a40738006238a038c003183101ae0018bae80cf000c60940638006305202fc00314bd01760018c1a80b7)) (q (ReplayFast.packedGroup 4 0x107c03c8cb1030602ac2f9800e8007001c002800100ba09bc13980b518fa01542d6806300060f643e84007800a00a46b2804500e1001602e806b002e01ec002801b0d5a016c0038dad00fa00246d78d3d04ea018c03c8df30079002602d806b1b5a01f41d0807104ce017426f8009007a383c702864b0c9e01e431f862b007235bc02f807f067e05140ca817b1bdd002613a801f1abe0082003c01b002e01ec002803500d6017403884df0056001c0b883191a76004401e400780d60014038802b04c6005c03d801b0d5a016c01a805d09be01f41d08009012a36bc0d58d3b00a2017c01180070a0e1fc2004c05b00fa0e84015800b04120ae4325864d00ae18c4362800900be044403f83af00da01e2004c16d1936100c1e680088037006c0334021822201fc3a7401f8a0e32b42358626803700141f08070802302340054005802e01ec035805d000a004466a804d1916344c1478dad00b600f404a816d00fa0a6c088807f04a2023c3a34011800a005c03d806b00ba00ac008805b003600f400f800b012a06ac0b08d3d00be01f46918078803f088c63b86490c8218cc127829b0412008404680331aa60abc274804308ae0e8402a807d0522091a00dc01700f60014015801100b601ac172827d1abe018c02f811100fe006c12f807d048a) (q (ReplayFast.packedGroup 2 0x2640098c751af2320c01e802b00fa01bc004400d87ca333403d4003800a0174001800d005d002603c804100bd000e002800300020062001c007000a027c015800302360eb4143859902d20e1c0c680150662034402a4003800a000400580071ac201ec00e809f00fa09a4017803f081a017c001803d0382) (ReplayFast.packedGroup 0 0x5d000a00040058007000601c4006805b01aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17728 : (runProg 6 (evenMask 217) (s17728,get4 s17728 0) p17728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h44 h71 h98 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u104 := (R u103 (R u101 (R u71 Z1988 71) 101) 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17728 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,(R Z7022 u111 111),Z985,Z985⟩,⟨(R u98 Z2160 98),(R (R (R (R Z7777 u44 44) u99 99) u108 108) u111 111),(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3357⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z6090,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1133,(R Z7292 u119 119),Z1133,Z1133⟩,(R (R Z2641 u99 99) u119 119),Z3721⟩,⟨⟨Z576,Z6749,Z576,Z576⟩,⟨(R u27 Z1377 27),(R Z7435 u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2898,(R Z4854 u8 8)⟩,⟨⟨Z728,Z6870,Z728,Z728⟩,⟨Z1549,(R Z7602 u99 99),Z1549,Z1549⟩,Z3178,Z5189⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5770,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R Z7194 u104 104),Z1032,Z1032⟩,⟨(R (R Z2380 u102 102) u109 109),(R Z7804 u104 104),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3445⟩,⟨⟨Z390,Z6242,Z390,Z390⟩,⟨(R u71 Z1180 71),Z7337,(R u71 Z1180 71),(R u71 Z1180 71)⟩,Z2666,Z3821⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z6780,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1398 27),(R (R Z7471 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u121 Z2937 121),(R Z4899 u8 8)⟩,⟨⟨Z809,(R Z6938 u104 104),Z809,Z809⟩,⟨Z1620,(R Z7628 u119 119),Z1620,Z1620⟩,Z3211,Z5340⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5869,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1069,(R Z7230 u104 104),Z1069,Z1069⟩,⟨Z2455,(R (R (R Z7828 u44 44) u108 108) u119 119),Z2455,Z2455⟩,Z3521⟩,⟨⟨Z465,Z6391,Z465,Z465⟩,⟨Z1234,(R (R Z7377 u44 44) u108 108),Z1234,Z1234⟩,Z2797,Z3879⟩,⟨⟨Z681,Z6803,Z681,Z681⟩,⟨Z1449,(R Z7510 u119 119),Z1449,Z1449⟩,(R u121 Z2975 121),Z4947⟩,⟨⟨(R u1 Z836 1),Z6970,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R (R Z7671 u44 44) u108 108) u119 119),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,Z3272,Z5431⟩⟩,⟨⟨⟨Z180,(R Z6022 u119 119),Z180,Z180⟩,⟨Z1107,(R Z7266 u104 104),Z1107,Z1107⟩,(R u98 Z2570 98),Z3579⟩,⟨⟨Z509,(R (R (R Z6602 u44 44) u104 104) u108 108),Z509,Z509⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7404 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2864,(R Z4788 u8 8)⟩,⟨⟨Z709,Z6836,Z709,Z709⟩,⟨Z1507,(R (R Z7549 u44 44) u108 108),Z1507,Z1507⟩,(R Z3075 u44 44),Z5038⟩,⟨⟨Z909,(R Z7006 u99 99),Z909,Z909⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z7714 u44 44) u108 108),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,Z3309,Z5510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5704,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1001,Z7026,Z1001,Z1001⟩,⟨(R Z2193 u44 44),(R Z7783 u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3375⟩,⟨⟨(R u103 (R u71 Z333 71) 103),Z6098,(R u103 (R u71 Z333 71) 103),(R u103 (R u71 Z333 71) 103)⟩,⟨Z1137,Z7307,Z1137,Z1137⟩,(R (R Z2646 u99 99) u119 119),Z3754⟩,⟨⟨Z602,(R Z6755 u99 99),Z602,Z602⟩,⟨(R u91 Z1381 91),(R Z7442 u119 119),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2909 u104 104) u119 119),(R Z4858 u8 8)⟩,⟨⟨(R u71 Z761 71),(R (R Z6876 u111 111) u119 119),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1554 27),(R Z7608 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z3192,Z5243⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5784,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1037,Z7202,Z1037,Z1037⟩,⟨Z2392,(R Z7812 u104 104),Z2392,Z2392⟩,Z3471⟩,⟨⟨(R Z405 u104 104),Z6282,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R Z1196 u119 119),Z7347,(R Z1196 u119 119),(R Z1196 u119 119)⟩,Z2673,Z3825⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6785 u104 104),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1404 27),(R Z7477 u119 119),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2941 121),(R Z4903 u8 8)⟩,⟨⟨Z815,Z6943,Z815,Z815⟩,⟨Z1629,(R Z7656 u99 99),Z1629,Z1629⟩,Z3234,Z5352⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1093 u69 69) u117 117),Z7235,(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u111 111),(R Z7834 u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111)⟩,Z3545⟩,⟨⟨Z480,Z6426,Z480,Z480⟩,⟨Z1241,(R (R (R Z7381 u44 44) u108 108) u119 119),Z1241,Z1241⟩,(R (R Z2804 u102 102) u117 117),(R Z4734 u8 8)⟩,⟨⟨Z686,Z6812,Z686,Z686⟩,⟨Z1481,(R (R Z7531 u99 99) u104 104),Z1481,Z1481⟩,(R u121 Z2981 121),Z4955⟩,⟨⟨(R u65 Z866 65),Z6979,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1787 u33 33) u39 39),Z7675,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z3277,Z5439⟩⟩,⟨⟨⟨Z187,Z6046,Z187,Z187⟩,⟨Z1112,(R (R Z7270 u104 104) u119 119),Z1112,Z1112⟩,(R u98 Z2581 98),Z3613⟩,⟨⟨(R u27 Z531 27),Z6662,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7414 u99 99),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2868,(R Z4806 u8 8)⟩,⟨⟨Z713,(R Z6853 u99 99),Z713,Z713⟩,⟨Z1519,Z7554,Z1519,Z1519⟩,(R Z3101 u108 108),Z5086⟩,⟨⟨Z931,(R Z7010 u104 104),Z931,Z931⟩,⟨(R (R Z2036 u8 8) u39 39),Z7719,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,Z3316,Z5535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5736,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,(R Z7032 u119 119),Z1006,Z1006⟩,⟨Z2329,(R (R Z7788 u99 99) u111 111),Z2329,Z2329⟩,Z3412⟩,⟨⟨(R u103 (R u71 Z346 71) 103),Z6186,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,⟨Z1141,Z7317,Z1141,Z1141⟩,Z2653,Z3789⟩,⟨⟨(R Z613 u108 108),(R Z6762 u119 119),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1385 91),(R (R Z7459 u99 99) u119 119),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u57 Z2929 57),(R Z4885 u8 8)⟩,⟨⟨Z783,(R Z6908 u99 99),Z783,Z783⟩,⟨(R u91 Z1585 91),(R (R (R Z7613 u44 44) u108 108) u111 111),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z3200,Z5309⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5846,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,(R Z7207 u104 104),Z1042,Z1042⟩,⟨Z2438,(R (R Z7820 u44 44) u108 108),Z2438,Z2438⟩,Z3489⟩,⟨⟨(R u1 Z415 1),Z6326,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1223,(R Z7366 u99 99),Z1223,Z1223⟩,Z2688,Z3858⟩,⟨⟨Z671,(R Z6791 u119 119),Z671,Z671⟩,⟨(R u91 Z1424 91),(R Z7486 u119 119),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2945 121),Z4908⟩,⟨⟨Z821,Z6953,Z821,Z821⟩,⟨Z1648,(R Z7661 u104 104),Z1648,Z1648⟩,(R (R Z3263 u111 111) u119 119),Z5379⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5970,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1097,Z7242,Z1097,Z1097⟩,⟨(R u121 Z2516 121),(R (R Z7846 u111 111) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3550⟩,⟨⟨Z485,(R (R Z6466 u44 44) u108 108),Z485,Z485⟩,⟨Z1249,(R Z7389 u111 111),Z1249,Z1249⟩,(R (R Z2827 u39 39) u53 53),(R Z4741 u8 8)⟩,⟨⟨Z700,Z6823,Z700,Z700⟩,⟨Z1498,(R Z7536 u99 99),Z1498,Z1498⟩,(R u57 (R u27 Z3014 27) 57),Z4965⟩,⟨⟨Z888,Z6986,Z888,Z888⟩,⟨Z1825,(R Z7685 u119 119),Z1825,Z1825⟩,Z3282,Z5472⟩⟩,⟨⟨⟨Z192,Z6058,Z192,Z192⟩,⟨Z1124,(R (R Z7275 u44 44) u108 108),Z1124,Z1124⟩,(R u98 Z2587 98),Z3644⟩,⟨⟨(R u91 Z548 91),(R Z6693 u119 119),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1326,Z7419,Z1326,Z1326⟩,Z2873,(R Z4826 u8 8)⟩,⟨⟨Z717,(R Z6857 u104 104),Z717,Z717⟩,⟨Z1537,(R Z7570 u104 104),Z1537,Z1537⟩,(R u57 Z3106 57),Z5111⟩,⟨⟨Z935,(R (R Z7014 u104 104) u119 119),Z935,Z935⟩,⟨(R u121 Z2100 121),(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3323,Z5604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5749,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,Z7176,Z1025,Z1025⟩,⟨Z2374,(R (R (R Z7800 u44 44) u104 104) u108 108),Z2374,Z2374⟩,Z3418⟩,⟨⟨(R u71 Z382 71),Z6222,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1148,Z7326,Z1148,Z1148⟩,Z2657,Z3799⟩,⟨⟨Z621,(R Z6771 u104 104),Z621,Z621⟩,⟨(R u91 Z1391 91),(R Z7464 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2933 121),(R Z4895 u8 8)⟩,⟨⟨(R Z801 u8 8),(R (R Z6925 u44 44) u108 108),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),(R (R Z7617 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z3204,Z5320⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5850,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z7219 u104 104),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2445,(R (R (R Z7824 u44 44) u108 108) u111 111),Z2445,Z2445⟩,Z3496⟩,⟨⟨(R u65 Z441 65),(R Z6369 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1227 u8 8),(R (R Z7372 u104 104) u111 111),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2753,Z3866⟩,⟨⟨Z676,(R Z6798 u104 104),Z676,Z676⟩,⟨(R u91 Z1428 91),Z7498,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u57 Z2953 57),Z4921⟩,⟨⟨Z828,(R Z6963 u104 104),Z828,Z828⟩,⟨Z1657,(R (R Z7667 u44 44) u108 108),Z1657,Z1657⟩,Z3268,Z5409⟩⟩,⟨⟨⟨Z173,(R Z5994 u99 99),Z173,Z173⟩,⟨Z1102,(R (R Z7260 u99 99) u111 111),Z1102,Z1102⟩,Z2554,Z3572⟩,⟨⟨Z504,Z6522,Z504,Z504⟩,⟨Z1254,Z7396,Z1254,Z1254⟩,Z2859,(R Z4784 u8 8)⟩,⟨⟨Z705,(R Z6830 u99 99),Z705,Z705⟩,⟨Z1503,(R Z7543 u104 104),Z1503,Z1503⟩,(R u121 (R u91 Z3040 91) 121),Z4987⟩,⟨⟨Z905,(R (R (R Z7002 u44 44) u99 99) u108 108),Z905,Z905⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R Z7703 u99 99) u119 119),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,Z3299,Z5493⟩⟩,⟨⟨⟨Z287,Z6078,Z287,Z287⟩,⟨Z1129,(R Z7281 u119 119),Z1129,Z1129⟩,Z2606,Z3692⟩,⟨⟨Z560,(R (R Z6724 u44 44) u108 108),Z560,Z560⟩,⟨Z1355,Z7428,Z1355,Z1355⟩,Z2877,(R Z4838 u8 8)⟩,⟨⟨Z723,(R (R Z6865 u44 44) u108 108),Z723,Z723⟩,⟨Z1542,Z7582,Z1542,Z1542⟩,(R u121 Z3144 121),Z5153⟩,⟨⟨(R u91 Z970 91),(R (R Z7018 u44 44) u108 108),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z2139 u34 34) u44 44),(R (R Z7773 u99 99) u104 104),(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,Z3351,Z5633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5659,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z7023,Z989,Z989⟩,⟨(R u98 Z2161 98),(R (R (R Z7778 u44 44) u99 99) u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z3359⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z6092,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1134,(R Z7299 u104 104),Z1134,Z1134⟩,(R Z2642 u119 119),Z3724⟩,⟨⟨(R Z588 u44 44),Z6750,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1378 91),(R (R Z7437 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2900,(R Z4855 u8 8)⟩,⟨⟨(R u71 Z752 71),Z6871,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1550,(R (R (R Z7605 u44 44) u104 104) u108 108),Z1550,Z1550⟩,Z3180,Z5215⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5779,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1034,Z7198,Z1034,Z1034⟩,⟨(R Z2381 u102 102),(R Z7805 u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3446⟩,⟨⟨Z391,Z6246,Z391,Z391⟩,⟨(R u71 Z1182 71),Z7340,(R u71 Z1182 71),(R u71 Z1182 71)⟩,Z2667,Z3822⟩,⟨⟨Z645,Z6781,Z645,Z645⟩,⟨(R u27 Z1400 27),(R (R Z7473 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2938 121),(R Z4900 u8 8)⟩,⟨⟨Z810,(R (R Z6939 u44 44) u108 108),Z810,Z810⟩,⟨Z1621,(R Z7632 u119 119),Z1621,Z1621⟩,Z3214,Z5341⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5870,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1089 u69 69),(R (R Z7231 u44 44) u108 108),(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R Z2458 u44 44),(R (R Z7829 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3522⟩,⟨⟨Z471,Z6402,Z471,Z471⟩,⟨Z1235,(R (R (R Z7378 u44 44) u108 108) u111 111),Z1235,Z1235⟩,(R (R Z2800 u102 102) u117 117),Z3880⟩,⟨⟨Z682,(R Z6809 u99 99),Z682,Z682⟩,⟨Z1455,(R (R Z7515 u44 44) u108 108),Z1455,Z1455⟩,(R u121 Z2976 121),Z4948⟩,⟨⟨(R u1 Z840 1),(R Z6973 u99 99),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z7672 u44 44) u108 108),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,Z3273,Z5432⟩⟩,⟨⟨⟨Z182,Z6034,Z182,Z182⟩,⟨Z1108,(R (R Z7267 u104 104) u111 111),Z1108,Z1108⟩,(R u98 Z2573 98),Z3589⟩,⟨⟨Z510,(R (R (R Z6604 u44 44) u104 104) u108 108),Z510,Z510⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7405,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2865,(R Z4797 u8 8)⟩,⟨⟨Z710,(R (R (R Z6849 u44 44) u99 99) u108 108),Z710,Z710⟩,⟨Z1510,(R (R (R Z7550 u44 44) u108 108) u119 119),Z1510,Z1510⟩,(R Z3076 u44 44),Z5053⟩,⟨⟨Z922,(R (R Z7007 u99 99) u119 119),Z922,Z922⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z7715 u44 44) u108 108),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,Z3310,Z5517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,(R Z7027 u111 111),Z1002,Z1002⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R Z7784 u99 99),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,Z3376⟩,⟨⟨(R u71 Z334 71),Z6170,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1138,Z7309,Z1138,Z1138⟩,Z2647,Z3756⟩,⟨⟨Z605,Z6758,Z605,Z605⟩,⟨(R u91 Z1382 91),(R (R (R Z7454 u44 44) u99 99) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R Z2910 u104 104) u119 119),(R Z4878 u8 8)⟩,⟨⟨(R u71 Z764 71),Z6878,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1565 27),(R Z7609 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z3194,Z5294⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,Z7203,Z1038,Z1038⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z7813 u104 104) u119 119),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3472⟩,⟨⟨Z406,(R Z6286 u119 119),Z406,Z406⟩,⟨Z1201,(R Z7351 u119 119),Z1201,Z1201⟩,Z2676,Z3830⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6786 u44 44) u108 108),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1421 91),Z7483,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2942 121),Z4904⟩,⟨⟨Z817,(R Z6944 u119 119),Z817,Z817⟩,⟨Z1640,(R Z7657 u99 99),Z1640,Z1640⟩,(R (R Z3258 u111 111) u119 119),Z5366⟩⟩,⟨⟨⟨Z141,Z5954,Z141,Z141⟩,⟨(R (R Z1094 u69 69) u117 117),(R Z7236 u119 119),(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,⟨(R (R Z2485 u104 104) u111 111),Z7837,(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,Z3546⟩,⟨⟨Z481,Z6438,Z481,Z481⟩,⟨Z1243,Z7384,Z1243,Z1243⟩,(R Z2805 u102 102),(R Z4735 u8 8)⟩,⟨⟨Z687,Z6815,Z687,Z687⟩,⟨Z1494,(R (R (R Z7532 u44 44) u99 99) u108 108),Z1494,Z1494⟩,(R u121 Z2982 121),Z4956⟩,⟨⟨(R u65 Z868 65),(R Z6980 u119 119),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7676 u119 119),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z3278,Z5443⟩⟩,⟨⟨⟨Z188,Z6050,Z188,Z188⟩,⟨Z1114,(R (R Z7272 u44 44) u108 108),Z1114,Z1114⟩,(R u98 Z2583 98),Z3619⟩,⟨⟨(R u91 Z541 91),(R Z6666 u119 119),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,(R Z7415 u104 104),Z1307,Z1307⟩,Z2869,(R Z4808 u8 8)⟩,⟨⟨Z714,(R (R Z6854 u99 99) u119 119),Z714,Z714⟩,⟨Z1521,(R Z7555 u119 119),Z1521,Z1521⟩,(R Z3102 u108 108),Z5089⟩,⟨⟨Z932,(R (R Z7011 u104 104) u111 111),Z932,Z932⟩,⟨(R u57 Z2067 57),(R Z7721 u119 119),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3317,Z5582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,Z7033,Z1008,Z1008⟩,⟨Z2367,(R (R (R Z7797 u44 44) u104 104) u108 108),Z2367,Z2367⟩,Z3413⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z6190,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1142,(R Z7318 u119 119),Z1142,Z1142⟩,Z2654,Z3793⟩,⟨⟨(R Z614 u108 108),Z6765,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1387 91),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2930 121),(R Z4886 u8 8)⟩,⟨⟨Z787,(R (R Z6910 u44 44) u108 108),Z787,Z787⟩,⟨(R u91 Z1586 91),(R (R Z7614 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z3201,Z5313⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,(R (R Z7208 u44 44) u108 108),Z1047,Z1047⟩,⟨Z2439,(R (R (R Z7821 u44 44) u108 108) u119 119),Z2439,Z2439⟩,Z3491⟩,⟨⟨Z429,Z6338,Z429,Z429⟩,⟨(R Z1224 u8 8),(R Z7367 u99 99),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2689,Z3859⟩,⟨⟨Z672,Z6794,Z672,Z672⟩,⟨(R u91 Z1425 91),(R Z7488 u119 119),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u57 Z2947 57),Z4910⟩,⟨⟨Z822,(R Z6954 u111 111),Z822,Z822⟩,⟨Z1653,(R Z7663 u104 104),Z1653,Z1653⟩,Z3264,Z5399⟩⟩,⟨⟨⟨Z165,Z5974,Z165,Z165⟩,⟨Z1098,(R Z7246 u119 119),Z1098,Z1098⟩,⟨(R u121 Z2523 121),(R (R Z7848 u111 111) u119 119),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3563⟩,⟨⟨Z492,Z6482,Z492,Z492⟩,⟨Z1251,Z7392,Z1251,Z1251⟩,(R (R Z2829 u39 39) u53 53),(R Z4744 u8 8)⟩,⟨⟨Z701,Z6825,Z701,Z701⟩,⟨Z1499,(R (R (R Z7539 u44 44) u104 104) u108 108),Z1499,Z1499⟩,(R u57 (R u27 Z3015 27) 57),Z4975⟩,⟨⟨Z894,(R Z6987 u111 111),Z894,Z894⟩,⟨Z1828,(R (R (R Z7698 u44 44) u99 99) u108 108),Z1828,Z1828⟩,Z3283,Z5489⟩⟩,⟨⟨⟨Z193,(R Z6066 u99 99),Z193,Z193⟩,⟨Z1125,(R (R (R Z7276 u44 44) u108 108) u119 119),Z1125,Z1125⟩,Z2589,Z3645⟩,⟨⟨(R u91 Z550 91),Z6716,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1330,Z7420,Z1330,Z1330⟩,Z2874,(R Z4827 u8 8)⟩,⟨⟨Z718,(R Z6859 u104 104),Z718,Z718⟩,⟨Z1539,(R (R Z7571 u44 44) u108 108),Z1539,Z1539⟩,(R u57 Z3112 57),Z5120⟩,⟨⟨(R u27 Z945 27),(R Z7015 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2106 121),(R (R Z7770 u99 99) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3325,Z5610⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5750,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1027,(R Z7180 u104 104),Z1027,Z1027⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R (R (R Z7801 u44 44) u104 104) u108 108) u119 119),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3433⟩,⟨⟨(R u71 Z384 71),Z6224,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1152,Z7329,Z1152,Z1152⟩,Z2662,Z3817⟩,⟨⟨(R Z639 u5 5),Z6773,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1392 91),(R Z7465 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2934 121),(R Z4896 u8 8)⟩,⟨⟨(R Z803 u8 8),(R Z6927 u111 111),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),(R Z7618 u111 111),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z3207,Z5322⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5851,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1066 u5 5) u53 53),(R (R Z7220 u44 44) u108 108),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2449,(R (R (R (R Z7825 u44 44) u108 108) u111 111) u119 119),Z2449,Z2449⟩,Z3508⟩,⟨⟨(R u65 Z443 65),(R (R Z6374 u44 44) u108 108),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1228,(R Z7373 u104 104),Z1228,Z1228⟩,(R Z2775 u53 53),Z3868⟩,⟨⟨Z677,(R (R Z6799 u44 44) u108 108),Z677,Z677⟩,⟨(R u91 Z1429 91),(R Z7504 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u57 Z2954 57),Z4937⟩,⟨⟨Z829,(R (R Z6964 u44 44) u108 108),Z829,Z829⟩,⟨Z1658,(R (R (R Z7668 u44 44) u108 108) u111 111),Z1658,Z1658⟩,Z3269,Z5412⟩⟩,⟨⟨⟨Z174,(R (R Z6002 u44 44) u108 108),Z174,Z174⟩,⟨Z1103,(R Z7261 u99 99),Z1103,Z1103⟩,(R Z2562 u34 34),Z3574⟩,⟨⟨Z506,(R (R Z6572 u99 99) u104 104),Z506,Z506⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7400,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2860,(R Z4785 u8 8)⟩,⟨⟨Z706,(R (R Z6832 u44 44) u108 108),Z706,Z706⟩,⟨Z1504,(R (R Z7544 u104 104) u119 119),Z1504,Z1504⟩,(R u121 (R u91 Z3041 91) 121),Z4991⟩,⟨⟨Z906,(R Z7003 u99 99),Z906,Z906⟩,⟨(R u38 (R u37 Z1907 37) 38),(R (R (R Z7705 u44 44) u104 104) u108 108),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,Z3303,Z5503⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6082 u111 111),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1130,Z7287,Z1130,Z1130⟩,Z2613,Z3694⟩,⟨⟨Z565,Z6725,Z565,Z565⟩,⟨Z1356,Z7430,Z1356,Z1356⟩,Z2878,(R Z4844 u8 8)⟩,⟨⟨Z724,(R (R Z6866 u44 44) u108 108),Z724,Z724⟩,⟨Z1544,(R (R Z7597 u99 99) u104 104),Z1544,Z1544⟩,Z3172,Z5173⟩,⟨⟨(R u91 Z971 91),(R (R Z7019 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2143 u34 34) u44 44),(R (R (R Z7774 u99 99) u104 104) u119 119),(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,Z3352,Z5634⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z990,Z7024,Z990,Z990⟩,⟨Z2162,(R (R (R Z7779 u44 44) u99 99) u108 108),Z2162,Z2162⟩,Z3372⟩,⟨⟨(R u71 Z331 71),(R Z6094 u119 119),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1135,(R (R Z7300 u44 44) u108 108),Z1135,Z1135⟩,(R Z2644 u99 99),Z3750⟩,⟨⟨Z593,Z6752,Z593,Z593⟩,⟨(R u91 Z1379 91),Z7440,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2903,(R Z4856 u8 8)⟩,⟨⟨(R u71 Z755 71),(R Z6872 u119 119),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1551,(R Z7606 u104 104),Z1551,Z1551⟩,Z3184,Z5228⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5780,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,Z7199,Z1035,Z1035⟩,⟨Z2388,(R (R Z7806 u104 104) u119 119),Z2388,Z2388⟩,Z3447⟩,⟨⟨Z393,Z6250,Z393,Z393⟩,⟨(R u71 Z1186 71),(R Z7341 u119 119),(R u71 Z1186 71),(R u71 Z1186 71)⟩,Z2670,Z3823⟩,⟨⟨Z656,Z6782,Z656,Z656⟩,⟨(R u27 Z1401 27),Z7475,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2939 121),(R Z4901 u8 8)⟩,⟨⟨Z811,Z6940,Z811,Z811⟩,⟨Z1622,(R (R Z7636 u44 44) u108 108),Z1622,Z1622⟩,Z3219,Z5348⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5871,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1091 u69 69) u117 117),Z7232,(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,⟨Z2477,(R (R (R Z7830 u44 44) u108 108) u119 119),Z2477,Z2477⟩,Z3524⟩,⟨⟨Z472,Z6406,Z472,Z472⟩,⟨Z1238,(R (R Z7379 u44 44) u108 108),Z1238,Z1238⟩,(R (R Z2802 u102 102) u117 117),Z3881⟩,⟨⟨Z683,(R Z6810 u104 104),Z683,Z683⟩,⟨Z1461,Z7516,Z1461,Z1461⟩,(R u121 Z2978 121),Z4949⟩,⟨⟨(R u65 Z859 65),(R (R Z6975 u44 44) u108 108),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z7673 u111 111),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z3274,Z5436⟩⟩,⟨⟨⟨Z184,Z6038,Z184,Z184⟩,⟨Z1109,(R Z7268 u104 104),Z1109,Z1109⟩,(R u98 Z2579 98),Z3599⟩,⟨⟨Z511,(R Z6620 u104 104),Z511,Z511⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7408,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2866,(R Z4800 u8 8)⟩,⟨⟨Z711,(R Z6850 u99 99),Z711,Z711⟩,⟨Z1512,(R (R Z7551 u44 44) u108 108),Z1512,Z1512⟩,(R Z3099 u108 108),Z5075⟩,⟨⟨Z924,(R Z7008 u99 99),Z924,Z924⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R (R Z7716 u44 44) u108 108) u119 119),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,Z3312,Z5528⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z5734,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1003,(R Z7028 u111 111),Z1003,Z1003⟩,⟨(R (R Z2219 u108 108) u111 111),(R (R Z7785 u99 99) u119 119),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,Z3378⟩,⟨⟨(R u103 (R u71 Z335 71) 103),Z6174,(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,⟨Z1139,(R Z7311 u99 99),Z1139,Z1139⟩,Z2648,Z3758⟩,⟨⟨Z608,Z6760,Z608,Z608⟩,⟨(R u91 Z1383 91),(R Z7457 u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u57 Z2916 57),(R Z4879 u8 8)⟩,⟨⟨(R Z773 u111 111),(R Z6879 u119 119),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u27 Z1572 27),(R (R Z7610 u104 104) u119 119),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z3198,Z5307⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5839,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1040,Z7204,Z1040,Z1040⟩,⟨Z2435,(R (R (R Z7818 u44 44) u108 108) u111 111),Z2435,Z2435⟩,Z3475⟩,⟨⟨(R u1 Z408 1),Z6294,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1208,(R (R Z7362 u99 99) u104 104),Z1208,Z1208⟩,Z2686,Z3839⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6787,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1422 91),(R Z7484 u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2943 121),Z4905⟩,⟨⟨Z818,(R Z6950 u99 99),Z818,Z818⟩,⟨Z1646,(R (R Z7658 u99 99) u119 119),Z1646,Z1646⟩,(R Z3260 u111 111),Z5377⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5962,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1095,(R Z7239 u99 99),Z1095,Z1095⟩,⟨(R (R (R Z2486 u104 104) u108 108) u111 111),(R Z7838 u119 119),(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111)⟩,Z3547⟩,⟨⟨Z482,Z6450,Z482,Z482⟩,⟨Z1244,Z7385,Z1244,Z1244⟩,Z2813,(R Z4738 u8 8)⟩,⟨⟨Z688,(R Z6821 u104 104),Z688,Z688⟩,⟨Z1495,(R Z7533 u99 99),Z1495,Z1495⟩,(R u57 (R u27 Z3003 27) 57),Z4959⟩,⟨⟨Z878,(R Z6983 u99 99),Z878,Z878⟩,⟨Z1818,Z7682,Z1818,Z1818⟩,Z3279,Z5457⟩⟩,⟨⟨⟨Z189,Z6052,Z189,Z189⟩,⟨Z1122,(R (R (R Z7273 u44 44) u108 108) u111 111),Z1122,Z1122⟩,(R u98 Z2584 98),Z3620⟩,⟨⟨(R u91 Z544 91),(R (R Z6682 u111 111) u119 119),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1321,(R (R Z7416 u44 44) u108 108),Z1321,Z1321⟩,Z2871,(R Z4812 u8 8)⟩,⟨⟨Z715,(R Z6855 u99 99),Z715,Z715⟩,⟨Z1530,(R (R Z7559 u111 111) u119 119),Z1530,Z1530⟩,(R Z3103 u108 108),Z5090⟩,⟨⟨Z933,(R Z7012 u104 104),Z933,Z933⟩,⟨(R u57 Z2080 57),Z7727,(R u57 Z2080 57),(R u57 Z2080 57)⟩,Z3319,Z5594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5747,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1011,(R Z7034 u119 119),Z1011,Z1011⟩,⟨Z2368,(R (R (R (R Z7798 u44 44) u104 104) u108 108) u111 111),Z2368,Z2368⟩,Z3415⟩,⟨⟨(R u71 Z380 71),(R Z6198 u99 99),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1143,Z7321,Z1143,Z1143⟩,Z2655,Z3794⟩,⟨⟨(R Z616 u108 108),Z6767,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1388 91),(R Z7462 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2931 121),(R Z4888 u8 8)⟩,⟨⟨(R Z798 u8 8),Z6914,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1590 91),(R (R Z7615 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z3202,Z5314⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5848,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1053,Z7209,Z1053,Z1053⟩,⟨Z2443,(R (R Z7822 u44 44) u108 108),Z2443,Z2443⟩,Z3493⟩,⟨⟨(R u65 Z434 65),Z6350,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1225 u8 8),(R (R (R Z7370 u44 44) u104 104) u108 108),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2692,Z3861⟩,⟨⟨Z673,Z6795,Z673,Z673⟩,⟨(R u91 Z1426 91),(R Z7493 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u57 Z2948 57),Z4911⟩,⟨⟨Z823,(R Z6957 u119 119),Z823,Z823⟩,⟨Z1654,(R Z7664 u104 104),Z1654,Z1654⟩,Z3265,Z5402⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5978,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1100,(R (R Z7257 u99 99) u104 104),Z1100,Z1100⟩,⟨(R u121 Z2529 121),(R Z7849 u119 119),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3564⟩,⟨⟨Z498,(R Z6498 u99 99),Z498,Z498⟩,⟨Z1252,(R Z7393 u119 119),Z1252,Z1252⟩,(R (R Z2830 u39 39) u53 53),(R Z4779 u8 8)⟩,⟨⟨Z702,Z6826,Z702,Z702⟩,⟨Z1500,(R Z7540 u104 104),Z1500,Z1500⟩,(R u121 (R u91 Z3029 91) 121),Z4980⟩,⟨⟨Z898,Z6988,Z898,Z898⟩,⟨Z1837,(R Z7699 u99 99),Z1837,Z1837⟩,Z3284,Z5490⟩⟩,⟨⟨⟨Z247,(R (R Z6074 u44 44) u108 108),Z247,Z247⟩,⟨Z1127,Z7279,Z1127,Z1127⟩,Z2600,Z3649⟩,⟨⟨(R u91 Z554 91),(R Z6722 u99 99),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1347,(R Z7425 u99 99),Z1347,Z1347⟩,Z2875,(R Z4833 u8 8)⟩,⟨⟨Z720,(R Z6860 u104 104),Z720,Z720⟩,⟨Z1540,Z7572,Z1540,Z1540⟩,(R u121 Z3132 121),Z5126⟩,⟨⟨(R u27 Z954 27),(R (R Z7016 u44 44) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R (R Z7771 u99 99) u104 104) u111 111),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3326,Z5612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5751,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,Z7182,Z1028,Z1028⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R (R Z7802 u44 44) u104 104) u108 108),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3441⟩,⟨⟨(R u71 Z385 71),(R Z6226 u119 119),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1163,(R Z7335 u104 104),Z1163,Z1163⟩,Z2664,Z3818⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z6776,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1393 91),(R (R Z7468 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2935 121),(R Z4897 u8 8)⟩,⟨⟨Z804,Z6932,Z804,Z804⟩,⟨(R u91 Z1598 91),Z7620,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3208,Z5325⟩⟩,⟨⟨⟨Z88,Z5852,Z88,Z88⟩,⟨(R (R Z1067 u5 5) u53 53),Z7221,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2450,(R (R (R Z7826 u44 44) u108 108) u111 111),Z2450,Z2450⟩,Z3517⟩,⟨⟨Z455,Z6378,Z455,Z455⟩,⟨Z1231,(R Z7374 u104 104),Z1231,Z1231⟩,Z2792,Z3875⟩,⟨⟨Z679,Z6800,Z679,Z679⟩,⟨(R u91 Z1430 91),Z7506,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2973 121),Z4939⟩,⟨⟨Z830,Z6965,Z830,Z830⟩,⟨(R u98 Z1752 98),(R (R Z7669 u44 44) u108 108),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z3270,Z5424⟩⟩,⟨⟨⟨Z178,Z6006,Z178,Z178⟩,⟨Z1105,(R Z7262 u99 99),Z1105,Z1105⟩,(R Z2564 u34 34),Z3575⟩,⟨⟨Z507,(R Z6578 u99 99),Z507,Z507⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7402 u99 99),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2862,(R Z4786 u8 8)⟩,⟨⟨Z707,Z6833,Z707,Z707⟩,⟨Z1505,(R (R Z7546 u44 44) u108 108),Z1505,Z1505⟩,Z3052,Z5005⟩,⟨⟨Z907,(R (R Z7004 u99 99) u111 111),Z907,Z907⟩,⟨(R u38 (R u37 Z1908 37) 38),(R (R Z7712 u44 44) u108 108),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,Z3304,Z5505⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6084 u111 111),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1131,(R Z7288 u119 119),Z1131,Z1131⟩,Z2616,Z3696⟩,⟨⟨Z566,Z6728,Z566,Z566⟩,⟨Z1357,Z7431,Z1357,Z1357⟩,Z2879,(R Z4845 u8 8)⟩,⟨⟨Z725,(R (R (R Z6867 u44 44) u108 108) u119 119),Z725,Z725⟩,⟨Z1547,(R (R (R Z7598 u44 44) u99 99) u108 108),Z1547,Z1547⟩,Z3173,Z5174⟩,⟨⟨(R u91 Z977 91),(R (R (R Z7020 u44 44) u108 108) u119 119),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z2148 98),(R (R Z7775 u99 99) u104 104),(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3353,Z5643⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5703,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z995,(R Z7025 u119 119),Z995,Z995⟩,⟨(R Z2166 u108 108),(R (R (R (R Z7780 u44 44) u99 99) u108 108) u119 119),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3373⟩,⟨⟨(R u71 Z332 71),(R Z6096 u119 119),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1136,Z7304,Z1136,Z1136⟩,(R (R Z2645 u99 99) u119 119),Z3752⟩,⟨⟨Z596,Z6753,Z596,Z596⟩,⟨(R u91 Z1380 91),Z7441,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2908 u104 104) u119 119),(R Z4857 u8 8)⟩,⟨⟨(R u71 Z758 71),(R Z6875 u111 111),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1552,(R (R Z7607 u104 104) u111 111),Z1552,Z1552⟩,Z3187,Z5230⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5783,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1036,(R Z7200 u119 119),Z1036,Z1036⟩,⟨Z2389,(R (R Z7808 u104 104) u111 111),Z2389,Z2389⟩,Z3469⟩,⟨⟨Z396,(R Z6258 u99 99),Z396,Z396⟩,⟨(R u71 Z1188 71),(R (R Z7346 u44 44) u108 108),(R u71 Z1188 71),(R u71 Z1188 71)⟩,Z2672,Z3824⟩,⟨⟨(R Z665 u69 69),(R Z6784 u99 99),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1402 27),Z7476,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2940 121),(R Z4902 u8 8)⟩,⟨⟨Z812,Z6942,Z812,Z812⟩,⟨Z1626,(R (R (R Z7653 u44 44) u99 99) u108 108),Z1626,Z1626⟩,Z3221,Z5350⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5872,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1092 u69 69) u117 117),Z7234,(R (R Z1092 u69 69) u117 117),(R (R Z1092 u69 69) u117 117)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),(R Z7833 u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,Z3525⟩,⟨⟨Z475,(R Z6417 u104 104),Z475,Z475⟩,⟨Z1240,(R (R Z7380 u44 44) u108 108),Z1240,Z1240⟩,(R (R Z2803 u102 102) u117 117),(R Z4733 u8 8)⟩,⟨⟨Z685,(R (R Z6811 u44 44) u108 108),Z685,Z685⟩,⟨Z1470,Z7519,Z1470,Z1470⟩,(R u121 Z2979 121),Z4952⟩,⟨⟨(R u65 Z862 65),Z6978,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R (R Z1786 u33 33) u39 39),Z7674,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z3275,Z5438⟩⟩,⟨⟨⟨Z186,Z6042,Z186,Z186⟩,⟨Z1110,(R Z7269 u104 104),Z1110,Z1110⟩,Z2580,Z3602⟩,⟨⟨(R u27 Z518 27),(R Z6628 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7409 u119 119),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2867,(R Z4802 u8 8)⟩,⟨⟨Z712,(R Z6852 u99 99),Z712,Z712⟩,⟨Z1513,(R Z7552 u111 111),Z1513,Z1513⟩,Z3100,Z5077⟩,⟨⟨Z930,(R (R (R Z7009 u44 44) u104 104) u108 108),Z930,Z930⟩,⟨(R u38 Z2025 38),(R (R Z7717 u44 44) u108 108),(R u38 Z2025 38),(R u38 Z2025 38)⟩,Z3313,Z5533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,Z7031,Z1005,Z1005⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R Z7787 u99 99) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,Z3403⟩,⟨⟨(R u103 (R u71 Z336 71) 103),Z6182,(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,⟨Z1140,Z7314,Z1140,Z1140⟩,Z2652,Z3780⟩,⟨⟨Z612,Z6761,Z612,Z612⟩,⟨(R u91 Z1384 91),(R Z7458 u99 99),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u57 Z2917 57),(R Z4884 u8 8)⟩,⟨⟨Z777,(R Z6881 u119 119),Z777,Z777⟩,⟨(R u91 Z1584 91),(R (R Z7612 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z3199,Z5308⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5843,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1041,(R Z7206 u99 99),Z1041,Z1041⟩,⟨Z2437,(R (R Z7819 u44 44) u108 108),Z2437,Z2437⟩,Z3488⟩,⟨⟨(R u1 Z411 1),Z6306,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1222 u8 8),(R (R Z7365 u99 99) u111 111),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2687,Z3854⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6790,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1423 91),Z7485,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2944 121),Z4906⟩,⟨⟨Z820,(R (R Z6952 u44 44) u108 108),Z820,Z820⟩,⟨Z1647,(R (R (R Z7660 u44 44) u104 104) u108 108),Z1647,Z1647⟩,(R (R Z3262 u111 111) u119 119),Z5378⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5966,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1096,(R (R Z7241 u44 44) u108 108),Z1096,Z1096⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7840 u119 119),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3548⟩,⟨⟨Z484,(R Z6462 u104 104),Z484,Z484⟩,⟨Z1248,(R Z7386 u119 119),Z1248,Z1248⟩,Z2815,(R Z4740 u8 8)⟩,⟨⟨Z699,(R (R Z6822 u44 44) u108 108),Z699,Z699⟩,⟨Z1496,(R (R Z7534 u99 99) u111 111),Z1496,Z1496⟩,(R u57 (R u27 Z3012 27) 57),Z4962⟩,⟨⟨Z883,(R (R Z6985 u44 44) u108 108),Z883,Z883⟩,⟨Z1824,(R Z7683 u119 119),Z1824,Z1824⟩,Z3281,Z5469⟩⟩,⟨⟨⟨Z190,Z6054,Z190,Z190⟩,⟨Z1123,(R (R Z7274 u44 44) u108 108),Z1123,Z1123⟩,(R u98 Z2586 98),Z3642⟩,⟨⟨(R u91 Z546 91),Z6690,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1324,Z7417,Z1324,Z1324⟩,Z2872,(R Z4822 u8 8)⟩,⟨⟨Z716,(R (R (R Z6856 u44 44) u104 104) u108 108),Z716,Z716⟩,⟨Z1533,Z7561,Z1533,Z1533⟩,Z3105,Z5091⟩,⟨⟨Z934,(R Z7013 u104 104),Z934,Z934⟩,⟨(R u121 Z2093 121),(R Z7728 u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3321,Z5601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5748,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1021,(R Z7036 u119 119),Z1021,Z1021⟩,⟨Z2371,(R (R (R Z7799 u44 44) u104 104) u108 108),Z2371,Z2371⟩,Z3417⟩,⟨⟨(R u71 Z381 71),Z6210,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1146,(R Z7324 u104 104),Z1146,Z1146⟩,Z2656,Z3795⟩,⟨⟨(R Z617 u108 108),Z6768,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1389 91),(R (R Z7463 u104 104) u111 111),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2932 121),(R Z4894 u8 8)⟩,⟨⟨(R Z799 u8 8),(R Z6923 u99 99),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),(R (R (R Z7616 u44 44) u108 108) u119 119),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z3203,Z5316⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5849,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1063 u5 5),Z7212,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z2444,(R (R (R Z7823 u44 44) u108 108) u111 111),Z2444,Z2444⟩,Z3495⟩,⟨⟨(R u65 Z437 65),Z6358,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1226 u8 8),(R Z7371 u104 104),(R Z1226 u8 8),(R Z1226 u8 8)⟩,Z2695,Z3862⟩,⟨⟨Z674,(R Z6797 u99 99),Z674,Z674⟩,⟨(R u91 Z1427 91),Z7495,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u57 Z2950 57),Z4915⟩,⟨⟨Z824,(R Z6962 u99 99),Z824,Z824⟩,⟨Z1656,(R (R Z7665 u104 104) u119 119),Z1656,Z1656⟩,Z3266,Z5408⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5986,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1101,(R Z7259 u99 99),Z1101,Z1101⟩,Z2541,Z3570⟩,⟨⟨Z501,Z6510,Z501,Z501⟩,⟨Z1253,(R Z7395 u119 119),Z1253,Z1253⟩,(R (R Z2832 u39 39) u53 53),(R Z4780 u8 8)⟩,⟨⟨Z704,(R Z6827 u119 119),Z704,Z704⟩,⟨Z1501,(R (R Z7541 u104 104) u111 111),Z1501,Z1501⟩,(R u121 (R u91 Z3038 91) 121),Z4981⟩,⟨⟨Z904,(R (R Z7001 u99 99) u104 104),Z904,Z904⟩,⟨(R u98 Z1860 98),(R Z7701 u99 99),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z3295,Z5491⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z6076 u44 44) u108 108),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1128,Z7280,Z1128,Z1128⟩,Z2604,Z3691⟩,⟨⟨(R u91 Z557 91),(R Z6723 u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1354,(R (R Z7427 u44 44) u108 108),Z1354,Z1354⟩,Z2876,(R Z4834 u8 8)⟩,⟨⟨Z721,(R (R Z6863 u44 44) u108 108),Z721,Z721⟩,⟨Z1541,(R (R Z7581 u44 44) u108 108),Z1541,Z1541⟩,(R u121 Z3138 121),Z5144⟩,⟨⟨(R u91 Z964 91),(R (R (R Z7017 u44 44) u108 108) u111 111),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2117,(R (R Z7772 u99 99) u104 104),Z2117,Z2117⟩,Z3339,Z5613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5752,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,Z7185,Z1029,Z1029⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z7803 u104 104) u111 111),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3443⟩,⟨⟨(R u71 Z387 71),Z6234,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u71 Z1177 71),(R (R Z7336 u44 44) u108 108),(R u71 Z1177 71),(R u71 Z1177 71)⟩,Z2665,Z3820⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z6777 u119 119),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1397 27),(R (R (R Z7469 u44 44) u108 108) u111 111),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 Z2936 121),(R Z4898 u8 8)⟩,⟨⟨Z806,(R Z6937 u99 99),Z806,Z806⟩,⟨Z1606,Z7627,Z1606,Z1606⟩,Z3210,Z5336⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5863,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1068 u5 5) u53 53),Z7224,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2451,(R (R Z7827 u44 44) u108 108),Z2451,Z2451⟩,Z3519⟩,⟨⟨Z459,Z6390,Z459,Z459⟩,⟨Z1232,(R (R Z7375 u104 104) u119 119),Z1232,Z1232⟩,Z2794,Z3876⟩,⟨⟨Z680,(R Z6801 u111 111),Z680,Z680⟩,⟨Z1447,Z7509,Z1447,Z1447⟩,(R u121 Z2974 121),Z4940⟩,⟨⟨(R u1 Z833 1),(R Z6966 u111 111),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R Z7670 u44 44) u108 108),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,Z3271,Z5427⟩⟩,⟨⟨⟨Z179,Z6018,Z179,Z179⟩,⟨Z1106,(R (R (R Z7265 u44 44) u104 104) u108 108),Z1106,Z1106⟩,(R Z2567 u34 34),Z3577⟩,⟨⟨Z508,(R (R Z6582 u99 99) u111 111),Z508,Z508⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7403 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2863,(R Z4787 u8 8)⟩,⟨⟨Z708,Z6835,Z708,Z708⟩,⟨Z1506,(R (R Z7548 u44 44) u108 108),Z1506,Z1506⟩,Z3074,Z5017⟩,⟨⟨Z908,(R Z7005 u99 99),Z908,Z908⟩,⟨(R u38 (R u37 Z1909 37) 38),(R (R (R Z7713 u44 44) u108 108) u111 111),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,Z3305,Z5507⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6086,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1132,(R Z7290 u119 119),Z1132,Z1132⟩,Z2619,Z3708⟩,⟨⟨Z570,Z6748,Z570,Z570⟩,⟨Z1358,(R Z7432 u119 119),Z1358,Z1358⟩,Z2896,(R Z4852 u8 8)⟩,⟨⟨Z727,(R (R Z6868 u44 44) u108 108),Z727,Z727⟩,⟨Z1548,(R Z7599 u99 99),Z1548,Z1548⟩,Z3174,Z5183⟩,⟨⟨(R u91 Z980 91),(R (R Z7021 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2150,(R (R (R Z7776 u44 44) u99 99) u108 108),Z2150,Z2150⟩,Z3355,Z5648⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17728 ok17728)
