import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s36484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023743041) (lf 7674638258362913259556) (lf 57349)) (node (lf 88255274378863047984037892) (lf 8855301930079440338968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401697964) (lf 8264979110216524578862) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1876069) (lf 135805658841196) (lf 1876069) (lf 1876069))) (node (node (lf 1450145) (lf 3195163) (lf 8117504237917893689392) (lf 1450145)) (node (lf 96218878664867) (lf 8412526031313100505116) (lf 96218878664867) (lf 96218878664867)) (node (lf 12101532530700077023240) (lf 8855392024062220468288) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835670185) (lf 9445732839631948070920) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10805780617) (lf 3490121) (lf 9445804936808404729936) (lf 10805780617)) (node (lf 11216124835161333678120) (lf 7379535385880762466334) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16443482325) (lf 806229005224329230) (lf 16443482325) (lf 16443482325)) (node (lf 132506789224625) (lf 8781370836397368541204) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 52228882882575) (lf 3539325) (lf 52228882882575) (lf 52228882882575)) (node (lf 3825541145) (lf 8855301938875533361192) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 1153019921904435236) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249018089) (lf 846761399589240858) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 4764803079) (lf 141304359002305) (lf 8781587017975575740452) (lf 4764803079)) (node (lf 1368103) (lf 9150666008041444212760) (lf 1368103) (lf 1368103)) (node (lf 12819325103) (lf 8486529190285791756334) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118569510) (lf 666607518889443336) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7748434236364146507923) (lf 3195173) (lf 1153018270220910640) (lf 7748434236364146507923)) (node (lf 33538393350181) (lf 9298023790048298139676) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012041) (lf 9372081002112122585152) (lf 15638012041) (lf 15638012041)) (node (lf 1648386740367253606) (lf 6936714440123032567822) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 120409073901723) (lf 3473751) (lf 120409073901723) (lf 120409073901723)) (node (lf 417827) (lf 8486529181489698734110) (lf 417827) (lf 417827)) (node (lf 122609976631495) (lf 1071955127135223822) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007219) (lf 8560136008302017871892) (lf 2007219) (lf 2007219))) (node (node (lf 8191210140627843104910) (lf 9150287705672744402968) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 94905178124558541550665770) (lf 9298167911833444024360) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025195679) (lf 1044933531652653104) (lf 123710025195679) (lf 123710025195679)) (node (lf 16846119099) (lf 999883786920116250) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9740205152082650513412) (lf 3162371) (lf 7674692304856976687146) (lf 9740205152082650513412)) (node (lf 1384489) (lf 8486213928416270598172) (lf 1384489) (lf 1384489)) (node (lf 141300197728441) (lf 8265006135112823734324) (lf 141300197728441) (lf 141300197728441)) (node (lf 57731273498697) (lf 8117306057544056471560) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516339626131) (lf 3178801) (lf 999902478617788476) (lf 99516339626131)) (node (lf 26941189349391) (lf 9150666010240467468316) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893165199) (lf 8855473106447699329120) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762097385646) (lf 9445579720543152078862) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 51131384602653) (lf 3457383) (lf 51131384602653) (lf 51131384602653)) (node (lf 101716973625493) (lf 9297933724652820332584) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711852185) (lf 846761400327438362) (lf 16711852185) (lf 16711852185)) (node (lf 8389566549) (lf 8781641052375011262484) (lf 8389566549) (lf 8389566549))) (node (node (lf 10625756967207516209176) (lf 9150341748868272947224) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222026781) (lf 6862999537914772619308) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051105) (lf 990900781685899334) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224522429) (lf 6936768493214165762080) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 148437157003279) (lf 3162383) (lf 9445723851124390985770) (lf 148437157003279)) (node (lf 128104447385737) (lf 9297915703657241051164) (lf 128104447385737) (lf 128104447385737)) (node (lf 56630687899719) (lf 8412670162993851039802) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751488355205487591464) (lf 9445579717244617195528) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10671546515) (lf 3359035) (lf 1071965570348187718) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 6862963501421172195358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1112467182413004808) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186193) (lf 9445723835731228196878) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14832378013) (lf 3457393) (lf 14832378013) (lf 14832378013)) (node (lf 1564851) (lf 8486313014205142695976) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 990890335050367008) (lf 14967070875) (lf 14967070875)) (node (lf 991351) (lf 738675008532152346) (lf 991351) (lf 991351))) (node (node (lf 1335331) (lf 7896017195049270280216) (lf 1335331) (lf 1335331)) (node (lf 106115557187757) (lf 8855401020266358947884) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345490641) (lf 1153057308252569680) (lf 141302345490641) (lf 141302345490641)) (node (lf 140204578824415) (lf 8781587015776552484896) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 286727) (lf 70926889590849) (lf 7674692301558441803812) (lf 286727)) (node (lf 125905424130211) (lf 8412679151501408124952) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592315) (lf 7379562416274619760686) (lf 4362592315) (lf 4362592315)) (node (lf 15638241507) (lf 6272532570977943535624) (lf 15638241507) (lf 15638241507))) (node (node (lf 14027202721) (lf 3326235) (lf 8781587024572645507120) (lf 14027202721)) (node (lf 837765199746654370) (lf 7084387479601361141788) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15638012103) (lf 8855446067257749012544) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052578913616040) (lf 7305577264003856629774) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1269787) (lf 3260753) (lf 1044956067077619804) (lf 1269787)) (node (lf 12953460911) (lf 8486340030305348829214) (lf 12953460911) (lf 12953460911)) (node (lf 16443482325) (lf 806241099852414990) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011731607728) (lf 8781388850795878055956) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 105014166282395) (lf 3277185) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416622745) (lf 8265042157312772997160) (lf 12416622745) (lf 12416622745)) (node (lf 1008927827197329564) (lf 1112503468578963498) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056315) (lf 891797395863027738) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 141304224751841) (lf 990882085223497764) (lf 11208302727)) (node (lf 3154436131) (lf 9372062965723380514840) (lf 3154436131) (lf 3154436131)) (node (lf 17114325167) (lf 9372026949020989390894) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 7305604282303086018568) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801122323) (lf 3326245) (lf 891816087560699964) (lf 46732801122323)) (node (lf 11068532865973856059428) (lf 8486466129995403804700) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1925327) (lf 9150611991234194735176) (lf 1925327) (lf 1925327)) (node (lf 132507192090855) (lf 7674611224670521081870) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 981886983952629915) (lf 3162463) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466531) (lf 9298194927933650157598) (lf 1466531) (lf 1466531)) (node (lf 16711868629) (lf 806237801720135700) (lf 16711868629) (lf 16711868629)) (node (lf 2056419) (lf 7674737328758622568468) (lf 2056419) (lf 2056419))) (node (node (lf 18144022470681) (lf 6862900447727854010392) (lf 18144022470681) (lf 18144022470681)) (node (lf 138001394393259) (lf 9150611973642008690728) (lf 138001394393259) (lf 138001394393259)) (node (lf 140202699612319) (lf 936852081955274803) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889492541) (lf 1071941381092376602) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 10268778631) (lf 3260675) (lf 9445579735936314867754) (lf 10268778631)) (node (lf 57727112224777) (lf 9371657643955939688476) (lf 57727112224777) (lf 57727112224777)) (node (lf 7121298999747529801888) (lf 8855446060660679245876) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129454243881) (lf 765686710691774472) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 117110136348821) (lf 3309873) (lf 1153024867290677308) (lf 117110136348821)) (node (lf 25841409253391) (lf 6641584558137745408030) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 9372026976508780085344) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084202605) (lf 8781541969884674048014) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 88521223397525) (lf 3342697) (lf 88521223397525) (lf 88521223397525)) (node (lf 9002857885867424759972) (lf 7084333443002902364200) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867253227720) (lf 999897533902471194) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 7852433461) (lf 1071938082557493268) (lf 7852433461) (lf 7852433461))) (node (node (lf 106113677910169) (lf 7084324427007554584600) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860085) (lf 8855247897879028072492) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313297) (lf 135802974470214) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153060609606779068) (lf 7674692299359418548256) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 11745353871) (lf 3293455) (lf 1071950177185398826) (lf 11745353871)) (node (lf 8560081976655523119240) (lf 6641611578635998052380) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1468229559387742214) (lf 9298167921729048674362) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 128108608659657) (lf 8117504215927661133832) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14429642887) (lf 3195197) (lf 990906274479308880) (lf 14429642887)) (node (lf 1450033) (lf 8855211861385427648542) (lf 1450033) (lf 1450033)) (node (lf 1531287651155091538) (lf 806241099449761800) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 70926084153393) (lf 1152999578523238414) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 121508719730837) (lf 3408249) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564823) (lf 9371756729744811786280) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 135800424333344) (lf 1810525) (lf 1810525)) (node (lf 2040055) (lf 7674611231267590848538) (lf 2040055) (lf 2040055))) (node (node (lf 11208532131) (lf 9150395792063801491480) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 9298167914032467279916) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345474209) (lf 135804450865244) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881521099733975230) (lf 990879886200242208) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335431) (lf 70926621089889) (lf 9445579732637779984420) (lf 1335431)) (node (lf 99517413531813) (lf 9298167903037351002136) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 8265042160611307880494) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 8117206978352254140424) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1812127763) (lf 3440927) (lf 990888682293264432) (lf 1812127763)) (node (lf 1053944579064422562) (lf 8412553052910864777244) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15638012103) (lf 8855473088855513284672) (lf 15638012103) (lf 15638012103)) (node (lf 15772442795) (lf 7305604285601620901902) (lf 15772442795) (lf 15772442795))) (node (node (lf 1270031589472165906) (lf 3391829) (lf 1044957166589247582) (lf 1270031589472165906)) (node (lf 12953460909) (lf 8855301933377975222302) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 936847138313863182) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007715) (lf 765693307761541140) (lf 1007715) (lf 1007715))) (node (node (lf 105014032031887) (lf 6641530511643681980440) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711688377) (lf 9150485872852442087464) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 135801095421994) (lf 1826911) (lf 1826911)) (node (lf 17114833147) (lf 936833392136814618) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355835527) (lf 141304224555201) (lf 8781650068370359042084) (lf 13355835527)) (node (lf 11342766215) (lf 6420178592157042720796) (lf 11342766215) (lf 11342766215)) (node (lf 35738221944865) (lf 7896044232040197341236) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076870068535266394310) (lf 693629116653715464) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 46732801155093) (lf 3195179) (lf 8560226102284798001212) (lf 46732801155093)) (node (lf 11611234469) (lf 9150593952646429409308) (lf 11611234469) (lf 11611234469)) (node (lf 893009) (lf 9298239987019668127816) (lf 893009) (lf 893009)) (node (lf 140203907735759) (lf 7305703364793423233038) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 18143888236565) (lf 3375457) (lf 18143888236565) (lf 18143888236565)) (node (lf 31339638464533) (lf 6641602578033813061672) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711868617) (lf 1112510064172433428) (lf 16711868617) (lf 16711868617)) (node (lf 1859763) (lf 8191291198819703324692) (lf 1859763) (lf 1859763))) (node (node (lf 35736342732825) (lf 9150296712871999160344) (lf 35736342732825) (lf 35736342732825)) (node (lf 7010609527555859234970) (lf 9298239969427482083368) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8265145767599913156766) (lf 1044938479656304700) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 68726792364093) (lf 7674584212968361459744) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13490266249) (lf 3547567) (lf 8191291210914331230250) (lf 13490266249)) (node (lf 89464347826477860678582308) (lf 7084306414808068325404) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602263833815416992) (lf 9150620987438333214772) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500738633) (lf 8117360100739585015816) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 954862087519248530) (lf 3506485) (lf 8560226107782356140102) (lf 954862087519248530)) (node (lf 131403519221931) (lf 8264898036627138740254) (lf 131403519221931) (lf 131403519221931)) (node (lf 16174948559) (lf 9150621013826612281444) (lf 16174948559) (lf 16174948559)) (node (lf 62129856913489) (lf 8560226076996030562318) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 103914386186389) (lf 3309933) (lf 103914386186389) (lf 103914386186389)) (node (lf 466967) (lf 8486285992607378423848) (lf 466967) (lf 466967)) (node (lf 1117015867253129368) (lf 1112519960179884058) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114357) (lf 7674566195271317061658) (lf 16712114357) (lf 16712114357))) (node (node (lf 106113677893785) (lf 6862972505321892069400) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977629) (lf 8265006130714777223212) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450695200) (lf 1112511167710609488) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023726687) (lf 9445579730438756728864) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1171593) (lf 3227925) (lf 8117414165925346115632) (lf 1171593)) (node (lf 32438747504683) (lf 8264925057125391384604) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035941177416278150) (lf 9150620990736868098106) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835915945) (lf 8781587002582412951560) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10330428900450345598996) (lf 3440961) (lf 999913473734066256) (lf 10330428900450345598996)) (node (lf 62125695688745) (lf 8855220868584682405918) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531287651155091476) (lf 990890333439754248) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 141303419363561) (lf 693635713723482132) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 18144022454295) (lf 3506553) (lf 18144022454295) (lf 18144022454295)) (node (lf 2023575) (lf 8412553059507934543912) (lf 2023575) (lf 2023575)) (node (lf 68725987057693) (lf 846775147242684452) (lf 68725987057693) (lf 68725987057693)) (node (lf 2039929) (lf 6936768489915630878746) (lf 2039929) (lf 2039929))) (node (node (lf 15235113123) (lf 7822257240352062128152) (lf 15235113123) (lf 15235113123)) (node (lf 106115557138589) (lf 9298239971626505338924) (lf 106115557138589) (lf 106115557138589)) (node (lf 9445746397716005126304) (lf 135804585082974) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70927023841401) (lf 9445732852826087604256) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 2483101701) (lf 116061638510497148659695680) (lf 8117504231320823922724) (lf 2483101701)) (node (lf 810742502202319010) (lf 9150611964845915668504) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12953575611) (lf 8855446057362144362542) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 7305577260705321746440) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3244321) (lf 999895881548021808) (lf 14161191059)) (node (lf 59926672416811) (lf 9297996768450533867548) (lf 59926672416811) (lf 59926672416811)) (node (lf 15638077641) (lf 9298239982621621616704) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 7305631307199385174030) (lf 1957999) (lf 1957999))) (node (node (lf 87421711769747) (lf 3539285) (lf 9445804944504986124382) (lf 87421711769747)) (node (lf 16174686377) (lf 8486511167091189219358) (lf 16174686377) (lf 16174686377)) (node (lf 14430134471) (lf 999897533097164814) (lf 14430134471) (lf 14430134471)) (node (lf 2023669) (lf 8117360107336654782484) (lf 2023669) (lf 2023669))) (node (node (lf 122608365592719) (lf 7822122132363240767512) (lf 122608365592719) (lf 122608365592719)) (node (lf 1531963) (lf 8855401018067335692328) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 936847140595564592) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816747) (lf 8560280126788628873242) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1122313) (lf 9482770506747171569856) (lf 6936768498711723900970) (lf 1122313)) (node (lf 11745419399) (lf 7822131141761518780444) (lf 11745419399) (lf 11745419399)) (node (lf 70922862469153) (lf 8855274923874838855732) (lf 70922862469153) (lf 70922862469153)) (node (lf 9076870067985174806694) (lf 7674566185375712411656) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980840616371656237074) (lf 3375405) (lf 8560280145480326545468) (lf 83418980840616371656237074)) (node (lf 12684992677) (lf 9298185919634883772444) (lf 12684992677) (lf 12684992677)) (node (lf 16040730831) (lf 9372081006510169096264) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762366017742) (lf 7674692289463813898254) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 51129237069845) (lf 3391845) (lf 51129237069845) (lf 51129237069845)) (node (lf 93091568025198314593337364) (lf 8264916056523206393896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950549) (lf 806234503587856410) (lf 16711950549) (lf 16711950549)) (node (lf 8389599349) (lf 9445669795834234535956) (lf 8389599349) (lf 8389599349))) (node (node (lf 10625612834976808796184) (lf 6862945483724127797272) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9224227823600260169882) (lf 9372080988917983051816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9371950412022486253726) (lf 1153024870713393212) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768189) (lf 7305676353091263610912) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1171471) (lf 3227913) (lf 9445669807928862441514) (lf 1171471)) (node (lf 128104984289447) (lf 8412471988117571960860) (lf 128104984289447) (lf 128104984289447)) (node (lf 1867976) (lf 9298023806540972556346) (lf 1867976) (lf 1867976)) (node (lf 66528037642281) (lf 7674692286165279014920) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5838725143) (lf 3424567) (lf 990900776921169990) (lf 5838725143)) (node (lf 131404458746027) (lf 9150341752166807830558) (lf 131404458746027) (lf 131404458746027)) (node (lf 5839167571) (lf 9372063014101892137072) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 8191345238716696985614) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 121508719730843) (lf 3244399) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564857) (lf 6862999535715749363752) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 846775146974248992) (lf 16846135515) (lf 16846135515)) (node (lf 16443547861) (lf 6493992588950267789338) (lf 16443547861) (lf 16443547861))) (node (node (lf 12953329817) (lf 9297942723055982067736) (lf 12953329817) (lf 12953329817)) (node (lf 68723570810925) (lf 8486403088396713525292) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025212065) (lf 135803645558864) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358985951) (lf 8117504229121800667168) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 14026924169) (lf 3408153) (lf 9445579739234849751088) (lf 14026924169)) (node (lf 1342097980676988962) (lf 6862999529118679597084) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 57729796874311) (lf 8265042170506912530496) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899561) (lf 990866692060708872) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893321) (lf 3211591) (lf 8781695128555888640080) (lf 10268893321)) (node (lf 62126769446953) (lf 8412526032412612132894) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832804051) (lf 135798813720584) (lf 14832804051) (lf 14832804051)) (node (lf 141303419363505) (lf 7305631310497920057364) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 52229017165839) (lf 3375485) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825639465) (lf 9297996775047603634216) (lf 3825639465) (lf 3825639465)) (node (lf 123709890978005) (lf 1112510065246175268) (lf 123709890978005) (lf 123709890978005)) (node (lf 13872496543863466164280) (lf 792718204060696602) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29140078370853) (lf 8486340027006813945880) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472861) (lf 6862999539014284247086) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369789603) (lf 135805256171624) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808625) (lf 7674611236765148987428) (lf 70927023808625) (lf 70927023808625)))))) (node (node (node (node (node (lf 155653) (lf 70927023611969) (lf 8117360116132747804708) (lf 155653)) (node (lf 88255274414891845003001860) (lf 8855337958876459368472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9298023808194401697948) (lf 8412553062806469427246) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930430971941) (lf 140749501890668) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1712289) (lf 3244315) (lf 8191291214212866113584) (lf 1712289)) (node (lf 102816082665643) (lf 8486313007608072929308) (lf 102816082665643) (lf 102816082665643)) (node (lf 1477237857281687560) (lf 8855401031261475225664) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 9150666052579048063176) (lf 1044909887589253128) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12416458905) (lf 3178833) (lf 999920070803832924) (lf 12416458905)) (node (lf 11216124835161333661736) (lf 7822257243650597011486) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832803989) (lf 806232303759261710) (lf 14832803989) (lf 14832803989)) (node (lf 1153054011731804368) (lf 7674584206371291693076) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 86441664369572614550798358) (lf 3359103) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120639513) (lf 9150449844055423057960) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218653) (lf 806241101731463210) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018041) (lf 8781496940485470027802) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 4764852231) (lf 141304358969537) (lf 9445669804630327558180) (lf 4764852231)) (node (lf 2751782947) (lf 9298239960631389061144) (lf 2751782947) (lf 2751782947)) (node (lf 12819325087) (lf 8855473078959908634670) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563297027211302) (lf 8781316786604770230280) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1220629) (lf 3227941) (lf 7674737350748855124028) (lf 1220629)) (node (lf 59926672416805) (lf 8486403079600620503068) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638077641) (lf 8855446071655795523656) (lf 15638077641) (lf 15638077641)) (node (lf 1648379043718676526) (lf 7674584203072756809742) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 120409073868947) (lf 3490135) (lf 120409073868947) (lf 120409073868947)) (node (lf 417811) (lf 9150611968144450551838) (lf 417811) (lf 417811)) (node (lf 9076798001593970114710) (lf 1153019920428040206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 846758101054357524) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627843072142) (lf 9297861658262689251352) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 94905178124558541550665754) (lf 9371954888128416448552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862863) (lf 98418102730800) (lf 140202833862863) (lf 140202833862863)) (node (lf 9372081034554964132026) (lf 8781650062872800903194) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 79791760605869319544422404) (lf 3195139) (lf 8117414162626811232298) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 8855148809891132719132) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728433) (lf 8855301945472603127860) (lf 141300197728433) (lf 141300197728433)) (node (lf 57731273498665) (lf 738665112927502344) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117108525670547) (lf 3211569) (lf 1044938474891575356) (lf 117108525670547)) (node (lf 61026184060971) (lf 9298239962830412316700) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040845519) (lf 9150621011627589025888) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 7674737325460087685134) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51131384569877) (lf 3539303) (lf 51131384569877) (lf 51131384569877)) (node (lf 103915996881045) (lf 9371720700947792756776) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950537) (lf 936847139119169562) (lf 16711950537) (lf 16711950537)) (node (lf 8389566517) (lf 9445723839029763080212) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805829789) (lf 6420241640352802766872) (lf 10805829789) (lf 10805829789)) (node (lf 68723839311931) (lf 7084360466799689891884) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329681) (lf 108858899480627) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664395965) (lf 7674638256163890004000) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1215997190170861574) (lf 3211535) (lf 999892583013138474) (lf 1215997190170861574)) (node (lf 128105521225897) (lf 9371702679952213475356) (lf 128105521225897) (lf 128105521225897)) (node (lf 56630687883271) (lf 8486457139288823463994) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807751488355205353373736) (lf 7674737322161552801800) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14429642899) (lf 3391803) (lf 1153030364848816198) (lf 14429642899)) (node (lf 8781442908838841073806) (lf 7084324430306089467934) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 806232303356608520) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186161) (lf 999877189850349582) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 121508719763613) (lf 3482023) (lf 121508719763613) (lf 121508719763613)) (node (lf 1466535) (lf 8855247895680004816936) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 1112510064977739808) (lf 14698569883) (lf 14698569883)) (node (lf 1040503) (lf 8781388854094412939290) (lf 1040503) (lf 1040503))) (node (node (lf 2617548835) (lf 8264952076524132401176) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187741) (lf 9371909854331165917228) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101305041) (lf 999920075568562268) (lf 15101305041) (lf 15101305041)) (node (lf 140203773386943) (lf 9445669802431304302624) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286739) (lf 70926889525345) (lf 8117414159328276348964) (lf 286739)) (node (lf 99517413499043) (lf 8412724187497681911832) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592303) (lf 8265006131814288850990) (lf 4362592303) (lf 4362592303)) (node (lf 128108474425509) (lf 6493893499862860808200) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 936845490254889096) (lf 3490077) (lf 9445669811227397324848) (lf 936845490254889096)) (node (lf 1053937981860438178) (lf 7379535384781250838556) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 13490512009) (lf 9150593972437638709312) (lf 13490512009) (lf 13490512009)) (node (lf 16040943843) (lf 7674512145478718750734) (lf 16040943843) (lf 16040943843))) (node (node (lf 32437673631771) (lf 3293521) (lf 8781695135152958406748) (lf 32437673631771)) (node (lf 16174686383) (lf 9150422816960100646942) (lf 16174686383) (lf 16174686383)) (node (lf 14832803989) (lf 846775145766289422) (lf 14832803989) (lf 14832803989)) (node (lf 1153054011328954544) (lf 6494019607249497178132) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 122606352326811) (lf 5829873772398985314328) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622837) (lf 8412616109902717845544) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232520860) (lf 990890335721455658) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8523849851) (lf 8117504225823265783834) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355786375) (lf 141304224751809) (lf 8781641061171104284708) (lf 13355786375)) (node (lf 6912598055) (lf 9372080980121890029592) (lf 6912598055) (lf 6912598055)) (node (lf 17114325151) (lf 7084387492795500675124) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 7674539163777948139528) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 29139004497941) (lf 3375401) (lf 9445624781828193304636) (lf 29139004497941)) (node (lf 97318390292645) (lf 9371909845535072895004) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925339) (lf 8855473093253559795784) (lf 1925339) (lf 1925339)) (node (lf 140203907735787) (lf 8117333082440355627022) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 981886983818403986) (lf 3277151) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466515) (lf 9150666011339979096094) (lf 1466515) (lf 1466515)) (node (lf 14430150809) (lf 936847138716516372) (lf 14430150809) (lf 14430150809)) (node (lf 2056403) (lf 8117459186528457113620) (lf 2056403) (lf 2056403))) (node (node (lf 53328528793629) (lf 7084261376612771282968) (lf 53328528793629) (lf 53328528793629)) (node (lf 138001394393243) (lf 8855473075661373751336) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 936852088599216188) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889361469) (lf 1153006175593005082) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 11342520455) (lf 3293443) (lf 7674737340853250474026) (lf 11342520455)) (node (lf 57728186064937) (lf 6420223628153316507676) (lf 57728186064937) (lf 57728186064937)) (node (lf 9445602264933595545776) (lf 9150593965840568942644) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500755017) (lf 6936768480020026228744) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 810733705035423890) (lf 3375413) (lf 9445804925813288452156) (lf 810733705035423890)) (node (lf 61026049810447) (lf 6862945487022662680606) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712209) (lf 9298276029010826690656) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 9445624756539425865742) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10805813403) (lf 3178861) (lf 10805813403) (lf 10805813403)) (node (lf 9002857885867424759956) (lf 7379481348182792060968) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008923978503880856) (lf 98416626335770) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980582645) (lf 1153002877058121748) (lf 16980582645) (lf 16980582645))) (node (node (lf 12953329823) (lf 8264916047727113371672) (lf 12953329823) (lf 12953329823)) (node (lf 68723570860077) (lf 9297969755648862617644) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555735073) (lf 990906279244038224) (lf 53332555735073) (lf 53332555735073)) (node (lf 1139548161054572732) (lf 8117414157129253093408) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13892837519) (lf 3326223) (lf 1153014971686027306) (lf 13892837519)) (node (lf 8560118009301034123400) (lf 6862972507520915324956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127008023060679) (lf 8486529196882861523002) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659625) (lf 8191291192222633558024) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1253401) (lf 3309885) (lf 8781641085360360095824) (lf 1253401)) (node (lf 26941189365801) (lf 9297933719155262193694) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531274456545771540) (lf 846775145363636232) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 62129454063665) (lf 6051225691885624573972) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832607389) (lf 3424633) (lf 14832607389) (lf 14832607389)) (node (lf 2023615) (lf 7084387486198430908456) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 1153019921635999776) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089207) (lf 8117333089037425393690) (lf 2089207) (lf 2089207))) (node (node (lf 11476967587) (lf 9297969744653746339864) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021037) (lf 9371954890327439704108) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821457) (lf 1071977669606621276) (lf 17248821457) (lf 17248821457)) (node (lf 9445881518900173848766) (lf 8781641058972081029152) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1335443) (lf 70926621089857) (lf 7674737337554715590692) (lf 1335443)) (node (lf 125905692598437) (lf 9371954879332323426328) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228243487) (lf 8855337970971087274030) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 8559928836122088685576) (lf 15638241445) (lf 15638241445))) (node (node (lf 5570256915) (lf 3490079) (lf 8781641067768174051376) (lf 5570256915)) (node (lf 1417261) (lf 8486340029205837201436) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 9150620994035402981440) (lf 13490512009) (lf 13490512009)) (node (lf 16846250155) (lf 7674539167076483022862) (lf 16846250155) (lf 16846250155))) (node (node (lf 1270046982769180699) (lf 3424597) (lf 8781695136252470034526) (lf 1270046982769180699)) (node (lf 16174686381) (lf 8855337962174994251806) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856248672278) (lf 1112503466699915278) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007699) (lf 8781415872393642328084) (lf 1007699) (lf 1007699))) (node (node (lf 122606218076303) (lf 6862891440528599253016) (lf 122606218076303) (lf 122606218076303)) (node (lf 12416524441) (lf 8265096200508301541416) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701911) (lf 1071955129014272042) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599019) (lf 8781587012478017601562) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355901063) (lf 141303956250817) (lf 1044925280752042020) (lf 13355901063)) (node (lf 15503532199) (lf 6641539521041959993372) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567473) (lf 8264979113515059462196) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870068535266394278) (lf 9445426594857286320136) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 46732801187861) (lf 3244331) (lf 936852083834486844) (lf 46732801187861)) (node (lf 12684992683) (lf 9298167905236374257692) (lf 12684992683) (lf 12684992683)) (node (lf 893021) (lf 9372026963314640552008) (lf 893021) (lf 893021)) (node (lf 140203907735727) (lf 7674638246268285353998) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 33537319477275) (lf 3440993) (lf 33537319477275) (lf 33537319477275)) (node (lf 33538661720085) (lf 6862963506918730334248) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430052505) (lf 98416223682580) (lf 14430052505) (lf 14430052505)) (node (lf 1728691) (lf 8560226080294565445652) (lf 1728691) (lf 1728691))) (node (node (lf 53328528777241) (lf 9297870665461944008728) (lf 53328528777241) (lf 53328528777241)) (node (lf 9224227824150620029098) (lf 9372026945722454507560) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9371954918371161194654) (lf 103366106382396) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658419772) (lf 8117306070738196004896) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 900812294652502150) (lf 3383707) (lf 8560226092389193351210) (lf 900812294652502150)) (node (lf 89464347826474012186542088) (lf 7379454319987958022172) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15369674953) (lf 9298239976024551850036) (lf 15369674953) (lf 15369674953)) (node (lf 66527500738601) (lf 8191147077034557440008) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 954862087519273109) (lf 3522869) (lf 936857581392625734) (lf 954862087519273109)) (node (lf 96218744414351) (lf 8412471989217083588638) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948553) (lf 9150666050922397696102) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913457) (lf 936826795067047950) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 121506572230805) (lf 3342701) (lf 121506572230805) (lf 121506572230805)) (node (lf 319511) (lf 8855220874082240544808) (lf 319511) (lf 319511)) (node (lf 1117015867118911640) (lf 806234503990509600) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980549861) (lf 8117288053041151606810) (lf 16980549861) (lf 16980549861))) (node (node (lf 12953329821) (lf 7084333434206809341976) (lf 12953329821) (lf 12953329821)) (node (lf 68723839311925) (lf 8486367059599694495788) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976316379168) (lf 1044949474772582480) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 115457138711704186634747966) (lf 7674737335355692335136) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1319055) (lf 3277077) (lf 8560136023695180660784) (lf 1319055)) (node (lf 32438613270563) (lf 8486285986010308657180) (lf 32438613270563) (lf 32438613270563)) (node (lf 1035945575462789254) (lf 9298194943326812946490) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136905372803301) (lf 9445669789237164769288) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10330428896601853558792) (lf 3506497) (lf 8781650092559614853200) (lf 10330428896601853558792)) (node (lf 35737416605737) (lf 6862999530218191224862) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804051) (lf 1044933528968298504) (lf 14832804051) (lf 14832804051)) (node (lf 132507192074449) (lf 8781343814799604269076) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18144022454287) (lf 3539321) (lf 18144022454287) (lf 18144022454287)) (node (lf 9076653869361316282518) (lf 8486340035802906968104) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718556701) (lf 936847139790258212) (lf 68725718556701) (lf 68725718556701)) (node (lf 13872528070710259515496) (lf 7305703371390492999706) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1351717) (lf 7896044216647034552344) (lf 1351717) (lf 1351717)) (node (lf 139101174472885) (lf 9372026947921477763116) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 1071978769118249054) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841393) (lf 1044923081728786464) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 2483200005) (lf 141304359002361) (lf 8191291207615796346916) (lf 2483200005)) (node (lf 1026915284316102818) (lf 9298185917435860516888) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953575599) (lf 9150593962542034059310) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616135) (lf 7674512142180183867400) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403111059) (lf 3277089) (lf 1044931877821808688) (lf 10403111059)) (node (lf 33538124898341) (lf 7822284264148849655836) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027399305) (lf 9372026958916594040896) (lf 14027399305) (lf 14027399305)) (node (lf 69826572574823) (lf 7674566188674247294990) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 102815008792731) (lf 3359063) (lf 1071984262045859944) (lf 102815008792731)) (node (lf 16174817457) (lf 8855446048566051340318) (lf 16174817457) (lf 16174817457)) (node (lf 14967038151) (lf 1044933529370951694) (lf 14967038151) (lf 14967038151)) (node (lf 2056437) (lf 792714905525813268) (lf 2056437) (lf 2056437))) (node (node (lf 7010483411371519295630) (lf 7895909108658213191704) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064422427) (lf 8486511172588747358248) (lf 33539064422427) (lf 33539064422427)) (node (lf 1576312652513853470) (lf 1112503468981616688) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 17114816731) (lf 990876587665358874) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 40134926082057) (lf 9482770506746634698944) (lf 7674638261661448142890) (lf 40134926082057)) (node (lf 15503581351) (lf 7895918118056491204636) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241696) (lf 9150422829054728552500) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 8117288043145546956808) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840614172431630340) (lf 3440943) (lf 990895279363031100) (lf 83418980840614172431630340)) (node (lf 846773498580123812) (lf 8855473069064303984668) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448463) (lf 9372026969911710318676) (lf 14027448463) (lf 14027448463)) (node (lf 9372026984762366017710) (lf 8117414147233648443406) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51131384569883) (lf 3359079) (lf 51131384569883) (lf 51131384569883)) (node (lf 93091568007182266614972436) (lf 8412490009113151242280) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101239449) (lf 806237802122788890) (lf 15101239449) (lf 15101239449)) (node (lf 8121131109) (lf 8191345242015231868948) (lf 8121131109) (lf 8121131109))) (node (node (lf 10625756950164884652056) (lf 8264898033328603856920) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1548349) (lf 7084333445201925619756) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1153057306910392380) (lf 1843297) (lf 1843297)) (node (lf 139105067049149) (lf 7674611234566125731872) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1215997190170861574) (lf 3260681) (lf 8191345254109859774506) (lf 1215997190170861574)) (node (lf 97318121808009) (lf 8486258964412544385052) (lf 97318121808009) (lf 97318121808009)) (node (lf 15302557896) (lf 8412616119798322495546) (lf 15302557896) (lf 15302557896)) (node (lf 62129453998121) (lf 8117414143935113560072) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10268893331) (lf 3473719) (lf 8781641079862801956934) (lf 10268893331)) (node (lf 131403384971407) (lf 9297915704756752678942) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430150867) (lf 9372081028500401651824) (lf 14430150867) (lf 14430150867)) (node (lf 70926084186217) (lf 8560280120191559106574) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10805813397) (lf 3285391) (lf 10805813397) (lf 10805813397)) (node (lf 1515687) (lf 7084360464600666636328) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 891811143248035872) (lf 14832853147) (lf 14832853147)) (node (lf 16443547829) (lf 7305649328194964455450) (lf 16443547829) (lf 16443547829))) (node (node (lf 15100813465) (lf 9371729699350954491928) (lf 15100813465) (lf 15100813465)) (node (lf 68723570810909) (lf 8855337969871575646252) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321425) (lf 1071971072536854608) (lf 15101321425) (lf 15101321425)) (node (lf 141304358985919) (lf 8191291205416773091360) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1319049) (lf 3424537) (lf 7674737344151785357360) (lf 1319049)) (node (lf 1342104577880981547) (lf 7084360458003596869660) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 44535120453641) (lf 8855337980866691924032) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803273) (lf 8781641045777941495816) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10805780629) (lf 3227975) (lf 9445777915210640457808) (lf 10805780629)) (node (lf 11215908654132681343016) (lf 8486313008707584557086) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510330785941) (lf 1071955126732570632) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507191877809) (lf 7674566191972782178324) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 17044242358287) (lf 3391869) (lf 17044242358287) (lf 17044242358287)) (node (lf 3825639449) (lf 9371783751342576058408) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766869) (lf 98417297424420) (lf 139103053766869) (lf 139103053766869)) (node (lf 13872528070710259417144) (lf 7674692296060883664922) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 55528894308389) (lf 9150422813661565763608) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 7084360467899201519662) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772475619) (lf 1071984266676387944) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808609) (lf 8117333094534983532580) (lf 70927023808609) (lf 70927023808609)))))) (node (node (node (node (node (lf 286725) (lf 70926889590897) (lf 8191147092427720228900) (lf 286725)) (node (lf 88255274414894044026257412) (lf 7896161310237346398232) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401632412) (lf 8486340039101441851438) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604257418583777378) (lf 1153052358504087662) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 1712305) (lf 3277083) (lf 8560226095687728234544) (lf 1712305)) (node (lf 102815948431523) (lf 9150395794262824747036) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027399367) (lf 9150548936441364922432) (lf 14027399367) (lf 14027399367)) (node (lf 9150634525732254580904) (lf 1071931485487726600) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12416393353) (lf 3211601) (lf 8781650099156684619868) (lf 12416393353)) (node (lf 11879702701) (lf 8264979101420431556638) (lf 11879702701) (lf 11879702701)) (node (lf 2007253) (lf 806234502782550030) (lf 2007253) (lf 2007253)) (node (lf 1153054011731804336) (lf 8117306064141126238228) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 86441664369572614550765582) (lf 3383707) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953526453) (lf 9298023796645367906344) (lf 12953526453) (lf 12953526453)) (node (lf 139103053717661) (lf 846775147645337642) (lf 139103053717661) (lf 139103053717661)) (node (lf 16712016057) (lf 7674737332057157451802) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 9597689991) (lf 141304358904001) (lf 8191345250811324891172) (lf 9597689991)) (node (lf 3154452519) (lf 9372026936926361485336) (lf 3154452519) (lf 3154452519)) (node (lf 17114325179) (lf 9150620984139798331438) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777123) (lf 6493947543058389352456) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 29138736029715) (lf 3260709) (lf 8117459208518689669180) (lf 29138736029715)) (node (lf 59927477755949) (lf 9150485866255372320796) (lf 59927477755949) (lf 59927477755949)) (node (lf 15638012041) (lf 9298167929425630068808) (lf 15638012041) (lf 15638012041)) (node (lf 1648386740367253550) (lf 8117306060842591354894) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 837756402579759250) (lf 3539287) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482931) (lf 8855473070163815612446) (lf 1482931) (lf 1482931)) (node (lf 15101255893) (lf 806232304161914900) (lf 15101255893) (lf 15101255893)) (node (lf 2023651) (lf 8781496937186935144468) (lf 2023651) (lf 2023651))) (node (node (lf 8191210140077751713934) (lf 6198817661073102192664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105016045559979) (lf 8486529186987256873000) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202833862815) (lf 135801498075184) (lf 140202833862815) (lf 140202833862815)) (node (lf 2072701) (lf 1044919783193903130) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205152083657170950) (lf 3219847) (lf 8560136020396645777450) (lf 9740205152083657170950)) (node (lf 26940786647049) (lf 9150296715071022415900) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197728417) (lf 9298023803242437673012) (lf 141300197728417) (lf 141300197728417)) (node (lf 66528037642343) (lf 7674611221371986198536) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 99516339658901) (lf 3244337) (lf 9445777904215524180028) (lf 99516339658901)) (node (lf 34637904994319) (lf 9372026939125384740892) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966972559) (lf 9150666047623862812768) (lf 14966972559) (lf 14966972559)) (node (lf 1974385) (lf 8117459183229922230286) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663781805736280084) (lf 3228009) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 134702859460773) (lf 6641611585233067819048) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101141145) (lf 1112503467505221658) (lf 15101141145) (lf 15101141145)) (node (lf 7852564565) (lf 999880488385232916) (lf 7852564565) (lf 7852564565))) (node (node (lf 106113677910173) (lf 6641602569237720039448) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064504365) (lf 8264952087519248678956) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332689952801) (lf 108863664521286) (lf 53332689952801) (lf 53332689952801)) (node (lf 1153060609606975708) (lf 8117360113933724549152) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10671480967) (lf 3244303) (lf 8781650071668893925418) (lf 10671480967)) (node (lf 6789194545579406164104) (lf 6420241642551826022428) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1468220762355195910) (lf 8486511182484352008250) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 132506789404901) (lf 8117459179931387346952) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10671546503) (lf 3440955) (lf 8191345275000580702288) (lf 10671546503)) (node (lf 8781505959783715651726) (lf 7895981169550786134046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 981902380739747986) (lf 806234502379896840) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 62129722499121) (lf 1044913186124136462) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12684861589) (lf 3252619) (lf 12684861589) (lf 12684861589)) (node (lf 1466519) (lf 9150395800859894513704) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 98417028988960) (lf 16846119067) (lf 16846119067)) (node (lf 974951) (lf 6494019610548032061466) (lf 974951) (lf 974951))) (node (node (lf 2885984291) (lf 8412526029114077249560) (lf 2885984291) (lf 2885984291)) (node (lf 103916399665325) (lf 8855446056262632734764) (lf 103916399665325) (lf 103916399665325)) (node (lf 17248821469) (lf 1112511168515915868) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099734106334) (lf 8191345248612301635616) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1161947396767268868) (lf 70926889525313) (lf 8560136017098110894116) (lf 1161947396767268868)) (node (lf 125905692565667) (lf 8855446045267516456984) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228341807) (lf 8855301942174068244526) (lf 4228341807) (lf 4228341807)) (node (lf 15369789605) (lf 6936615357632695353352) (lf 15369789605) (lf 15369789605))) (node (node (lf 1204243) (lf 3359007) (lf 8191345257408394657840) (lf 1204243)) (node (lf 1053944579064430763) (lf 7822257242551085383708) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027399367) (lf 9298167925027583557696) (lf 14027399367) (lf 14027399367)) (node (lf 16846282987) (lf 8117234003248553295886) (lf 16846282987) (lf 16846282987))) (node (node (lf 32437673615379) (lf 3342673) (lf 1071977664976093276) (lf 32437673615379)) (node (lf 106114751766697) (lf 9297996769550045495326) (lf 106114751766697) (lf 106114751766697)) (node (lf 16443416725) (lf 1112492471583473678) (lf 16443416725) (lf 16443416725)) (node (lf 958563) (lf 7674611227969055965204) (lf 958563) (lf 958563))) (node (node (lf 122608365609119) (lf 6198808653873847435288) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953526441) (lf 8486403086197690269736) (lf 12953526441) (lf 12953526441)) (node (lf 1135028616763703452) (lf 1044933531249999914) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389615675) (lf 8191291202118238208026) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134610055) (lf 141304224686305) (lf 9445723847825856102436) (lf 10134610055)) (node (lf 11342766243) (lf 6198817663272125448220) (lf 11342766243) (lf 11342766243)) (node (lf 1581121) (lf 7379535397975390371892) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 8117261021547782684680) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46731190542357) (lf 3457321) (lf 8117504244514963456060) (lf 46731190542357)) (node (lf 11879686315) (lf 8486511165991677591580) (lf 11879686315) (lf 11879686315)) (node (lf 15705260238) (lf 9150620998433449492552) (lf 15705260238) (lf 15705260238)) (node (lf 140203907735783) (lf 765690009226657806) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 981886983952621714) (lf 3318163) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1482805) (lf 9372026940224896368670) (lf 1482805) (lf 1482805)) (node (lf 15101255881) (lf 1112503467102568468) (lf 15101255881) (lf 15101255881)) (node (lf 2056371) (lf 891794097328144404) (lf 2056371) (lf 2056371))) (node (node (lf 53328528793625) (lf 8264852997332330070040) (lf 53328528793625) (lf 53328528793625)) (node (lf 138001528610987) (lf 9150620980841263448104) (lf 138001528610987) (lf 138001528610987)) (node (lf 140202699514015) (lf 936852084572684348) (lf 140202699514015) (lf 140202699514015)) (node (lf 68727329366109) (lf 9445804907121590779930) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11342651529) (lf 3318163) (lf 891806191956049962) (lf 11342651529)) (node (lf 57727649128457) (lf 6641584557038233780252) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933595480224) (lf 9298167918430513791028) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66527500754985) (lf 7305703361494888349704) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 954848893111279762) (lf 3391797) (lf 8117504250012521594950) (lf 954848893111279762)) (node (lf 91277957943849737030778894) (lf 7084306415907579953182) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510223433) (lf 9372063005305799114848) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946225) (lf 8117504219226196017166) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 121506840682651) (lf 3195245) (lf 121506840682651) (lf 121506840682651)) (node (lf 9002839869819446395028) (lf 8264925063722461151272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867253227672) (lf 135800021680154) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712114405) (lf 9445804903823055896596) (lf 16712114405) (lf 16712114405))) (node (node (lf 15100813471) (lf 8855211858086892765208) (lf 15100813471) (lf 15100813471)) (node (lf 68723570860061) (lf 7084387488397454164012) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313249) (lf 1112510068198965328) (lf 70925010313249) (lf 70925010313249)) (node (lf 1153060609204125884) (lf 8560136014899087638560) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13892968591) (lf 3178773) (lf 7305757426680649449520) (lf 13892968591)) (node (lf 8560118009301034107016) (lf 7084333436405832597532) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1035945575865450695) (lf 9150611983537613340730) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136905372803303) (lf 8560226073697495678984) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 18143619751945) (lf 3326269) (lf 9445723872015111913552) (lf 18143619751945)) (node (lf 35737416622125) (lf 9371720695450234617886) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879316) (lf 936847137911209992) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926083956785) (lf 7674539170375017906196) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1368215) (lf 7379535391378320605224) (lf 1368215) (lf 1368215)) (node (lf 53332555767837) (lf 806237802793877540) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023655) (lf 765696606296424474) (lf 2023655) (lf 2023655))) (node (node (lf 15235063971) (lf 7084387477402337886232) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021021) (lf 8855473077860397006892) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101206689) (lf 1112519964609069148) (lf 15101206689) (lf 15101206689)) (node (lf 9408965512754617893054) (lf 9445723845626832846880) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 10872832134) (lf 70926620958785) (lf 8117459195324550135844) (lf 10872832134)) (node (lf 125906229469349) (lf 8486529178191163850776) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341871) (lf 9371846805035894243374) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 639585921125171208) (lf 16443547813) (lf 16443547813))) (node (node (lf 10134659219) (lf 3178785) (lf 9445723854422925869104) (lf 10134659219)) (node (lf 26941055131685) (lf 8855274910680699322396) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 9298194946625347829824) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764498763946) (lf 8117261024846317568014) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1270046982634954770) (lf 3473749) (lf 1071978764487721054) (lf 1270046982634954770)) (node (lf 12953460905) (lf 8855401012569777553438) (lf 12953460905) (lf 12953460905)) (node (lf 12618104422856248573974) (lf 990890333842407438) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007667) (lf 6936768486617095995412) (lf 1007667) (lf 1007667))) (node (node (lf 122608365592731) (lf 7084252369413516525592) (lf 122608365592731) (lf 122608365592731)) (node (lf 16711622825) (lf 8855392010868080934952) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001951) (lf 846775148047990832) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599003) (lf 9445669799132769419290) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13356032135) (lf 141303419248833) (lf 1071946878650515492) (lf 13356032135)) (node (lf 11745419427) (lf 6862900449926877265948) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567457) (lf 8412553066105004310580) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076843046387410583718) (lf 6936696422425988169736) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83417800140907063963435012) (lf 3309867) (lf 8781587031169715273788) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 9371954881531346681884) (lf 11879686309) (lf 11879686309)) (node (lf 14027448519) (lf 9298276015816687157320) (lf 14027448519) (lf 14027448519)) (node (lf 132507191861423) (lf 8117360104038119899150) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 51129505521691) (lf 3490145) (lf 51129505521691) (lf 51129505521691)) (node (lf 64324987297813) (lf 7084324435803647606824) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711868569) (lf 135799619026964) (lf 16711868569) (lf 16711868569)) (node (lf 9224480056518695862450) (lf 936830093601931284) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53330676293661) (lf 6346436649659320827928) (lf 53330676293661) (lf 53330676293661)) (node (lf 9224227824150620029082) (lf 9298275998224501112872) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 135802303381564) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658288700) (lf 738678307067035680) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1417373) (lf 3178761) (lf 936842188229836842) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 7822176177757792567324) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15302557896) (lf 9372026952319524274228) (lf 15302557896) (lf 15302557896)) (node (lf 57731139051561) (lf 792708308456046600) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 2080579607) (lf 3359031) (lf 8781587036667273412678) (lf 2080579607)) (node (lf 131403384971431) (lf 8486258965512056012830) (lf 131403384971431) (lf 131403384971431)) (node (lf 16175079633) (lf 9298276032309361573990) (lf 16175079633) (lf 16175079633)) (node (lf 70926084202577) (lf 8781587005880947834894) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12684861595) (lf 3162479) (lf 12684861595) (lf 12684861595)) (node (lf 93696104730989123072213014) (lf 9150368779262130241576) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 806237802525442080) (lf 14967087323) (lf 14967087323)) (node (lf 16980549845) (lf 8560009910810986151962) (lf 16980549845) (lf 16980549845))) (node (node (lf 15100813469) (lf 8264925054926368129048) (lf 15100813469) (lf 15100813469)) (node (lf 68723839311917) (lf 8855301941074556616748) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101321437) (lf 1112516665268830288) (lf 15101321437) (lf 15101321437)) (node (lf 115457138711704186634616894) (lf 8117459193125526880288) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1450127) (lf 3293461) (lf 846773494217146416) (lf 1450127)) (node (lf 32438747488291) (lf 8855220867485170778140) (lf 32438747488291) (lf 32438747488291)) (node (lf 1035945575865442438) (lf 9298239979323086733370) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132506789388489) (lf 8191345235418162102280) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10330428900450345598984) (lf 3547567) (lf 9445732879214366670928) (lf 10330428900450345598984)) (node (lf 62125695672361) (lf 7084360459103108497438) (lf 62125695672361) (lf 62125695672361)) (node (lf 1745107) (lf 1112516660436992008) (lf 1745107) (lf 1745107)) (node (lf 132507192074417) (lf 6493974571253223391252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 34636831121435) (lf 3187075) (lf 34636831121435) (lf 34636831121435)) (node (lf 1515577) (lf 8855274917277769089064) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 1112503468176310308) (lf 8389369885) (lf 8389369885)) (node (lf 113643749955258445950943288) (lf 7674638252865355120666) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29139809902627) (lf 8264979098121896673304) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557073053) (lf 9372062976718496792620) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023779) (lf 1112519964743286878) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841377) (lf 1071944679627259936) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1105927) (lf 141304359002353) (lf 8560226089090658467876) (lf 1105927)) (node (lf 1026919682362613922) (lf 9150620972045170425880) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12953575583) (lf 9298167915131978907694) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798886) (lf 8117233999950018412552) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161207443) (lf 3326241) (lf 8781695110963702595632) (lf 14161207443)) (node (lf 59926403964965) (lf 8265006121918684200988) (lf 59926403964965) (lf 59926403964965)) (node (lf 1908937) (lf 9298276011418640646208) (lf 1908937) (lf 1908937)) (node (lf 62129856897071) (lf 8117288046444081840142) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 102814874558611) (lf 3408215) (lf 1153049056546488424) (lf 102814874558611)) (node (lf 434227) (lf 9150593953745941037086) (lf 434227) (lf 434227)) (node (lf 14967038103) (lf 98415821029390) (lf 14967038103) (lf 14967038103)) (node (lf 2007267) (lf 7674692292762348781588) (lf 2007267) (lf 2007267))) (node (node (lf 8191075032088930599054) (lf 8412417942723020161048) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576050203) (lf 8855446054063609479208) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576329145255452702) (lf 990890336124108848) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 17114816699) (lf 8781641055673546145818) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9740061028098481635332) (lf 9482770504547611443392) (lf 8117360119431282688042) (lf 9740061028098481635332)) (node (lf 15503515783) (lf 8264852999531353325596) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744801) (lf 9297996781644673400884) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129454243941) (lf 720650714417987592) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 83418980840616371454885892) (lf 3457327) (lf 8781641074365243818044) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 9150620974244193681436) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 8855446079352376918102) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 8560136005003482988558) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 33537319477269) (lf 3408231) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916265447589) (lf 8855211866882985787432) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711852233) (lf 806241100657721370) (lf 16711852233) (lf 16711852233)) (node (lf 8121131093) (lf 8560280123490093989908) (lf 8121131093) (lf 8121131093))) (node (node (lf 10625756967207516225564) (lf 8486258962213521129496) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026805) (lf 8264925065921484406828) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051153) (lf 936857586157355078) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719069) (lf 8117333092335960277024) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 148436083138566) (lf 3293449) (lf 990885383758381098) (lf 148436083138566)) (node (lf 101716168319113) (lf 8855193845887406506012) (lf 101716168319113) (lf 101716168319113)) (node (lf 1867988) (lf 8486403096093294919738) (lf 1867988) (lf 1867988)) (node (lf 66527500509225) (lf 8560136001704948105224) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671562903) (lf 3506487) (lf 999907976175927366) (lf 10671562903)) (node (lf 131404458745999) (lf 6420241643651337650206) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 9372081032898448162936) (lf 14698586323) (lf 14698586323)) (node (lf 62129722695761) (lf 990869990595592206) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121506840682645) (lf 3309935) (lf 121506840682645) (lf 121506840682645)) (node (lf 1515671) (lf 8264952085320225423400) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 936847139521822752) (lf 14967070931) (lf 14967070931)) (node (lf 16443416757) (lf 7674584209669826576410) (lf 16443416757) (lf 16443416757))) (node (node (lf 15101075617) (lf 6862999526919656341528) (lf 15101075617) (lf 15101075617)) (node (lf 95509714830349899919622172) (lf 8855392013067104190508) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 17248821471) (lf 1112519963803762768) (lf 17248821471) (lf 17248821471)) (node (lf 141304358887647) (lf 8560226086891635212320) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1450121) (lf 3490073) (lf 8117459201921619902512) (lf 1450121)) (node (lf 1342104577746755618) (lf 7896017197248293535772) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 57729259986953) (lf 9150485886046581620800) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 9445723832432693313544) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10268876937) (lf 3293511) (lf 1071971067906326608) (lf 10268876937)) (node (lf 11216124826914795126824) (lf 9150395795362336374814) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916693) (lf 1153019920025387016) (lf 14295916693) (lf 14295916693)) (node (lf 141303419314385) (lf 8117288049742616723476) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 34636696870927) (lf 3416479) (lf 34636696870927) (lf 34636696870927)) (node (lf 8120639541) (lf 7379562412976084877352) (lf 8120639541) (lf 8120639541)) (node (lf 121510733455517) (lf 90167940317220) (lf 121510733455517) (lf 121510733455517)) (node (lf 141303956283577) (lf 8117414153830718210074) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88253503491431971867082756) (lf 9297996766251510611992) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905906333) (lf 8486313017503677579310) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 1153049059969204328) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808577) (lf 765702103854563364) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 155655) (lf 70926889590881) (lf 792723701618835492) (lf 155655)) (node (lf 88255274414894044227608580) (lf 8265105198911463276568) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808193998979228) (lf 9150422825756193669166) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134604255219359170596) (lf 6051171642093026263048) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 14027071625) (lf 3293467) (lf 936845486764720176) (lf 14027071625)) (node (lf 129205167038635) (lf 9297969746852769595420) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646791) (lf 9298122889031309770816) (lf 1646791) (lf 1646791)) (node (lf 9150666052579047833768) (lf 1152996279988355080) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 6789122479188201341064) (lf 3244369) (lf 9445732885811436437596) (lf 6789122479188201341064)) (node (lf 11879702697) (lf 8412553054010376405022) (lf 11879702697) (lf 11879702697)) (node (lf 1745045) (lf 806237801317482510) (lf 1745045) (lf 1745045)) (node (lf 1085498367650955440) (lf 738671709997269012) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88521357615255) (lf 3539327) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622761) (lf 9371810772940340330536) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232520916) (lf 936847140192911402) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445854497302812360888) (lf 8117459189826991996954) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 10134560903) (lf 141304224751857) (lf 8560280132286187012132) (lf 10134560903)) (node (lf 6912548903) (lf 9298275989428408090648) (lf 6912548903) (lf 6912548903)) (node (lf 12819226783) (lf 9298194936729743179822) (lf 12819226783) (lf 12819226783)) (node (lf 128108608643271) (lf 6936669400828223897608) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 29139004465171) (lf 3309861) (lf 8560181066288524214332) (lf 29139004465171)) (node (lf 59927477723173) (lf 8265105201110486532124) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794255) (lf 8486529204579442917448) (lf 1794255) (lf 1794255)) (node (lf 1648386740300070958) (lf 738668411462385678) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 981871590655615122) (lf 3195229) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1532083) (lf 9150620975343705309214) (lf 1532083) (lf 1532083)) (node (lf 14430150857) (lf 806234503185203220) (lf 14430150857) (lf 14430150857)) (node (lf 2023603) (lf 9445579723841686962196) (lf 2023603) (lf 2023603))) (node (node (lf 1318945) (lf 6346391613663047041048) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 8855464068462118993960) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612375) (lf 1071955129416925232) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889492573) (lf 8781695098869074690074) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 9740205152083657170948) (lf 3227907) (lf 846770195682263082) (lf 9740205152083657170948)) (node (lf 57727649128485) (lf 9297870667660967264284) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197695649) (lf 8855337974269622157364) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129454243913) (lf 8117333079141820743688) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 117110136316053) (lf 3260721) (lf 1071960072790048828) (lf 117110136316053)) (node (lf 61026184060943) (lf 9298275991627431346204) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040714383) (lf 9298240000213807661152) (lf 16040714383) (lf 16040714383)) (node (lf 62129856946281) (lf 891790798793261070) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478164998020239958036) (lf 3309929) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 6936804533563976614036) (lf 6862972514117985091624) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711753881) (lf 990890334647713818) (lf 16711753881) (lf 16711753881)) (node (lf 7852564533) (lf 1044916484659019796) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805829785) (lf 6862963498122637312024) (lf 10805829785) (lf 10805829785)) (node (lf 33539064504349) (lf 8412526040109193527340) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329633) (lf 108859637989446) (lf 70925010329633) (lf 70925010329633)) (node (lf 1153060609606975676) (lf 792721502595579936) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 11745222791) (lf 3260687) (lf 1044928579286925354) (lf 11745222791)) (node (lf 8560118009301034123428) (lf 9297933718055750565916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1468229558448218118) (lf 8855446063959214129210) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 136904835916005) (lf 891787500258377736) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14429708439) (lf 3522875) (lf 8560280156475442823248) (lf 14429708439)) (node (lf 8781505959783715618958) (lf 8264916051025648255006) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 806237800914829320) (lf 1744981) (lf 1744981)) (node (lf 70926084153425) (lf 1071934784022609934) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14832345237) (lf 3375481) (lf 14832345237) (lf 14832345237)) (node (lf 1564839) (lf 9297969753449839362088) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675162) (lf 87968917061664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974935) (lf 7305676349792728727578) (lf 974935) (lf 974935))) (node (node (lf 6644080675) (lf 8486313005409049673752) (lf 6644080675) (lf 6644080675)) (node (lf 103916399665309) (lf 9150593961442522431532) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101304993) (lf 120958292426844) (lf 15101304993) (lf 15101304993)) (node (lf 9445881521099734106302) (lf 8560280130087163756576) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1204359) (lf 70926889394241) (lf 846766897147379748) (lf 1204359)) (node (lf 125906229436579) (lf 9150593950447406153752) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341791) (lf 9298023799943902789678) (lf 4228341791) (lf 4228341791)) (node (lf 16443580645) (lf 7674485120582419595272) (lf 16443580645) (lf 16443580645))) (node (node (lf 1812111379) (lf 3408159) (lf 8560280138883256778800) (lf 1812111379)) (node (lf 1053944578930204834) (lf 8264979100320919928860) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912455614601) (lf 9371954901322555981888) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 666610817424326670) (lf 16040943787) (lf 16040943787))) (node (node (lf 10404224882845128286226) (lf 3375445) (lf 1153042459476721756) (lf 10404224882845128286226)) (node (lf 11879686313) (lf 7379562407478526738462) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 891811142040076302) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 8117333085738890510356) (lf 958547) (lf 958547))) (node (node (lf 87421577519247) (lf 6420169582758764707864) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526425) (lf 8855337967672552390696) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232471708) (lf 98417700077610) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8523833403) (lf 8560226083593100328986) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208351879) (lf 141304224686273) (lf 999889284478255140) (lf 11208351879)) (node (lf 11745435815) (lf 6346391615862070296604) (lf 11745435815) (lf 11745435815)) (node (lf 35738356162593) (lf 7822257255745224917044) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 8191047997842755108872) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29138736029701) (lf 3162411) (lf 8191291220809935880252) (lf 29138736029701)) (node (lf 103915460059301) (lf 8855446047466539712540) (lf 103915460059301) (lf 103915460059301)) (node (lf 761937) (lf 9150666034429723279432) (lf 761937) (lf 761937)) (node (lf 132507192058031) (lf 6936768483318561112078) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286173) (lf 3342687) (lf 1286173) (lf 1286173)) (node (lf 33538930286629) (lf 9298275992726942973982) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711950551) (lf 990890334245060628) (lf 16711950551) (lf 16711950551)) (node (lf 1859795) (lf 8117504222524730900500) (lf 1859795) (lf 1859795))) (node (node (lf 53330676293663) (lf 8412426949922274918424) (lf 53330676293663) (lf 53330676293663)) (node (lf 138001260044443) (lf 9150666016837537234984) (lf 138001260044443) (lf 138001260044443)) (node (lf 9371954918371161194702) (lf 1112503469786923068) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68727329366077) (lf 7305649331493499338784) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13490135177) (lf 3514795) (lf 8117504234619358806058) (lf 13490135177)) (node (lf 57728185999369) (lf 6862945485923151052828) (lf 57728185999369) (lf 57728185999369)) (node (lf 9445602264933327044768) (lf 9371954894725486215220) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273269289) (lf 7674638242969750470664) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 954862087250813074) (lf 3473717) (lf 8191291226307494019142) (lf 954862087250813074)) (node (lf 97318524510375) (lf 7379454321087469649950) (lf 97318524510375) (lf 97318524510375)) (node (lf 1513271053890756680) (lf 9372081019704308629600) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926084202601) (lf 8191291195521168441358) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10537361557) (lf 3244397) (lf 10537361557) (lf 10537361557)) (node (lf 9002857884217955877012) (lf 8412499016312405999656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117010369560772760) (lf 1071955127940530202) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16712114389) (lf 6936696432321592819738) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805813401) (lf 9150359763266782461976) (lf 10805813401) (lf 10805813401)) (node (lf 35738221977645) (lf 9297996777246626889772) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010214945) (lf 999913478498795600) (lf 70925010214945) (lf 70925010214945)) (node (lf 2089087) (lf 846764698124124192) (lf 2089087) (lf 2089087)))) (node (node (node (lf 927837191354310790) (lf 3195157) (lf 7674692308155511570480) (lf 927837191354310790)) (node (lf 1400875) (lf 7895990175650529263644) (lf 1400875) (lf 1400875)) (node (lf 963883583378350214) (lf 9298185936127558189114) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 132506789404873) (lf 936823496532164616) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 31337759285257) (lf 3350935) (lf 8560289163674697580624) (lf 31337759285257)) (node (lf 35737416622121) (lf 8264925058224903012382) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531287650685304852) (lf 1112503466297262088) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 111225898279995991999184944) (lf 8117261028144852451348) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1302559) (lf 3473785) (lf 1302559) (lf 1302559)) (node (lf 2023591) (lf 8264979106917989695528) (lf 2023591) (lf 2023591)) (node (lf 8389402717) (lf 806241101328810020) (lf 8389402717) (lf 8389402717)) (node (lf 2023639) (lf 8781415875692177211418) (lf 2023639) (lf 2023639))) (node (node (lf 11476983971) (lf 7379535382582227583000) (lf 11476983971) (lf 11476983971)) (node (lf 106115557138605) (lf 9150666019036560490540) (lf 106115557138605) (lf 106115557138605)) (node (lf 17248821409) (lf 122057804054622) (lf 17248821409) (lf 17248821409)) (node (lf 2105473) (lf 999887085454999584) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1409359877) (lf 70926084087873) (lf 891802893421166628) (lf 1409359877)) (node (lf 125906229502117) (lf 8855464059666025971736) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 8486511175887282241582) (lf 8523341855) (lf 8523341855)) (node (lf 1099005867797004452) (lf 6936642379230459625480) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10403094675) (lf 3211553) (lf 8560289146082511536176) (lf 10403094675)) (node (lf 33538393350187) (lf 9150422815860589019164) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712329) (lf 9150666030031676768320) (lf 1712329) (lf 1712329)) (node (lf 13429788193594314358828) (lf 693632415188598798) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1270046982769172498) (lf 3490133) (lf 1153043558988349534) (lf 1270046982769172498)) (node (lf 132504104607913) (lf 8412724190796216795166) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038163) (lf 1112510063769780238) (lf 14967038163) (lf 14967038163)) (node (lf 811091) (lf 7674638249566820237332) (lf 811091) (lf 811091))) (node (node (lf 122606218043535) (lf 7379400274593406222360) (lf 122606218043535) (lf 122606218043535)) (node (lf 9150449853405299277976) (lf 9298113868637915480104) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 1112492473865175088) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980598971) (lf 8191345245313766752282) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7305658333200028598407) (lf 9482770506747171700960) (lf 1153011673151143972) (lf 7305658333200028598407)) (node (lf 15503515811) (lf 7084261378811794538524) (lf 15503515811) (lf 15503515811)) (node (lf 35737953509409) (lf 8486340042399976734772) (lf 35737953509409) (lf 35737953509409)) (node (lf 9076870068535266164902) (lf 7305631303900850290696) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980732527781374738436) (lf 3326251) (lf 8191345264005464424508) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 8486529180390187106332) (lf 12685025453) (lf 12685025453)) (node (lf 14966989007) (lf 9372062992111659581512) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485231) (lf 792711606990929934) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 33537051025429) (lf 3514795) (lf 33537051025429) (lf 33537051025429)) (node (lf 93091568025198314593337380) (lf 7379472340983537303592) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101239497) (lf 806232304564568090) (lf 15101239497) (lf 15101239497)) (node (lf 2007157) (lf 8781587009179482718228) (lf 2007157) (lf 2007157))) (node (node (lf 53330676293657) (lf 6641584554839210524696) (lf 53330676293657) (lf 53330676293657)) (node (lf 9224218816401005428890) (lf 9372062974519473537064) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9371954918370892693662) (lf 1071960077420576828) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768221) (lf 6936741471616401489952) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1409180) (lf 3211529) (lf 8781587021274110623786) (lf 1409180)) (node (lf 92919941079177) (lf 8264898035527627112476) (lf 92919941079177) (lf 92919941079177)) (node (lf 1736904) (lf 8265006138411358617658) (lf 1736904) (lf 1736904)) (node (lf 66528037642313) (lf 7305757404690416893960) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5838675991) (lf 3408183) (lf 9445669823322025230406) (lf 5838675991)) (node (lf 105015105904783) (lf 8855193846986918133790) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080987069898670280) (lf 9298276037806919712880) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084202545) (lf 9445669792535699652622) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14832345243) (lf 3211631) (lf 14832345243) (lf 14832345243)) (node (lf 1515699) (lf 9371729708147047514152) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 806241101060374560) (lf 14832853203) (lf 14832853203)) (node (lf 16980549813) (lf 720660610022637594) (lf 16980549813) (lf 16980549813))) (node (node (lf 123708011454621) (lf 9150368770466037219352) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311901) (lf 9298023798844391161900) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490653) (lf 114361222660176) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985967) (lf 891800694397911072) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1712271) (lf 3375385) (lf 8781496952580097933360) (lf 1712271)) (node (lf 10994520702001000833058) (lf 9297942725255005323292) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1646665) (lf 9298276008120105762874) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 8560280116893024223240) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10805780631) (lf 3162439) (lf 1044949470007853136) (lf 10805780631)) (node (lf 62126769446957) (lf 8264952079822667284510) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916693) (lf 98415418376200) (lf 14295916693) (lf 14295916693)) (node (lf 141303419363537) (lf 6936696429023057936404) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 52229017165851) (lf 3219847) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543157) (lf 9150422822457658785832) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441811996) (lf 990890335318802468) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 13872528070710259515448) (lf 8117360110635189665818) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 29140078338083) (lf 8412553050711841521688) (lf 29140078338083) (lf 29140078338083)) (node (lf 139101174472877) (lf 9372080991117006307372) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772459235) (lf 127555362193512) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841345) (lf 1153009474127888416) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1006706695) (lf 141304359002337) (lf 936838889694953508) (lf 1006706695)) (node (lf 1026919682631049378) (lf 9298194924635115274264) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114341567) (lf 9371954891426951331886) (lf 17114341567) (lf 17114341567)) (node (lf 108203214755541699262988326) (lf 8191020976244990836744) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161240211) (lf 3178789) (lf 1071953475720282160) (lf 14161240211)) (node (lf 59927477723179) (lf 8855301932278463594524) (lf 59927477723179) (lf 59927477723179)) (node (lf 1646729) (lf 9372062987713613070400) (lf 1646729) (lf 1646729)) (node (lf 69826438291503) (lf 720654012952870926) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120409073885339) (lf 3424599) (lf 1153052355081388140) (lf 120409073885339)) (node (lf 483379) (lf 9298167906335885885470) (lf 483379) (lf 483379)) (node (lf 14430036119) (lf 135799216373774) (lf 14430036119) (lf 14430036119)) (node (lf 2007251) (lf 8117414150532183326740) (lf 2007251) (lf 2007251))) (node (node (lf 8191210140627843104918) (lf 8486204919017992585240) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 67623924883483) (lf 9150593959243499175976) (lf 67623924883483) (lf 67623924883483)) (node (lf 140202833862875) (lf 1112510066051481648) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846250171) (lf 9445723842328297963546) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740205143286557491204) (lf 9482761497348356702400) (lf 792727000153718826) (lf 9740205143286557491204)) (node (lf 8486285992611741450374) (lf 8412426952121298173980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171361) (lf 7822284277342989189172) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500755045) (lf 7674584199774221926408) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83418980840616371656237060) (lf 3522863) (lf 9445723861019995635772) (lf 83418980840616371656237060)) (node (lf 26941189349415) (lf 9298194926834138529820) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040714439) (lf 8855464099248444571744) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762365821102) (lf 846754802519474190) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51129505521685) (lf 3424615) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916265447573) (lf 9150359772062875484200) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295834777) (lf 846775146571595802) (lf 14295834777) (lf 14295834777)) (node (lf 8121131061) (lf 990873289130475540) (lf 8121131061) (lf 8121131061))) (node (node (lf 10625756967207516225560) (lf 8855193843688383250456) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222026797) (lf 8855220876281263800364) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329693) (lf 1112503470458011718) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719037) (lf 765699904831307808) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 148437156880390) (lf 3326217) (lf 8781641064469639168042) (lf 148437156880390)) (node (lf 128105521160357) (lf 9150341751067296202780) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 9150485882748046737466) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 846751503984590856) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893319) (lf 3522871) (lf 1044943972449714246) (lf 10268893319)) (node (lf 7010555477762724118670) (lf 6641602572536254922782) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916691) (lf 806222407751811080) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695729) (lf 8781641049076476379150) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12684894365) (lf 3342703) (lf 12684894365) (lf 12684894365)) (node (lf 2023609) (lf 8412526037910170271784) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 1112503467907874848) (lf 16846151899) (lf 16846151899)) (node (lf 9298276040562678857908) (lf 8117306067439661121562) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8265006124671624773784) (lf 7084360455804573614104) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 95509714830349899516968988) (lf 8265105209906579554348) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101321377) (lf 1153035865829670992) (lf 15101321377) (lf 15101321377)) (node (lf 141304358887615) (lf 936836690671697952) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1712265) (lf 3162395) (lf 891809490490933296) (lf 1712265)) (node (lf 1342104577880973346) (lf 8264952078723155656732) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 57729796874249) (lf 9298059838636526469184) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 999873891315466248) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12416393365) (lf 3342663) (lf 1153035862406955088) (lf 12416393365)) (node (lf 11216124835161333678124) (lf 9297969747952281223198) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1810645) (lf 806225706689396750) (lf 1810645) (lf 1810645)) (node (lf 141303419314353) (lf 720657311487754260) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 52228882915343) (lf 3441021) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120705081) (lf 8265006128515753967656) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766813) (lf 1071955128611618852) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114409) (lf 8560136011600552755226) (lf 16712114409) (lf 16712114409))) (node (node (lf 88255274414894044227608610) (lf 7822284261949826400280) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7084401006900703232156) (lf 7822257252446690033710) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1053968771944571042) (lf 130853897093228) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70927023743073) (lf 6936768495413189017636) (lf 70927023743073) (lf 70927023743073)))))))
set_option maxRecDepth 524288 in
private def p36484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237e1aa88f511bd4a9e3c08552910325dc44052a585b649b290bc2b1242d4a8e951813b02823d42951cfd902663e2a950c38d089148ee348923a8d131a2434385f50c714a7e1098268a24f0c9c893529d91aa16ba94dc03700294a663cd83b0a52f2ed45d087fb17714a5616b8372a50f107494381a2a52703b44e6838f24c6041a1dac32708460ed2948c41d08920d740cf528f91860c0a946c32707694a2e1cd8fbea5131734646528786ba1122942c7a90f623fb2067c32d019d4a0e44d81b8a50321fc05b897510d949fe21882fea4fb1a4c39a43dd88660f7293dc2b124f307ac1475215a432485249fc96d127d49de26d8734a2df17548b75275807a093412290b1201249ce309845ca4e309348b2524b8bba492a937d20d154149b634786bea4d7053c04b80d0a487004410c522385b61a3c9214893926e224a4a6c94d12ee488a934c133027a3bb2933c7e10e69499605b886f90ae011e4bb886e808b011c0008044a4a31264928526386d21122930c30310b321644b288c4a4bb49742c3525f8a1213e4923525d8a12496e27c924890e32594438525992d624ca48fc96d123d495e34884aca4ab1a4c3488734a4a707c400a52518dfa135a927c1b9249b21fc4ba8894a4971bc43c08836a3db15548f6489d91de2272924c4ad248f1a343458734a47f11fc91f5245886206f2921c291002201ba920c08f0169469e2aa9219234e16d291fc24d008148f607580cca47707c414852398fba1afa91bc2b100ad48d63cb83b2a4671a3c918c2b1230548be076803ca45b07ac10c48e992ee23a2915cb79077a2d9a914c38f0891489e1a080cea44b07ac15882189137256c44d522391860bfa457c8af12ea2302493c977124d488634784aca43f1e0441e521d84320874158860b0d29486e2aa85b4a43315543ee85d70b69485e16d868f230548562ec81610aaa16d42c4858b0fc21d543e352138c261162908c0970f99483e3478290a41b01545eb520b9192242a904c76f0ed616e2903c76f0ed616ba902c3630e6218ca442c95b11091efe3dc87bf0e69480e015848b08e1111e0f5821a887b10f42238372a4030cac1948014a3ff18a42448470919324b446451fd8a16115a4a8c227224116de49689508b6716dc25385b2a3f712a425585b091ab1ac435584ac8fd31dac21288d487631dac3f4434987d61e5c3e3420b864e0f941a583490762082c8fcc097002947de24f845aa3eb0c940628389069513f627e8734a3e7141c06651f180ba00fc430c86112ea21528f7c35d06b206928f6c5d90b1547ae20f844aa3d301044c1c96510b1258e4b18982a3cf25dc4a651e58c5a11c28f1c67d23ad478620f8825089d477e1ad844e87470c7c08583a2a3bb0c7c1d151db86ba0d640cd51d9930a260a8ebc769072a1e1a8eac17f0221474e1b4844e83af075c22651d183a611328e7c36d03354736011846700ba472e47d896510c9472602e80070221471e058833891c3261447051c5884e0b7a8e1d1a1067147060559193067119e63b486790f0d46fe37686e30dae43f245ec31f081e042c3b0838301aa22f28dec4f30e6946ee20e844ea3471d841be91a2a373140c22e51b788521af28dac7530f8d0c5e1c6841f062e112a45ec18306aa22f444848d389fe161a428c85111a50ce618e8338a3671dac3c887e4922325f44884963930a259a456c963115946c6059856d02163bba4b5c96d12d546be07a91ad909e25c21a7c325069d46ae33a91a989a61c2a8d3c7910f8d469619283850695468e3bc8337234323344b4519f8856066a8cec5e7034313fc2c4419d833a0da40d0519b86261c2a8ccc75308b921ee4b6887a924324844a0c9631281465e3b4874d231e0d6c3c351958ed21d441c58786a32703c48c8c8cd10f1463e2fa8634a31b17d422c48cd92fa233246ac79d0fd1214e42988d506a924ee4c2893aa27b0d5489e887692c3258c4b0518b8e5a0dca8c4c75b069921f629c854308ad213e427887ca30f0c941a4434d864a0d328c2c78d07430c7c1d0491b930a246a172c7910fcd0b8e171836705c9460e0f5828a847f07a411f487392b621ca3e6c55b024d0d1e19283468f931f3438d87c8a30329445ad83c716d545fe1938797076d45f63a987cb22f71ca430b5179864e0ec28bbc7550f9511463b682370bfa18ca226c45106b211328bacc8f1992204c6665173992e335c3fb8cd8a2e305748b7c50b0b1145b61c9826a928f146c237484d909a251a8b5c38d04d645a61b3844a8a2b1d9c28a48bd92da236231bc963117909b6119863684d309a41ad826ca2cf08ec2fa8632a2cb11f48a4516392ea22ba458c6df049a0bf2422c845116209e28b0c17322bf008c02e515d8032092402048b5909a22d2453c92d114d456e2ae8734a2b344ac13c515792ee22c28aac01f00bd454e0119151858e017a8a7d133113d453602f912ba25622c28a5c561095945260108040a28f0b0c13c5145871e113a47bc97511ed450e0209141914225dc42b513f86aa232c89ec98511a944ee00891398c5211c289bc0ed037544d6011805ea26725d4430513190aa44be4ba887ea25b2204895c97710c5228e4b288a2926b24dc49a512989b2144a893c4250f3a0ed2892c4c700dd448e104801484c708cc319425984c609641b951218be618723b9c7610ee5) (ReplayFast.packedGroup 6 0x4ee6046800b01a20cb4102420f841e00529dbc17702214ed62f28586a44f03fc913402d805a00bc1b953b3a5d21172958c1912561247626c851309da244448e53b1884a1e741d953af8a0e115a9d6d24d03754eae0b993a9a64e04429d3d24722954e9635f86650d854e8e46f8924a74344ac030539fa7264e760dd939b9136219a9ccc03506e54e5e0b9805ca72b023c05b539382f201729c8c51709c94e3e0f582ab04354e369628e58a71712f4256538983e217fa9c3c24922c94e16076803ea7070a2c147822f08420b9a89cc4bf22714e06160805e814b079414a81fd014a211a167c2cf05154dfe0bf8060a6fb032c3ae80cca6f71d748c353798eb60d3a9bbc467057a186435e53758ab612b29b9c8c905f94bae0f292eaa6e30b6c148536fa432218401e536d813213929b5c4ff08a94da68e59134a6cf15642ad928ca6cb079480453638ac61cd29b0c17f00b94d7e0048466a6bb11749adc3870eba0d2a9acc7810bde20fa9abc83f107a4d563c887eca6a710943ce87eca6a317d4319534f858244d29a6c2cb22a923664a088d8a6970af417e5349910a04429a3c24921614d16283845ca68713d42828734a6831084946533f823e158c2b2828f03e21cd299ec75508b90326064834aa677141c961533991ee215299bc68f24f6460c25682d90abe4a3299ac4df01414cce3ee85aea66303ec953c5ef254d4bd60478139022122c645892f4a65f1e841da48b1a16612cc458532d86e64cae07080e500294ca6899805ca64f2214433805ca64b023c08848b1916242b295fc86300b945668ac8062916301ec72c801f02c24afc0b7808120de015c02e92f110d221944648983116248dc804932380320914020932188ee4aea458d06f2166410415d82c12592184c45852bfa16612cc95f531f83ca09e298ec2ad25714c6e314846ca63318042298207065a49aa98bc6030cbd452e261914aa5ff4c5c97f8114a62f00644208855113e01041008477262b180422c5313857a017a988c457261f1d6430b530d8036081c05e86012617139c22e530980560052981c51b08d94c06145828d03c20e64423888302294bfe0f0839905214afe856807b1cb24afc0398eb9003e4854857816125fe01740bf9300a5ff058402b90b3010241bc97892ff00f639640398eb9003e21a4464930320120ac482082c1260e22c645890b0a60f184c982c49d08b14c0e432898310c6228400c8245007a010423b91fd08b23c7430080ab040d4bfe0b092bf242a42bc0398eb900f6396400f805725fe4c067bd855b23394bfe0bf805d10c62204088808d011e3c7428591b901a24bf6066875b042e0e248c352fb858245348d152158986485297cc4b321594bde42780f4a57f4afc97ac0731d714afe85990b5096642cc856807b02c2396495f86cd058e486443488c925e20bf4122824d201242c4979c61325914bc61498056a433007c8a841ed83da4862977c5ef0aa14bb60a492a4a5d70b2c13c49878d8616cc30c850f08d1239e4738986a3ff05248ff52e98c1a185439a52e7811e0452972c61b08cd4b8e23392e18d464b7e4ae88fca5bb1864967c7cf0d414a9604b8126a46b007c02e5223897e11ba90cc60b0c4a17fa902c4c1006201ba8ffc0970199469e2ab85590c1a1cd28d1c2c104f544a61308052a24305fc8ea800700b9262616386a4930b00c4489497d8012018a4bdd13300bd25de01592ce8453131c91142238452088c17e49758986469a45ec1a9117925b639f91a292cb17ac92849518eca25424a3c4bd128d256e3b291208c3f1d9430f46218eca1882311c7650c4518763b2861c8a271d9c28947d58ece44a23bbc7610eed1dee3b0877a8eeb1d843ba47798ec21de23b1c7630fa91f4e3b187d2866f0c7419b433b863a0cea4aac327246924de26392a4922712fc8ff48f589864862473c8f511cd22fe47a88be91af25b446b48ef92da244a476c8ef11d922de47788b6915323bc454488991de2222435c8ef10d5210e4bb8842914325dc4504923926e248a48bc937122d240649b8900911724dc445493992fa25ea496c97d1271238e4be88e2911b261444648eb925a23aa4a2c95b1311211e4b28846925325944a248fb92ca23ea420c975108123764ba895491b725d4494435591ba0d5246cc8db06a9235e46c83549093235c1aa400d90920032421c8430019212e425800c908f211c006484190820032172c76b05c919e61ca8678a32f199c8cb518f8eda463a18bc825062d459e3b6916684db1db413647e58ed61f921dcc32707710ede19383b68fdb1dac3f647e78ed61f9a1d9c32707651e1e3b487868fd71dac3f540a1865602821a5c325069518d63b686348c731db431c46318eda18c2131c76d04c518ce3b68632a27712fc89d45238ede148a393c727240924ae4ad892aa5b7004c142812aa5b30aac8c152d78a124b5630a845ca5a712fc25652af8ab24aba968c48723f94b3e0f58014a59b129c2c4495d925a2572965c6090c1e1cd2964c4ff08b94b1e3e886a4a58b13fc961c49f08ad4afe95f90b2a583009c0148372a57f0204258906e90bf23bc42f52bd8f2646d295dc4ff08ad4ae634782d105154ade3a987caa56b13742b352b381da269a958c18f06e54abe2ab8734a55b0014955c009007921fe43f8975112a06f2954c8b5110d)) (q (ReplayFast.packedGroup 6 0x1f7426185550b5d4dc62589046a6db01b493a9365896241d297dc7dd0b6549d603690b5896242d277bcf1501023bda85ac0811f9d3ede81c80811f6d033e07d80cf10ae4e1a067c8a11086080c04680cea167215c42a88a111ee080431e8466a163079410050af898a16c2856c4b100d9428e9b69246a0830bf40309009a26623027e4c5d70b153dee0bc80609e3b0b04899916322a20024a014da9801e014a048c561034501b60368f1d012236a275cc2c122b122c610b80d280db01b44588fc9027e42b4048938c80b70a6400f91a3058222d4434805a9b5f0a6497d4daba77a12b2048d0b3214622c401c806d025e02440458eb91e3a141c9a2824f25f236ac7bd42438eb6090a6d5c601116200e4036812f0122022c75c8f1d281642c49f5850708ae008402b82931f9236ac6d78135215a024c857817724ea402400c938710ae215444088a111ee4ee410092e5022e07840f290b50732410498cc68f26e149d628392d70c1a085c95780d30a8a068275cc06d025e015c4588fc9026204fc7bd90ad09fe156c0d0858d08ba49d42f2875300d60d24094409180da22c47e490b32146024423b92f908ae3c7427f8eb8a16701b44588fc927a64f5c78e8eb9827e42b2048c06d025e015c15a9009055a41040f290b3052622c47e48e592162502c78e813101223dea72cc24928290246036812f00ea3ae402b82b52012006400f803911623f2409f938526ca42b2036c09100da01c472c506f80120102036c06d27a641ba97fc489242541be03692f920de42ca97cc477275d41be036940b01224f7403a906f25f248dc80482450032428c010804110aa23dc42e88c910ae2284440806d00ae0a4c01c90b1268a09a436f941525ca294c17e800b216a4c6415e868f25fe3dea97cc09127ba01d403680570576505c30991b925f1505e04893dd00ea01b402b82bb20de36ac6d790b1049a1b7c9a286150c1a084c52e84b30e0e42b426392af24e9505600c8603270e504e8a08200a7bb01b40b393dca823001c01e540f8abe1a4c256540d848a26d299bc8df12e54bf636f82fca2df157c2564dad8a3e11ba049c55502ce45ba048ceb900da024485780931b534cec72c409380da141c22e80931ef6053c127c09724d64bf402b4243842e461a049c06d11623f249e990a302f248d4432898310c622048ea808d0006007c036940d216211f4283803f01d642cc066816725f10246036933b11623ae4045806d0122053c04b856100ae4a94095807d05260ab415a816f07323964820900903ca09f445a88692469024603e88b11f923dec0b9806d1cb2007c91a886310ca22044c188fb0222044c00180910126090ca0690b08487090c9e990a284873dec2c88da91b5a11f49729165270e119485a8243049e402428984c3056a4cdc4929041073a237aa06c06d281712749d753d38a0e4f4aa04c59b0a1e11baa03c4bf249150161638060a8070a6413c54018d1e452a9ffc2c104f14ff60158493128d4fee0058278a7f30df43ba53f7859644d29fac1730046023c9d453f390c6220408853f18bf611d29f7c58b0b121d543c98734a7db12444a353eb849a01d483753e9811e4eda9f3c79d084a1f9a9f2c42302554536165914d25d54d9642b885526ca44cc0b79234a6cb396475c801f1162055c02b87cd0116023415682b510864d9482053e3806a18cc23653e182f217049cf53df8042005c23e92e526724e129eed3dd215901b6859806d25f14f7625990b2a6931a8c95ec95d10d101b69eb806c9333005c00f938510aa44cc9cb406da58a01b2006d349001901b603689991ef6055c2ad9275895a13fc0d0845d0b1a179495e49999cb222c47e4899920de428c78e80ed002e01b404788b11f9200846d58daf09fe49d422b845d10ae215423b849d110223dc85893b725ca42bc85a85d50aaa497425687530f26491c3e3851726654f460b992349333428c72c80211e3a4f447bd81570ab6015c15a82ad2012266482053d1a146396478e93d100ea3ae29e8c08f004222c47e480ed002e05cc95f93d100ba40244318865008e260c05a81f5007901b69eb806ca7b74e6c03053d789fe4f4e243845680db4b1403653478c021e9434b406da68e41bc9e98f7b02ae015c85184a71e3a22c47e48e590116005c0768021098e01ac03687cd0252004c046809b27ae4024122803d10ae011c05b84e708ba16342c493d98ea617941a453d7a16a22c47e48f1d1cb203b483792372166410436682c3131e29d408383890e0e097c9eac61304394d1e9e98f7b02ae015c85184a71e3a01f415a82ad1cb240248208021133307944588fc901da005c02b829309fe4d1c0d0845708ba215c2a286011142210c4cc80a904094f4e8518f1d27a64e3295fc02302e6210c95f53d391623f2400b80ed00424f5483793d120124f4c9a3c4ff08ae11dc24e934700854f5601088b11f9203b400b93d309fe49d29e9c08f11623f2442b8855110244cc9db9397215e131475c53d191623f240768017011e0ad403a8eb902e601744318865008e210c4c180b503c24f3e01e832d048208629e6c5d50b0d041608280f906e54f2e3a98616a7930e241a5529585a64a520cbc19703320dca9e3c56509594f161778b38a787054c9e0c09702554efe26284aca77b04ac3cf83b2a777115c22c86092685) (q (ReplayFast.packedGroup 6 0x1742879432a90b178c26b44678042119aa41c17312f952063cc8ca8a8ff07ac144547d890a115a387c09f09c913c6243894689d713c438784ea994f0dec65347d581b21f52a3dc56b0e8213c2a3cc37d0eed4e66009809b28ae068a977c78125dd30fe0199398953730fc54d516d809a0db48b6533382ae4cca026c04d0726041aa3bc193025951d62aa84bd0b5d30fe21a8c3ea8e722b419d4c3f88663f1a54dcfcf087241d24ffca9b13fe02b40558c3ea8c71bb426749ff93fe2652a27c0ed038127fe4ef80b313fd4cf601884c108dd4c6e25f931aa3ab468419d4fff862211325ebc173021d2f3607681b897871d4c99e4a9b932a29ec0588a9a9783023c8ea4b9182fe48d25c6c73d0eed25b60b580568caf195c5c88645171915ee00f8fff0081101e193832528c510162028bd717960ef45e74405880a2f341e48bc2880b0f0c1e98bc085030c741e3896c8207031c202410189fe04040b0858e8203519c08082810afe1ef4203923708ba185c39281f10bea036c081855b0956129c2bd80dfa24e1b0a06dc0df01b60052081c10328d1101e25586f10c4a513c9574101850204049eb8721064e101c16d944386c6510aa38ccf728df12c4676546d864a0cac068546b896233daa34c2d505b20dcaa33c16328cb1f042c7546382c611143e08402a8c3091c5d346258c1218949c4428182c20a02890d12f22664482484c8851211517e1238333040d51763b787690a99516e0718014880f101c2bd428180e60a02a29c7c1287d11ae31286bc880f12ac253876d0ed61b0a202c75d06990a06235855b0aaa10141408423050a4cac0d24281880a11ac203855b0aaa514c0d2837101ca03842bd828100291016235855b0aaa12ac202932f051e0a3419481f105b206941b89253a55e101e3de85090b1d10162ad8555088a1f0420384050b1e0c943ae8423034a0dc407280e124a551663de87590b1d515e2138423241d515628492ae92634764498545386d6109c2bd4ab995722a041e48a90a8a309341238e42a7f31cfc9fc4abb8c9a2aea656c8e112f1195e32c86491959191e32386570cb62eb2a27c4ab094e51363b6876b0d713936011801f1c99512e00c9449803e0102a23c03308e151162588d32a8870d94a20c037240111ae235943f89fe163aa1eca4714660f2451a543b811e04dca1b543985fe402489a5437a6fe208689691d48af7483c91d8329255d11ae0ef84ab094e15ec3de882b104220bc35c854d0eda155c2aa846b06ca03a40719253a4a64aba235c52308d6154aa1ac4b90dee135aa19c16f0b6150c60188946a85f008c233497d85320b0417f88c31182455c899897d28054e160959385024d50b63e8859ca857008c23254298ac2062c2d8433f867e032aa13c02108c950960768131011e02dc436913327a1508e007855b02ae12b409587cd00ae162c211828707d62552079c33b232203caa10c73b0ee5507e06b837b01e221dc43c891b119a144c38783388f2b15840944235802a480411a83728f271e4c3ca84ac882b10543e9541d858609ea89cc495005644e2a0dc1610b11506634792d8a7eb1cfc3bc536588324a327dbc6ad0fd532a646a87e6994f02c407843b582360ed25c5cca717222e3431f8b8a994f32a4329864d194d32a665686431951395e3c883b09c2f155426184ac819f033c9b28e4b00da3edc72b82ad0102015c71a812f02ae059c03a8e271c2e4fd470653a980464ea29b2d41926ca01b2a0cc06d019e11dca0c84af096242eaa0cc2ad00ea020402b806d02ae059c2588f231f9e3afc4cc8f80a82f186ca0ac65f27d7213447e53e5856a015a9eec61d0e2e144a9ecc4a9119f47ec2d7842b0fcd22b645688cea54b4f9495253bd824e04ac2c69385884625529b8c555215d4db60a693338ab61622994c4ab0b114afe2eb900ca4eb059c02b50b5802e4e1227ec50d09f942ce2b090a7829e4a92822c55b025503de08180f706e5403626193329fff4ca442a40cf893a033a75ec509237939760f28842819f01b472e80cf0962430a067c06d019e12c472f40cfa68a01b49b880cf1d7a42ca790c86b12193af6300850700423c8400c824903ca4e1c42b8855114244cc1008203095e0a4c196805724d6059c83880751d793c869b284b11e42015c15a900e9e43059c77bc4af21753af67be93971d75033e03690b300da4d1475e81e5049200643008507004249d40678fc09d7b42d42838fc11ffe056c07d88b100ad397623b806d1dee429c8398e5d1e424114010801701023f349c28857095e42e496484ff1d7a40340f28843011a023c7bf81570ab6015c2c681a127b204aa75ec2b500ea015c75e815713323dfa77bc06d1dee42ce25890a89def3bdc8568e5e9f6f12bc72d4f4f811e4afa77bc06d08ee00849b6801904923bdc9c3885710aa260c47b890725ca1194287937103ca12c42578f4f2166133c2dd85c50b9e4e327a7c1e510860a4c02b8f232176023c9de4ef7a6da01b477b8fb700da006412484b1270e215c45090b1095e180496490ba90bf217c4864ef78032008414980571f6e3bdc9c381e510ae210c0478f4f1f82052c7b84f4f81023d3c0ab84af1f954db69b6806d096241d403684b1201e01b423b84b1056a3c8c03a805700da12bc75f90bb13324ef60ab8f80a71b431c86490c12176) (ReplayFast.packedGroup 6 0x4ccaaafd3ef0959557616186a2aab710742245559829e5452aabc4390605555625990e6a8ab162ca2a858ea787156c9e155538b9a554621a81bcaa9f0094900554d83264494007812caa971db43b7803108e955262d285ab0a993fc62de85c91fe1551e70d8e2b202239aaaa2c1770225550e1958327025555062e285cf220d54ee17781bcaa37176c2da53638aca4d8a9a0c28f26820a2a8c3c75b230d039e3b780e706e518de31b896ea8bf1234a8d54258036517a079c37b01e54eee24e93baa75704d49d5533f89564cfa9d0c2cb27414e669cc819c849f093c22e49898d9a26228d0c37d2341195e00b94248c8f191c32b41018bd20402a9cc4c7244153de20894f68c3f190c30f54918e7e5242312c6910c49519e2f49466a7eb0df49fa53918aba4e42a85c13925cd25463218950833313140cc842900dd0fce1f9950aa7131a449c441038712040a0f6c68b03d919e63a68678aa3b1cd41a2821eaa1b44b408b48419082215402053e981ba068a9e6c43905fd4e5620d82e6a70f1b343514847908e219219fc5bf285903fe07f833ea36f46dc35c42638bea19ac13153038bb21622908c0ed0169054e0a99210a493122c22c432386460c8442050cb88f6119a864c555279943162ad81590b1904160828052a15712d42374e61893611623e9c7d31cc201fca8e48b3914622ca853c51b20f3124498d5049803e4e4a4aad2570e69108e93a8167012e156c853926b025603342c68757084625541c482b1230d404609893e89fa31a3c1464f2781da36ee09893948fa7432485687d3010a41e26dcc49708b11f4e6dc801f1b761f4c862824d01063f4482488c1118a44cc4c1930320223c9c8559135269e0af49244f27a19600f400b8f26a60700649c3803d2156432e0768f27a7a63c9a824c01f1b7612e43e990c5049a4c0c86490cb2022006415182fd057a0b04824868f2a1a11dc24284d3008242ac9bb8854aa1b4884347845908ae1d6430b87290bea48ec36184250762158489350cba1960bf415e82c1249348cc82450cb85260a6402b90490d1e48849188ec1a4f60b643d0811f251936ee3e990c526060ba486587051b7601dc760801f243221a4432895d11f61a8ca8686190c36115c85584b508da149426b4dbb858e36e603b8ec08fa74c0c86484992a66116422b90110c02183c30480190546091492490cb2a7641243e984bb299a3b023e9d0c92a7236ec6dc84ad0d261cd427c87d2aa7f00f4a9ec009040154ee16190b105fa228c46255399b7636e495787d2a493126422b84590c1e43246dd8db909721bcc92484d6a60743246dd8db90d8a1b3436f90cb218a12e424c84d708b2115c30792498fa615e627c857924914b7625e851b26064b742d95537806213c2a9ac4ad24ae1a4c9a155338932484aa98c49708ad54be35e86bb08561a342d283b0aa5b156c0a6919caa57125c9d75529895e01b2a93c48b08ad549624284d6a65f0cb409780b4824304849975523a28207f2a90c245003e0064a8fd5170081547603684b12191525e0bc85c1292d546e2ed93030cca135aa8cc51b0a95545e42a91332701543623b848525ca42aa9cfc47925c942fe23e92e491cf05e49cf47d3896642fa360c4110f1e0e8447387d28d771b0425486baa34354348d093f8aa2b025c09255138a3a16c2a0cc2d1283154463c687b4a9e71d1c19c53c98b2a1f52063c75d018e4f225c6c3831719258620894f28ddf2584377425580760952210c42105bd212e453884a84a30894128550f8e860ce2a86c73f066d542e1c295098eae461aa83c8e123b951e639f9478aa0b10a43f555038f161d8aa80c135030d53fe8b1827aa9fb1ddc3da94fb927225a29d0d3a125d553e63e0858aa9ef1e3c3b154f5870e1d6c10a834ca9e71e3c2cb8762a27b44f407a54f187160d2aa77c38b0ea2461aa76c3fb0b1953ae4c1803ca3d70e4441191eaa9d308ec17354e7a2a6008c8e592e4a92f525c2cd492f90d624baa72c3f50899538e03094e1a0120bfaa6fc33d04ba0862a6ec2a124fd536e0b594bca9b3055c02b54d783ca451aa6ac51b0b5d1f0e3e18734a52b0dcc94a83a50511513e2e68439289d534e19e825f0431534628f862f06e5533e1509486a53b12e42b0851b0bb64a72a66d219058e5312a65c3c1077a02f2a60c13702e610c407694c0a993093418054c785824e04a62d00905f9530e9238e16a98306e4a5fd39b246952f615c8056a97704fc89b54b98c360b0c970532582624c921a3c389068d52de0b28056a96b000c9db54b383ca0bf4422c845118552c625e9302a94b529402f54af8a3651d2a56c39b04f952ae01192e4a9530adc02b54a7883e13143f554a590d2257435254a38022114423854a188fa186c23386a191fa2574350549f80324e1a970d2e108cd527645b895ea93712d42479499805611c2318c5f50c61525e497886b00b95256021886f01694f6e433892b0b394ce6010847d22ca4ce4972418782e64f6c0de409b8136061c0935493828249121a1c343043107a612b81e9043152461be833aa91f0c7c20788de8c3f089c2f9861ea91b0fdc3e4548b82f215ea8f2c4c700624792a44c6eb099d4dde011913311ee4ddc02f548788620c0a9b5c49d26d55026250845891b7236c89985c1272605e400e9408a86723dc89980232856)))) (q (q (ReplayFast.packedGroup 6 0x54463a19510ad430594283946cad3f023c9d5569d8ac20554aa1569b8ab6550ab4cc4b11b455a5e19383252d2e5a6463483bd18995a66193832507860f4c6195697864e0c946208c57079232325e2cbc500aa29fab4ac12124094fee9fd80b6ad2717ec3195691a1da170487a44e58a321392b47c4b11c795a36b3d8fdead1712c44a45677acee12c4b3c568984da18c4228821aad0f0a6c98f46a18fa21a82b42c7a527695a0e04c80d0ad03129c2c6567f88ee47f2b3ec1572cf712bc7f45679895e39e2b3bce69096639bab3ac4e708ad58a627f849d08ad139604f84e4919f12a42ea8517119d42be2b08193215d4e4604f9390988f0ccc62350bf804242fa476c13d06660a9c3d488ec8dab173c36a84ceab2700649af5415812e564a9afc2492671256630d86c708fa09243018957a82a119a476d62911da1a5a13cc6a312ae25648ab88fb26be09e2b39c881264919864268660ace312c425790d8acdf12c4b36c4af220559ae87884b321c925262598fd89153197c4548948acd312c48195667896612c486646958bee1a5438d8616accb12bc88455eb88f257aab31c72b0f8d02d600d813d066602d2b30c3330409597e14e90b0acbb186c36386a2ac570a7cb1552a9a552043ab2dcd351a660dcab2ccdff1c020dcab2bcd651ad20dcab2ac0dd033d551644095448f871eec3e155418b9655028c5c5cd21c92a7654e8ab30fee2ad238ec723231513ee38e8694819b13ec04c80ccaca7191c6578cab0c9a2e3ab28c01f2169593e048812a89cb13cc272564d91f64b92b25c5552c1942ae2819464891f00ac24790aa846b08d411c8372a90b128ca425525896a5492b24c1732b71045608a800b04f9591e45081fca95b0794a5653038aaa057498155198bbe5462b22c1771d25590e255858c98f3328c4068c78ac83176c26b4149812e0524065563f87d20342b1ec17922bd574630c95d0ac77107c35f5639a25609eab1bc76d0ed21a1ab1ac32506520862b19d1350d3a50bab17c4b52c5d58c612490b0ac5f1234a4255f7864a57dab16c2d1241d58ae1cd827d0016043ab14c7a9086a0f7ab13c0dd020d589645990b0ac4723dca13562191ee119ab0fc32706520a42b0dc7ef2c361b6c87c561d83165832b0dc6c70d9243eab0cc02b08e54e3e39587c499eb096c9c74cf399ea33cc1b951f1803e47c2b0bc76b0d75585695e92c6ac270c9419383feabcb03ec0ae85032bca5812a68c7690ed620f23efc4bf107e20ec3c187df187e11bca688470ac231f3c41d560fa6c604b2b06c51b097a16c2b05c55b02b2162a93ec291247649f2b04d127045155362b0954ca8cb05a4a32512981fa44a2b03c14d2ac958162f385030b1d0fce07d85e702ba163c0ef83f301a557a607d85032bd1580e1269338ac031b3436f90f8abff10e40e055fd8b8e10e40df53cd8dc64f3297dc5dd25f524c62ad812c8ec71d8c49885d0ab2f1bc43c09596abf70f0c17f55f98d260a2aafbc38506e557d62e784ceabe71e142a855f187365072af7c15b019557b63b7876b0b6557ae30d865eabd3057406655e78ed21542af2d50901a5490609980ed0666490204ac0950029578e33f8446abc310cc7f155d782ee575aae3c1332b8e4934ac655df82ca52f2aeec4b32031576e36693c0a47b023491e524f82ee493c80855d9827a02daaebc1330371575614a90549f931e947e453b782664edaae1c41f0fd513de27b95c2aba71ea43718696aba30af435d47bd8f7a530aae7c7c105755736256879f076d572e2c38529106d572609995c787365512ae2c13725cd570e04c9390ab83059c2c4559b857a566a054c0a903f956fe15994b6a0df41bc0fe55bd836e0c0aaddc6e5054a521aadcc39b022556de21893c0ab6b0a4c93a55b38a2e4032ad8c5030bca494c2c455af873604cc54455ad8f7a161a7e4c5551f9156ae0b78112888f0ac422355a982ce16329e0c2c3052e0bfa4b7c14f278125064a0896eab4f24ecad2c9670ef1568e0f582af067a087aad0c4c70ed61db4acfc2db0d1e1b0a894c4a5225156762db8696843b0c94194821cab370a5498f55998c365572acbc7dd0bba20f2acac297290d03ce3a180f2ab27054409542ed85e60bb45a6527f854a49fa082c4a502090d0e0f582af068556360bb958cab234d4c148509d853a4c7a365c6dd0d964272a7fc6d90dd6446a1a0c29729fd097612e8340ab1f004c10c558d82664912ac5c2dd2409552e260954aab131b1418155878fba24daac2c2b900d923b64768952ab0705acac0c2b300ad54fe44088a127724edaa76c0ed2022221c44188a724d7260ca9f4423a4d6053c2ad927529da108aab7d56f0d2d55fe00580bcaac7140ca6d84228f9b003c0ab80650f9946f6ab185e50f6e1ef48de9332aafb140c211557b8fba17742da55798f021a12958c4390b8e06f211fd2b100d208faa89c5550126175426281eb0562536c91b83b526e216d4a898517224e0284144806700290ed615881eb00d248c41448693076955de2ea855502d61622925c7dd249555d60ab855b0b190d061a08218a50303b48088131011e4a02ab7d56f060555ce159957182aa015aab7d1e7118553fe218839b05fe53fc460556d91c62122ab5c7d1193555a604b814f0199559e0ab95658ab604a2ab1c15728ab1794a2a55618bca) (ReplayFast.packedGroup 6 0x42ec6da8db32686185c2b287a11f0249ec0478139286e0b04823562389ea141425a84f12962517c01a85f526a24d0c2af94069def0b0498f4d0d9a1a121c95d8ef6a9f303b48f8538d8fae1ae2686cd0d258a3bda686d0a91b6a36cc72f847b1a1a3f3c25790bb0102058403984ff2c52179c83a919d00ae3afc22e90c30b1e15642ab94e70ea61f1c9d990c702020aea686ce5f095e42a42658db51b6642ec68684ff2c5216ec2e285cf218642b43e9809321923c8c9ef90c7271a1ef628b87bca75b15840c994f8a3ff03ec28391fea3071554a0d4ea18b2a588a686c06d08f6008422f80391a1a3c8c85a8983120e58a495d90c32912033a686c4ff00da11ec010845f007247f48dc940b2186033c1269489120e260c6e0804524ea059c80780eb11611c7680885c5026203b49d642d99d42343468592e8812b1a3ca0c81eb230634cc12e934105b20b54391871d25820252b80c00127015bfe08e927aadfb128490956fb82e628f2860c019048a0102856d0ad218142dea358245052a11dc98a90b0a15b42dc856544b848a512ab7cc68d27755bde00c941328915bd63978616ade70a8c1004d938da6364ab78c6b9236e4a62b77c4390fa55bb63749556add7116422b860d268542de86096e9096642dab39d67310c54a0e9418866add3125c95d56e78a4a11b2b72c4b9244149e61579278adc71f1420152dfa9564b7cb2e56e18d665b7e21487e6adbb5b5c8b996dbadae5b6ab6cd6dd22e65b5cb6c56dd8ff220043f98c9cadb7203466e56d790261ff4b6b56d98ff21fc464c56d79012336ab6ac7f10ff63232b34c90112e118ce319872926815316a62805e9a8f0b046a39380a04f04fc9f0501dacd2407424b92bb204d59d624b9674ada7142c21156d182ae156c2f184e5095a508c9f785fb08e147c60bc91f0ad9f05fc97a912d22bd58feb1f90c4ad9b130c36186bd2d971f7438556c98bea4d0ab63c2c705fd5b162b096c3896e12b2b60c56127155afe46482fea607142c98156bd89e252c4b5dc03526a21162819c6910c2d409e8199026ad6b1b34a7155cb8bae155480687dd0a2e1ef4ae556b3832616d2819c4b320655ac622b96afa4be385ab50d249261e549aae6c3b70f4257322fec155297908de11b85fd0c6958fe0b480972c7e4f0a0a2c339028a222c468569b906619cc3c3549181565242b4cc337115a094aaffd5ff2d32322c4008cccad331ffc40b8c9eabff204c40887f9191d4cd6294853d08dd0386070811901864cd2790cf21099d55ee3c783a08b47168c2cf84aca9f3130cabd48b78b9a57fa071c4e301c60282444c5e529f1045644488b70229596e194832705560a22b16c4b11bfd57be01884c108e1547e0ae80fb0a06034a895d12b263d51ae122946a9bcf1584193832b1bcd48e62619238a8d7007ca8f540d89225032a22c325065657baa06c6290d0d482e1658d82a0130ccc5b1414d829a5a6a6ffd6af1bfe01641b1836520124f5ca20500980f601226adc2bd05820b1c6ad4dff9a3a01cc0244de7831604b26e0c47f22b9364e8a382c3115f22bc17e4d8b86520c9c98c4d5b86520c9c6c7920f1bfd34de69b82c3058e341a6aac7ed106d352e90584ce9a8f402417d4d39864e0c945448a7a9a6f34841608d929a4f007c9c04cf187a22d624cac2b11a650126b4c82e906c60d5c19483252402265402482b9043e086430989ed809609aa024c4cb2d320ba44ca96b124020d8c1b0836513da33c401282df1a52066c0248d371aa6349c6b68d051a720b0409881731a7701545184049864a0cac0b28049019534de4ca920119e20094694930909965a6417496b12d6612c41b1836106ae0d946c7965b1b8a3474b5a8d4a9a5305540484d25a2564272678d6b32d320ba44f68cf106ae0d8c132946b2d320d941ab89952d42041c26582e92d624804692803101153496122836306ca00dca228019003a0c9c192832b01da26e401e89b700aa019442b898d024a269408580a71cba34ea678c4b11af527b66f3969905d226541b1835700ae25b44f681651a4a0994257836506ae041c6b08d2f19e203b4a064d25932a015c0b2815512da132cb4c82e92d62480400e9309004a34a40f28d25095e351c6978dc12c5a3452692c1e51ab6340c69b8d25269e023c00d88469a5335546948d8b1a765a7c68356b1a4020accb5880251a65379e4ca9699052625b44f682a32d5d34ce1b1836106520c9c144828f0d1e0b9a4f6c99512da12bc6bb49df88f642d24cac4b1095e26549628de6932b5aec25784b12d320ba41b0835708920d9419383251aca379c67b84312d4e5a946a58d33020e04cc07689df13da265402a83c513915aee2588db29aff33ec1228d7ead63480419483270512019c04556ada01249fab55d141216130e61e983c318715a66b4c96ad2d665aac2588d1c92630c9c195893084b70ad412d56abad565ac2b5cc1e52cc3006cb3056abad725a9cb5556b9ad620d841b2836306ae12c4b52965b2d6e01f467b56b79332195c23b9674ad6b0794b16c01b1e9d550e19483272c5902461b08365064e0cac09280912a854f56194832527a9096e12d9634ad6712c46b256b189625abe2578de6ad5b01d4b4c56ab8962352ab54c03124014c26194832b26115a9e0ab969aad4b140cb51c16728d92a2655083c91511)) (q (ReplayFast.packedGroup 6 0x4ec7ab56539a1a3fa40998f9a848711741218056ac9f12c47f4560f9fca04f479d4b93972615cc5d055f7879a41c2ae0c65907121124afb871901f60d2aa94c41d033d525e20d82392bed49464038ac299a7201466950778e3e1c6c9d95071900e1f4a32cd071009e19640e8c38903a13f362ad85869eab38ac1cd8e4485570aaca3f4451ac3211bc25f845099a72b1c4088ab295772aec7e68f7f026a42e255dcabb1eaa04ec7f34abb828204cc7cc46598622015a324c31124e9191e66996530c8e192c32e8baa8c8b192432c8a5b0c8a297232cc6591575192652f8ac10c922af2839c41d17512a8e551864b0cba296a838c0c708ad2a8e529864d154533d6545864b1525334eb29864719a6193c5d74ba99556066a552caa514be193c55e41d183a22e2e0628106956b1fc45d1465597162ad432086550ca22eb255acab50c96193c5d44ab5974a19746684aabac9e0492524c3891492461c063845c954f0ab402b4a49883229241c4844927ca0e248fa80c50e361d6c0838cf50765292607d90708b3329245558aa70b322ad2555c5970b2a2aaa524ca3d1476164c524507187120d2c38d87190e3e031c19293b2a0db08c4b8a44158f1e23848ec8fcf0586105281cd43310a9212e0f2884b21613f062379619097e098a35bc6b727de41c49628fc1092e033a7e0d3ef257641c235bd3ef27ae41c22f0c4ab0b7247ec35b84290bc21f9a7b8c68d09593c56009960e9d5f17849284195a92e41c40ca95289b2f03ac977419580ee020c7e08d97032a41b2725c46d08de17d411e873526a2159434692d29b2f392c03b8eaf003e020c7e095c108b2115c3ac84e7292e41c46cb8d952e3611f483993af09ea4eec78a8d0d027e195c07693e11ee242b49d384b70bb6503c83b89650f2640e417187d3059617343d38c1cae37392c03b8eaf003e020c7e095c108ae139ca4b9071275e3c5485a813f0cae03b442a93e11ee242b42b084b70bb650caae0c497090e033aad4c2492c39525eb749481a92a01b294ec55502ce46e428585892b52175c3c991b4832b5ba48388eaf091a12d40ca90ad02f2170494e850f08de00ac72588db112a570294ecc152e35065624684b50bb6146ca58894709ae08f4a4b96c121424a742b09693032a16bc4b29480a92f3abc7b8848d128e00749d5808f292d5c6e03f8e4aab8352eca4bd3d31e29305600f94969823142cae04c09981230444018c14abe703dcaf9571982f25012b8bc2d11fa15c561168014ae2717e400a571183825c3e44b89270aed5c361e380ab29e55c2e3cc87e4ac1b07ac15884592bf24ba296cc1eb25b20aacafc869128eb4ba49d987350eba087a8cfc5d50aaa146c4a3960d28ea00cc8cf506f8032230c46288a1130641ba103c019007907fe103800503fd5c263d09340a5035c2480192811c815c26b84908f048a39dab84c24704923942a56d5c9110e22d4a5652df85964b7ab82c49908b145ee38d917a989b31341de8c8c8e5f1cbc3948566ac630064b18528b9a1a4a2c7ab56d9896a12b2b6bc35b25355b561b3835904c944ae1609381052a44aab0ec17f0af536d600c8db4a9731b4ca5c560189663fda850c5612c1942562ef85612c39422e84596e92c024252845d08b09624282b4dc29d25d5586e26196f922df45bc9dd42dd85ba4492b02c5650ac64b2ab00c4b32141477689193b8995b16c42d9855f2dc11ece3c687b3195a4772aecc66726a14d562149354aaf7103c8c24c2b9002333a1e5c3d9079630aaaaec4bb09ad544607695d8a9ff0ebc93e4be3894e12a43d14bdf8e7e470c9fc4aed8ffa20045d74ae595ca2f7c573859917d52b965f18ae50b262bb25f1c5950b2e2f8aa6bc3bf07aa0f3c61e5173a30645ccb6b8c9aa92b12c46864841804211ec420543582c2022a9f7c4b31a19198633088fca29300641229148a773122c0158052a54b0914940c24d20391c760bb871ca3071f3cb6c50c78ffa5b52861c3c92a2142ee370961aa16f1b94b0043f38a060fca854c6e529fd1b2e37286ca9fe3005c94045cb8b963fc2127c14f049d17662ec9182a0eb0a54a6b504787225a6a807c09725493f3e208957a89cb158c2724f8182ba58126aec0491ab9375e6ff8dd6930f130c4c34f23802e525275fc003277136ce25593ee8d4342fc30d86a0994b1e642564c7998f23292686cdb31a1a01dc0364db39a1a01b424b8db29cbf17aca1a4db39d7e3434036955d215236cc03f8e5e9b6736cc8568d0d00da54ac79196e92176008c0418fcf01da409a6dad34f229e42da6d9cd0d00da36d46d984b70106021403f8fcf20ea397ca95845908ae3c8c3ac84e709ea005c32b8f810ac24e9ca9a90c7208e580c8a990c310c654cc45090b7201d5576aae8ebeae0748641639348ac47213442e555d9a1a01b46da8db308b2115cb1190ad2e06431cb828d0d00da36d46d986190bea4d0caae808520e95576686806d00fe397ca958f23002e5ba485d84b51b6a36cc90c82c710c621a4450895d2e0e3e042b29535208e42dcaae900f0da654cc8615707811e04e4a1b57039b6636d4686806d08b2115cb1190ad09ea14140429407248e41d4b8285f50c525c0ab82cdb31b6a3434036845908ae588c85696e9217601fc72f801f096a11b4287949701063f3ab81c5051a1a01b4a958f232dd2) (q (ReplayFast.packedGroup 6 0x4a43b986510f161044036478b864e0c943c583c119e11e2e1938325149a0ef452746518e5a1c840af806d0ca205843e5477382520654383863b07ae3574218843700da1e043b9878a8f1f12cc6eb478b80da10b43f78327064a100c3e0882d103a372c3c581b50b82297c5268a4f14c6258c9fc478b96ba2e7c52b813f17bd1dce0b597211bad105e0118415858e5312208c4072e4104a60ca87071bae0f5c09487810c76105c03687ef064e0c942088b5b16d62e0c9fc8969127212cc86144118fde0d9419383250656111441288351aba10445988b5916ba2d945b483f50f1a1ce4526857103561ed4564897920e601a420a8b4488230d94193832b0e86104459f8b77173e2edc1fa878d14be15c40d587b515b225e48398069082a2d52208c74306fa4fe45ef896712d2476449c841116662dec5b783f50f16293c2b887b48823430c09f877307ea2d0c2088b388ee7295c53184118b821044a81441780da1fbc19383250caa105c2228825105e35745dc8b7916ce2d045da878f08220fd41be93f914c22f7c4b381312a0d105e32a806d0fde0c9c1928b3516b62dac5c28b830f820ff440e837d27f2372c5288b8717be259c09c878f0822541a094c1950e0e375c1eb8417025219564198827170904a61eb8dd7032a1c1c20b83bb0c761fbc396872106c20d9419383250caa2d6c5b58b85170620b43e5881d0e7e4fe45bf8569170e259c4b891d9126a04a44b085d30b222b340d396a7033d19561dd87ef06c20d5c1938325104a20bc41a844917722de45b38bb517420f1c9fc8a6112ce07148ec896115b5105e1dd863b0fde0d841ab8327064a1ec43d78655104a20cc41a8449034e1dcc1e483db16f62dbc52781c5082e2b2a3b9cb5d16ca2a943b94655864e0c945ad83c916d51946193832524560c9c19283c307a62d621ebc709032b5614b9187310e420d8c1ab8329064e06546eb8cf71bee1bec37b8da304d61e1cb99824d1b8a0f5c30b8651241e1abc26986548ca335ec39087310c2e37dc6eb80771b1e00646d1824d06c60d8416f8d1d1ab651ac5a7865116a90f5e7018da306c60d841ab8329064a489410c96a91b1e0ae416f8d1d0582112c686843316910656ac29723032a550c37d83d7009233b46c3894d06330ad418c9634929b480400e8dd30e621c8430b8d7308b200641248603216211dc8a143d781020656b91819507ae12c46e943d7832a5614b9186c52e3a0d5c1b1826b06520c944a6821d0432180402a82b928de480400e824d07ae11fc23e8dbd27ae5c821ebc4b1064a0cac03683d7008a01040758017019634aa1ebc85710ba479c464869706060f4c1eb8a4c929b0d5c1b1826b0e621c84193832519ca185c22c847724020074a3884b11ae6180c8ae8b3b16be2dc442b885d00aa479c4648a590d2e0c0c1e387a5085a100c0364195ab0a5c8c36287310e421bdc4a680770106134c0ca973506ae0d84227836304d61cb43908329064e0c940f98995043a086402a82b90f8e34e467e87d31ad6093421891809a730d94195832706c22aac19297371a7e1ea469c8c59078e311269fc72d0e66361416c8d59290634fab9bc433087235620cac35706c2113c390836304d61cb41948365064e0c94195908b1aae5cdc10c805505722aac0ca87c71a7a04cc21a8d38ae77185cb9cc48508b1253637b97231bfa36841ab83632b0a09ac3628329064a01dc2698d1b2e6e265410e82191b1a180415c82c1129a36c2b9bc7310e425cd630b8458ae67117c1b1836500ee5102ac2c07f1bae12c4ac2807d1b315616b9186c52e6601fc02c930906520c946eb807b009235746de971f004644d4b9a94c510d20904464821924fe5612b9ac0591ba65c7c6b9824729895cceb16807f2a9e3442b98d62d1a215cbe39087310c2e3982b96cd8b1a653396952836306c20d5c1b28cf3048e3392b95c7a908662e12b94cda32dd25c9e2598d9cae471bcc6eb84b12e455c9615e897aae471bcc6eb96292e4312cc6e5571f86520c9c15e920f1a220b046c3494d8f5210cc4a68696ae3b12c46cc4d25858234949a7571b89124c6c346845708b2136c965571588260354429525191de13aa669c69327752b0614c971a95632b045588cd3155d2b069288ac710162b025f1cbe30b5d49464089250a82b1584a0a56fb883e0ec28adcca50b5d247e20f8823089d223e3cd915a8dc31b8c3709080874703642ca81831122223c48f88e30a261c4c1d155d5a2a65706899886caa2b12cc7a254fb826a5bea92cc173148d47de84395d5203d2e5e5cb903d053a400a5cbc2a305323fea5c9c7b529f61de2552d2590ba529562589090949312c472a47638ec607bc11c82888cb3292432c85710ad62952524cb97174215b4530476383de005232ccb9314ad07460e88a56818f031c1f783f100ad105e3c58597082e1d8a1d1c40f0745031e32c8389018e0d9c0ec8448848749642e841d194c6165c51641298ff62922063c0c72e2a4b140e840c78cb2031c0ec844c818f0e240638129064a57041b5843d23ee090a551caa3154947de062816ca3eb12bc2599054825304a40e891f50eb6031c8fb54f7acd2120a524c77312c7258ca7b41299492570420e8129024a5454063809f0aca0dac19293b3068d5c6e36682c3177d5c5606383890485594eb298d0d0282) (ReplayFast.packedGroup 6 0x51da13dc49d254d06560ca827a85b31774a6a4195ac5a01d40ca920106c60d9403e8036832b1cb43908329064e0c9498496a901020b6415680851bae0a246768d111aba0c2418392251ae60c546a196b71a565a94adf8194862b375c3968721064e0c94b538d29032b1f2c0ca806c85b30204b5482d9010a361c18a8d2900da0a7c6eb43159aba5aa4688930919da350cb5b93d31a550b6616c808527ae372a16cc0812d524c243968721064e0c942b482d900ae02146c383d700da0c64b1a87cb062a10121ebcd5d1a2233b41b0835706ca05540b28d43033634ac083817325650c666b980571bae01b42b4872d0e420c9c19287b10f962f3c5e5839b0666350c0a78d2a85b315a404096a90e5a1c841b08365056e1f2c042805500da34446ae8dd7012205043d88d430336496213dd72907ad096e8c196dd194106561538404825304a4149819505b2368c18c825b1ade0a7413d8d828633065416c83191ade096e0ca825b05b23684094829306520c94309821e86330b640ca8d990092368c0948293053a0a9c6c186b702be5cb4b0984450e110b6618c819502520a4c16c82a305320a946b68d711a6601dc6b9804902be015a16cc319032a04a41498dd705b235ea18cc3190cde04a41498329064a1c0433b821e8e030c649ea866f832a04a4149865586c60d5c1359634863307cc12d8129052658d41308df70532195212dc63b04b60c6432ac129032a0a4c1b183570caa1c1cb968d871ada0124b1a807b04d51956094819505260d8c1ab807f04d658d413d8d6c86330c640ca812905260d8c1ab82991ade58d432a826a86330654094829306c60d5c6eb8d7b2c6a01fc135425b832a04a4149825b1b46375c16cc2951b1e09ee03b8d3284b718ec0ca812905260a741518d832e5a34cc03b8706832b021418c812905260ca41938dd7032a35cc14e8d8706160a220cac081009104a609480750252065413d870104b509ee09487310e420d8c1b29201006e0c640ca87012e75065609483192c5a35cc0ca962d1a22480400e812905b20ab413d42d9832a480400e812906520c9c185828904f745346c3421d80464e7a0cac195043a099eb168dda84b7096cb97421d810a04a609480770252099c337827b0c020874b82878e84f70b64684866f19d2007c0ca8da30f5e19446c1805f10c6455c98f827b096635bc6ce94db2d4e36541cd8d3c8f5f0b643628da30cde33a40948d33132a0acc6ca878f0dfa422c3d48697129644cc684836106ca0c9c195808300aa355c55593d11a791e3e398872106c60d94900973b006d19be16c86559b464b14b9342d9825201fc16c8d1d05b21e3c1b18361032a1b141ab83650caa093400f84152cb1195667b82d98cde1e3c31d81950e0a099c1b1836105ce04a4362872d0e660d9419383250f5e07cc10e89950c021944b1a92010572007401b8485105e337c16c824d16a22d2c5a28b470c960f241de865516a920be4178cfb19ce33ac78e8daf12962304afd8696905f0934a6247af8c761c84398861709a61162337c1950e4e199433784588f1f099c09481950d8a0d8c1b0835706ca20bc3c786fd1bf6346c6798df7058e486400f94c510c621a467291e711920bfc10e89950c023634b1a86971b5e0ae41e18db08f1f04a43c7819509321c123c7c82f04ce04a40ca878f1272337c1b1836105ce2584328894d1a3a348c396872106c20d5c22587c70f5e342a4b0cd1d1a461cb4390836106ae34cc4ca82b31a0a112c3e38d0b048a5caa49cc3610e5a0654417826706c61c841ab8365127234dc1638d332cb238144bd899513a524e63c7882f06c60d840ca82e7025224e44bc894d81061cb4390836106ae0d9419383250656113c083816501a2140cb71493982521b1449c894d05fe0bf412295331b0210e40418d5292730654382478f86c21cb40ca87e7105e099c1b182e702521b141ab83650f1e37ec68d8cf31bfa0b1c90c886911920bfc26a842d12711e3e1b0872d032a099c1b182e70e420d5c1948327064a1e3c4b18d33052225841638d5b1c0a25ec90e89d3856635fc22587c71b6e1ea45c2497b88660acc6db496186c60d840ca82e712c634cc094826712c20acc4bcccf719fa1cb4390836106ae33ac22587c70f5d258e0948361032a099c1b182e70ca2258467d8cfd19ee339c78e88c1279a020c671496186c21cb40ca87e70d8a253417f82fd085a091426a89392a6636024a6c01f12f623023c7c12906c20d5c3c78083089d1e3e0ca812919be348c1b0872d0fce099c1b182e709aa24e469b8d330f1e341412282b3064e0c946858055086646023c7c21d055e19cc3c74939981224e401d89db13a6200c4ea493996ae2d244018b4c905f01fc09446519a6e369c9058d0884cf19441ab836304d6099c417832b0096448a417c1290ca20d5c1b18e6104d5194609486772a6619423d7c4330f52303a3c7cd231a3a1cb439087c71a1610cc3d4969719421fec64e478b8fe21fd460d465186c60d5c7308264825304a43c5865106c60d5c33f954f04d51e2eb168d99032a376c09482410d8a344416394c5003e008c6768773a61236f2328c12906c60d5caa7826b082319dc22c4129ac5a0f5c0948651082233b2328c78f258a372a208c24d048a374c9ea8d72825304a41ebd62d1b3104a6b1683d71bae))))) (q (q (q (ReplayFast.packedGroup 6 0x329e1c283ef0895304e055874307b60512607d1db2ab5302635c823b0d7d2556a07895497bf589483a4bcf859640fa5c5c4b31f8d2dee3b795e696d746e48b892d7234d2da62ac87930b1909ee07d850704f52d9e6628cc710123222249c4930c5a52625afc6030d2d13e627c8b5da55e557a5a1c76f0eda11b259cd2cb26d527b66668ccf1012323a45cd2d70c2607b422e8861a55e496a417c35d06b2068a411c0b306710e261c48b8a8d4b142cb1f46918832106c9074633848a00644c045e182aa52a224ac36706b209aa1a3c4b12aa903160628346885310740d143ff8baa467c9f684bd2845037e11b80de876b079472c434580561254029433d85461ada169c2a3048a1612154c8230fcd097e0bf950d1721048e4108b90819308bc59c826a813b4ba4a8e4095813a343414b8fbf05423ed40f5829300ae0254309844708ba087c12f875d019102561498057013a343414b8fbf05423ed419e8fdf055235946b482e91fe61bac04a8ff50e0e048c1698e9f01160b1ca738fd712ee122c92495271826183430a916709be1cd4b0c86932dfe038a169ceff05d20cf47ef8ff3012a3fd402b81eb00e20ed471e824d002e4ce47eb84c10062481400a82d32cfa038c23a96930c65048e149809d1a1a0a5c7df82a11f6a0cf47ef92752cf5025602b8fdf03d6485c34792331d3e022c93d82bd02463bfc0a7809482470e6402b812f0146048c4318881095e4b9c7f494d90b01048e02f9135003a3f5c00a848b25a612fc0918b5c867b0aa403f80571c7a01dc74f833d1dfe005ca998ff3049a512442a913324323fd434792331d825b9219ec057029e01dc74f82a903d654cc7f9833d24f64d043d096e52db23fd4a738fd6867b35946b4868f0d221a4c7fa94e71fae13f4a3e42a9867a0aa21a1cb9102fe023c9f9433d80fe38f402b84771aca35a4a99845908ae3fcc30a847d1fae4aeca9584b502da4cfca9a42a988ee35946b48fdf00ae484c22c84571fe6183423c8fd727a64aec9a1816d0d260ebc93d409d813a3efc14a8fb5055217f42c042a9813a3efc14a8fb529b63fa41548e9f00ee2d9a154c293013a3efc14a8fb529b63fa4174805905820aa419e8e3d0116015c0b28eff2e0e3fbc25b84771aca35a4a9984591fe611f47eb8b3f0632176c27894b10a3600d49a886ad0f5d0cf6a6d8b691fd10aa604e8fbf052a3ed4a6d8fe916ce02747df82c105260a547da807f00ae38f40b2801f1dfe005ca998ff3049a08e64309448846309cca85409d8526027402b816b2d1a55cc2c082392b7e3bfc02b816b1fd20aa422c84570eb23a7c6b28d6900fe38f419e834327761a4c11882bd2e0e3fbc25b916e86871d647da8d651ad23fcc30b9033293e17d41188fd7057a52c4b838fee867b007c02b812f1aca35a442b8855110244cc890950b22a23fbc1cc8ff52c361a3c30b85f9051d0aa61748497093e022a11cc0771fbe015c0b5967a84630a2c14681f107524d0a04ec26f07760a4c0f982a911722384a6d8fe916ae07acab98581046202741ac94d32b46537c19e8ff31c7a4894126838d07260e5411c8399068656fc77f43439aca35a400b950b1106260c30692e922ca3f5c28c9343090e153a11ccff3046207acab982e9051e0a241ff84a90d1e5a4c0b28ff505ce3bfc0338017002a580c07184751fad08c65ab81eb2ae61604174836d06ce08c414782890ec612a4255868f057a0b4ca74822f0472023402b8ff51d3e066c1a1812f286e038c7f784750b7217847eb87cf1fbe008c36c94a4846307ac1188b5f043d08c61cc94db1fd255cc2c080572b7e184c1f38eff1fe648940f4950b048208bc118823320da38f4441923101c6005c4c184a908ea45947eb409d85d20d1421483a52cae35946b48b5703d6015c30992e907ce027491289ed002910a61a294db1fd207acab9858104de0eec6b28d6905d20a3c14484a909561a3c15e882f00ae3fd409781651dfe023c5a18e9f05ce50dc2148fef0b72038c00a801d22a2218c434888112ba542c7e786130d4a1b4c7f94b4383d60a245ab8d651ad22d0c9744345a9b63fa45ab81eb1aca35a41748447043e0d145af828f0d221cd41448b6904d62d0ca99808a96874a540338b4296d301fc5b3c4af1fbd2d7e1f3805696bb038c237415982b241125adc4f508ad2d5e34983a924f12d4695793b4969f218c5a5c88102252d2625b855d09592d0e04e8014967f125cb754b3b8da60934a664b3986b20b9a555cbdb253e2e3a317c0350c5e11c2552c61b04f30b0c13c4a63898e15f21dac3b5246d274e252957890c3218402f48af915e41d220bc6d9082d260600f944910c245424bdc7930acd16067ab85812dd225ea2c2c6cd299916062588f508afb16042be858524b925ee2598f528af314242bc497984923ed24b1c0ab01e246b4a3c49618ae213b61ed80b309d925361c1873929f9252e1c8878692731e8408f93649263107c94c482f884e4cb23d7c55f0b5d1e3e06b80f48ea31d44a78411b823601a40ce438b8ea20e2c1a647418e761de2074c0e928b51c4e06a81ad194d094e3a381fb28e6094a276c741067223444288917130213b438987b48e030a5ca0e466fac5a5c821ebc3d702f205dc68a89311a010f5e68c8de302e624c46a44319896e59020ddd4bf03750c56193832b0ac2) (ReplayFast.packedGroup 6 0x264c4fe89d113f226e4112864d074627d40d4880708971c449fc89410c390e8e35585a2847707648a240f1828a0f8418d841f104a329c078837d07062772078c31b104a03c426a879b03db235438441ab8e7e02ac32689e681e31e643cd87890e5205141fb83f507c20eec18d841f104a329c11d844f06b60e340f680f10352264c5498a35035a0e8a0d4c1a9135227e40d5844a835306cc26840f18636107c412814507c20fd43cc87290f3608ec227835b03da0e345478b0513ea31940d480f0847705141dd83e107ea0fdc18d841f104a329c0d3823b18662a3c582873b13e91ed633f91a88477069c3c483bb04761ed454c8993100e15bc4a647b58f1213444ee89fd0e7e201c2b889610f6a27c44bf896b27f2192c31f89ef08a627da3b8d715119508ee0d387990f361e241dd823b09a227e43a0c6ad05023eda268c4d1161a30f439dc0d50be71cfc8e0423b8f321e6c394876114f22a644c98a93146a0c7440381ed28f2088411d85f312cd0e8e3c48771028a0fdc1fa83e107760c6c20f8825194e0e8c078844b14f22a644c98a4f0e7e201c06a864d21161dd48d08971048a4bda225c44b137227744fe864d0e7e201c2b88b92889703542258c3d09a3201c2b8894c81e305141fa83e10636107c4128ca718662a3c5b789f50156193406a80f087470e8c565444b8156258c07888070c9a2de2140d6c30e11051618d8825028a1e6c3cc8281095a1344384433b844e08ac525431781aa523a140c7990f361ac425641ed8d5a3edc9c58638828b0c6c20f8825194e0c5c8e88fff03b2072c667844b06ea07740d391eb085a0ec4b7087e70b221e5435681ed199a0a0430091b523da0cec3a08cc318a22af450e8b2719aa15c439d8743021602ac0a247418e8220641e683c9150520663e98d0d0f4e201c7be8b1902162ab23a0cabf1652309c6718a1e8e770f1c1e48abe86772e6c5b08bad11161d020f6c31b083e2094653831723a23ffc0ec81cb199e5b843f383b108960dd40ee81a723d61d940f6833b236a46ac39d8b6d159626e45bb8b59168e192c329c22b0ca51cee3b2822707461cec62f8c3b13f6301c01d831d01aa104c89e473b844e1d94326873b185a277461e803b01aa1ce48d787788e77194c4fa8993112627f2329c31d01aa4fd40788967015617ceb8a8a6a81e34fd48d680f087472bcc5858a3513522c3432683db14290cee34c83a306762bcc5858b07146a26a44a881fb127a2334a48433b8676089c3b286990be631b461d89fb180e254418e80d5103117ce34c85f3186a254439d95a68be71a6418e85f30ca5206620988d88ca7089c3b2869913ee27444a8841311aa250c2d388df0c0f03644f945f3863a089c3b293f512ce24ecb8a895118050e8e3b28acb13722ddc5b88b59168e1cfc31f831d04565c54ad2433b8c9a190c63641ed885a0c6c3e78825083e329c8f5831723a23ffc0d381dd03b2112c1ba96e10fce0ec42c881cb199e1e5434c8653103204a41d182bb01064854385948d03da235431d81f3044e103c18f87650b221dac2d3888f0be61cdc3088607117a035442988cb06760cdc0558ab8917b286c4ce8a0b1432224e40383db0fa5181e0c189e48747089c20786ab0d321e542618591083e20942258375034e47ac653876b025209bc148923b2442004c04192150b4e223c065870b291a18ec2f98607030627844f1899113d6042c1e683a28307103c18f876501aa237c1aa8943124a224c30e81830e2e042c2898a7c8c0f103c18f87650c0e035446f835511ae250c4b9889311ca18740c1871102160e841e493f5158d181e207831f0eca181c06c88df06aa235c4a1889311ca18740c1871102160e841e489a28c0f281c504899b0eb246c450245f3844e1d944a88943291e035406c89e112a224f449685f30c8607ec3a386069033103c18f8765117a20644a28a5f16aa270411580d5227e5c324a2c40f063e1d9431f8945131a292c06a822b17f925161e3810b1efe1bcca4048bd949a26dc5b288bd1689206614986c511161f4c35b8303118e26944a28a5f173e270440c810b0ae2304a4d2c74114ae26ec5a688bd845622f2445c3c7079229848da8a588e830a4c36287d30d6e201c18188c323ce1a5c68646538ca628b456c8ac915a226941e387d3142a201c31f8adb236a2b4a329c6530e82222c58e89b11646291405591b5078e2cbc2b881472a1d222e39f864d135e28f458b89ad078e46d405587d31a1a2c7c19c87a7028f23444458146935f26bc51f91b5148e50f483849af878e1f4c4038a15135e46d44d94a158e7e02ac4f3d1c327e91d0657e8af715f228cc8da95f715fd194e3218951127a24ec46689670ca61d0457e46538e8e07ec19b83c727ea2912140c7e70d5a0ec43ca85912dc233344f38b2715aa2bec5208b210ca607ec14049e793ce296c5b089bd174a02acb8680d52325279e4f38c2519a228546108ce3156d3096207831f19ca309455e8a1d044a0f1c085970d01aa350489f4ce583f6194c6728281133d33963b0840f063e03541408a73044a2ff699b93f493cf2ff46288a8313ce338e11288bc999b333461b89f918e22a4c5b98c6501aa1cfc055896301e2201c43c8c73119a1e448da833b03f631aa667c79d0fd2449c3f3856111a93336584879d0fd24ec489394010fcd)) (q (ReplayFast.packedGroup 6 0x8ac13a831f06f603d418b88d71156232c4a189251122188430e895b030a1c3438b802305820ce419b80af1096210c12a88f90a261192110c47514d2263c5398a6f06f603541108317128624949ee41ab88ea0c7c1d1840f035629a44c78a7714e60dec06a957b11ca235c110c22104ca0cea0d5c3a308ea18ec0d589a31322267c4cd957b045603644728227127e19cc4ad899c835718ec0d58a8714fe2a0c3c6825305020e8223ac7650ece2aa20d5c37b01aa103c31d831f07422afc556878d0e86090cabd8abd11ca19f40d588d687430354207831f04560c5c424894311c6187438883a087470c7c51d898b148228cc5188a470ece035c1bd822b081a55b48c2410b82160e8c23a8f0d0272413a23ac47502723c0c79a8f171d1634947944475a1023b344be90e8874711d425784b11cf240a484883a31db911d6257844b896241721c0cc3f08e90d561aa83811c523d6c7b98e911ece0e8e1228383803e531a1c0c381095e3daa1c0c383070212c47b04383895e3dda1c0c4b11c623a5c0108245298d0d567ae8f751f223e147498d251ed10d4e20f882503da1e6c3f381471262169c0ee831b0476134c37985510a960d463a7894a85931d9c1aa89230a2907b618d882503da051a15fcca519510aa6412841f0ed604a401686b1294d07b604181ec805b00b4037428187061dfc542425384a60e0c1c08a8523c62932129c76504560c5c4a1861d12b61c345408243208e2a12121c40f063e1d8440387792116259c4709715057e0e82113c765063e268c4c7898b134255ec206822b06fa55b20d4c0d5081a0c7c470888d01ea0e840c28aa905921d9cb8a4147904a0c6c0a2841f194e0fdc07981470e161c2435886ab0d661ab422783910ed604a40d4867511aa24c43cd84a1011601bc00885ff111e1d7c09493428357089452d41a9904a0c6c385841f089e0e441c687090d5a1a143b5812911aa24c43cd855d2595051e20f8825028e06a43f3879b0f325b0a0d4c31b083e209411d844f0722134c26a814711aa169c2a84147904a24c446a95c281e7107c412831b0396113c1ae80f30352051c1d841a98d621aac3f093c7033d03ce20f882501e61f9a078c0f10396107c18d8825089e0d740d487990356068c0cf806b278d06ae07887e101e506a61d887e7028f16a446a40f38f321e6c41295c30b5a12b2078c14507ee0fd41f083bb0636107c4128ca701e206a40798c3b16162a5c63b831d06f602aca8788cb028e1e6c3cc81ab180e03d43a08c708357209418d86b30502570a0a3d6e10fce301c3568c7101eb1d9439d40f383520c6c20f8825047605141fb83f507c20eec653839123c2069c0ee80f301ea1cdc38d874f0e9a0ec4b7087e70b1e034c2c88699028e03540d58a79187a30cc61a8c2f0ae202b448e8c310efe14c479e8641185906ae06a831b072247840ee814507ea0f841dd82270356090c46588d11276213c4ad822b18021c4c5ff424386f60ce48e380ab151906ae18d839123c2069c0a283f507c220940d5422786f60c743b28c611806471c115877083570eec321864104861ed411341478e9e1cdc5798b05146a2c34581837b0ae202ac0a391c681eb0c6c1c891e103ba03cc412894b208e478c31d867b01ea0d4c1a880d515e62b2c51a8b01160e02ac01d825281eb20941c8894b0cf618ec8f19047063647840d3841f03562d646168c35070200ec07a88771276254434c95c305521e6c3cc82808357090c11381ab0e8e1d0c637422786f62a2c1138c5a84870dec5278b71044f02ac8c994f283570dec113803b01ea5a6443c81fb119a2a4463780ab2a1d03ce412841f0356252c82391e30cf619b45b98c5d186e2c245498c7318d600ec0fd80ab01aa03ca0d5c7370e361d3c3f386ad18ca30dc5848c6306f6471c8c88712835303c418d841f104a08ec0a283e113f606a44fc86ad0cda0aa438d894a835320940a283e10636107c11d80f113f60e448f081dd13ea329c4ee89a907ea264c1fb89fd077606a42c885952df627cc38d852923c627c412189b8835305141f0831b083e209411d8ca713ba26a407889fb07ea264c1fb89fd0e860e448f081dd13ea15c40d489ef07761dac1d185290c0e06aa1d1c9fd132627d42b889dd0252163c06989f101663cec2a587950a3a038c1b9824320da26e2121c0b30e860de441188d1122e51ea0d5c74f0a52411c8f189f313ee26e4230861f124214520d4c5310a7a27cc4f880d90b2a02cc48e40f18636107c412823b028a0fdc1fa83e10776329c07883b12dc21f9c2c886990d5a0e8c0d381dd035627744c989fd13a227e44fa837d100e15c4115824313de1ed44dc81a90c9a112a121c64b04864fe20d5c76107760e0c0d587b509a233d453c8a93146a194c53544d18706134406a8af316122c043258a1489a30e0c2f98c3d18661ce4403857104861dda1d1c41f104a0c6c11d80f10fce1ab4b7083b1028a0fdc1fa83e10776329c2278375071a13441d181ab8ec206ac5ac8af314f230f45fc8c371866035439c8225082619340d488070e2a4cdc3ba41ab8ec20c740d58a99152628d45478a4f14d60cec32688072e2a259c9fc41ab8e7e0c743b080ab0672232c0d58b7315962d1c39dc22b2e2906ae39f80ab0672232c18e876103562c2460282252e291346356869913ba) (q (ReplayFast.packedGroup 6 0x13e696b84c708b2115c3068a630af213e2155c4b1055511ae37a91b924ea47f433483052c2e11aa447c0210aaa23d42eb900d02de143c02e91cb284d207e3b696168f230adc4b643238fba2382155c2ab0646223c45788bd259218047f98917293e564c74f885710aa3fd4450879105260ab4b188fbe8f2311ec02b94d9025e16048908fef098615542ea943288d71bd415b8167237247f428583050c1e182433486bb08d64abc2c68791103e1f1a48bc075064511ae2c49329259a11ac95748e5826e0d0a471c29b229923462ca94268afb0a6cb5c42ab89620c8c46882ab28320ad402b812f00ea223c0248d691d3e22bca6d92d729b2059c2c0928b1dfe023c09192e71fde221426188670afa457c86485d502de25d2155c88f0646238c4688075056a015c258812f056a008423d8ff31fea3a7c368861b273e22bc97088f929b2059c15e82cb1102160477f8fbf25ce0e6415548e3a60e2342470c021226623dc02f95d1219523565e187c686470c8c2588fc686470c8c37286eb1fe622f6b1488ae90a7155495f4323915e223c010847b117a0064424824510ae217442a89831142232442688f7120e12c48659427099e0c8c6b3809505fa0c0c115840b2c523fcc96495930c023fd4b18866303fe3efc1bf881528f21a3c4b38e1710a614447f748bd911e22bc01088bd11a212c446a939f049a4b2447e8601109a181a46ad3071fe523462588fb4917b223c45780390092132c45e84b11ad23ed47fa8ff729b64b5c45693071fe64b2430692af1ad217942d381a10b024a2c09781671dfe233e00b92e7226249c2466d2750a16059c45891b8917b22bc01c84cb0fde12c404a8fb529b6113454d93071fe61c2c1268bd517024a7c96448af895e593a456d2170115189631292210ab2155c95792cb0a121172455c69703fe0f4c1814893893a4eec22c879b274922462a9848f0aa1223e2588fd6870f0b0c1228295115d0d363ae8387069922361fd9508911708cc335918e8dcf1b9cafa4889a622116224dc565280d123e3ac927684c7123ca4d8e610936098c29593b88417059c93a855b01b9049e258909881cb0cccabf966081bb025c4b78127201e068c41780dd265603949be80cb25b6082a1f4d04507d2582a05fc6cd2e0502e605f8003017121e69f394010fd121de1c38215230d213e94c8ca50761212623d9148905711fca444823892e397a40cc5a9253111b625a848508de5aec2364801a54a425c126824920091f7e26987068f6b0fdc22447b381a214fc065433d854e0cf23d1c16b11111e760b68055080108f63b7823c8f2f1e3488490910da644323c6c78d211e1b1c849478d8d9a1b7c8854789895e44323bfc35d24c51de61fb8ffe8eeb12bc8144771a54601b23afc4b120fd1d4625790908e8f0a9404a47438dfa1f223a0c35f06d6112239dc41d01ba2ea239cc6cb210a42dc87b46cba1521b2c84d470d8e7e1c3238bc3b905211c5620487b28e271c4c16382c31d511c4e75982cb20751c461ae836d04d51c361be91d528f11ae61bf87768d67005ca8846438aae190a358c4ab27b11aae14b95f08d131d24411411b8386046a1ebc16f07ad1146015845087ab11f4a5c43cb87aa0f2a310c42d0c41187e400861e8d0b12dc7574493897e124a33dc391123d19ce2ea964a84a31d2c128449b8936115a32dc3e3127118be25f862e8ca71234b68464fa9a21f7a326c01729d908fe032823e814b228c05246438e56233a320d6370d1118868c196dc8c3f1b14b6d46078da257aa2ffc017242117ce00c92408b5b04c492745a7ad4e46f22b9c1412aa5152625a945e86f30a84a1240f386f203ca28ac17f0b01144e0ee844e87170e2ca5e8750877310943ce912705660ee2276c41b2c751346251831885c3106c170447586b645a2231c3570e421e1a21fc88122ae58aa207c8d90c390fd689988f72c650e8e3b6836b06de1dac16f86c28743002c0fe439f83ca0e76122884086f713141aac55f1ee10d4e152829f20750cee1ae91d2866f130c37887dd24d90c6e54483bd07a62a6218bc71f2cc50c360c5879486131f5c3d142c9804605e402e82a9a7364912140c35b069607a212acc09231e1ae2129c76d0ed2191a128c82b1295090e32d864f17d908f63b48548844f1fec6604221805608f431a41fb8256004c14841f9883a071422441ed88360c240d5c1d9245106a63cb87ca830b158426296b281e71d0c0fc8337115a03ca0c1c3f12349051e4b59478828b23344b49478821b15cc276410b89aa466a07ac38d061a1122079c2eb04a103c624f805281ab077441a8ffe815f035c429400d8636107c412823b194e05141fa800d0a0e034a006c14700f60d4c094876b083e05140a3843f03da129c41289310b4e1e6c3f386ad07021a6407996e1055216441fa83f723da158425581dd034e03c418f831b04760eec65382930d8a10b415c82b32d9a0d5408581ab073a035451d898b148228cc51880d704560dec13a941f0592023c0578463001903561cf839d08ea18ec18d810d044203545418abf155a267c1bd87430352090c4658abd066e19cc33e8ab703f6296a06ac63b063e0c6c11580d51322266c06c80f511be250c310895b08c226748d5899681eb0df41bc89a10cfa263206ac22b0c7603545438a7f04a60a040c140d581aa) (ReplayFast.packedGroup 6 0x181a50cca192016396c82181e50042370400c82952825286637595950dd63fec72394cf004221646e04291895e0a444cdc4b11db9261e42b88a12c611cfe148940b08be19240398eda86730a8c1508d0c828b1bac123948703fe198c181873f06fa0ce421c8144852312c422f829114320204155899b095e577c9f28d0d025e053c7cd817322c2218c432888111f608748869419130d28662588291133612bc22f902901020aac50c805700fa2a9c14993451cf241743008a098492282250cc14f1f3645844328983293e282e03e8e78930f56e482e4291895e2954258899b29ce261c0ad814f052212bcaef84cb221a34347cd8921267622b482e4987895e295425884af052248dcaef905d1a1a24844c34291a6760164265829102b6022a148d40b095e266c9a286012502015c1498a0b2b7e0a4425884af130f3e6c283824e85231b749408293141629544ba82930046531415e84b129ce042414980231cf2443400c8dc12dee281c347857b10aa0784a44816f02fe23dc14885bb22060ee44c346dd8dba1bac8484a0b8046282c37594c50582112a50ac2d12e2e449c35d4a0ba006394481e8a0983ca5bda4cdc4af2816266a503c903120e44cc4c19135269e212415e905d246640a2502ceb71c2a212475347178e2e1b0a1aac4c306a927ee2578edc93f312bc80149f7895e417a4fac4af212527ce010801701da21bc4ef49f189623ada4f7c2eb1815009e0088027292e0862437c86f1b75279607580b8933f4c1c88449158e825342324c64903e91bbe2ee93e68c9312c4983966487eb0dc41b5819b241107d60fa83f5086b12c4155899f086a279c221801b258a58a495d84ff137211dcb5b80ed13d647c499985d5222110d64cf82ab1366016404985030846067493a816701461a642b484cb0072022c174864906260adc68689eb02e604cc5218a39146e13ac21a86ef1229267e4d989e5004211ec1558443133e27844f390c110aa23dca13850f2c5213fc22e917b13ba44442e2871d10be27acab0911c93bb15542ea9577219240348da499f93ca2774b14899f00e23a0a4eec47b004227724f2c075136d277600c92750526140c211809302ce0aacb14909b222227ac8dc90c10b8a180442b885f2a7e447409985e528ca34324d7c0751d4d0fd625881f5055601244d789dd088626cc011847b0c6627844f289e7133242d442a898307ea241c26789eb02ae16ec2ad81a093d758a47d249e7ac523d1a4f2c0590996140c0b3927501262a9c14984c9229a2da48338d91277527460998a9e935f0aac22189d1136e01d44d789b3a58a26e24d7c9e113ba11ec01089b3135e0acc68649e1ac52426a4d7d0c110b226ba4eed629223527462658443136e01c44dc80752c5225b438386cb213609a4686824505422cf24dcd6291d0526deb148ee4936758a488d86cb20ce0e1c84d49b18b8a571a4d7c6d9048a533a4b0c961211610d435b49ad8aaa4efa4d4c37106d6066caf649a5858641d4a4e92c690bf217c860499fa58a384a221d6292039105e345934283eb12bc0fa41f7a80242b20fac4430556267c4cd84b103e9037606e805683eb012481484a1281207d403e909083eb115c27386011bd2268c82e81f50db207da0fac45709ce37a40fa81f7a21a1a3c0fb8863008e220445093af2c363cfc88180e520223434ab98f9a81cb006c15080e483ef008c9c991612206452c7cd41f5a2a60b1c4318869008e2324a6e8d0d2ae656fc7cd8f3f0262006c7a7808f017a07d40fb84169347008c895499f933e110a4d0c00b2cc1267e258899d80e23b72221c4af0886266e2589108888712bc221498f8bc2022a4bfc0970dff403c6d546d5a8163c6a221c2ab12fe25d44c784431315039609e80e4888712c400c847b0092265c221910d0daa440c8f880ed28163cfa36acde90092586a221c01908f61b54887940b08863cfca7c910288871bfc6f48023093a502c9dd85dd0f023cfc38d87d9107a42d422191a510aa34341fa8c46932f008c48189072266260c9c9916122be42d48818f9b02de42cc79f498f931e262a4c8d153058e5ab24c7c47b0962006484882450c6654842bd948b221a41740b9910328023e6a4bfc97512fe259e258896692ff0aac024897f131712c473c497f896211ec8488de91dba212442b898322ae241c4bf910d131e17144c5498f88f6212442b91571306241c4bf910d10aa23dc86586191bd2133ca3186c5221e263c3eb93ba931f24dc35d959b20b9262eb0d910292ff37a483a86d920ba133c2e2910327761314a074975896240a24b9c2c3280525be03a8e1492cf01d476e49638f562a1a4b0c4312ddd217e42f946292b70b6c1454951a73615ca4a6c141026a389a4a5c1370b0125160b782bd130d250615194b2874b0e9416b828c927f008ca63493b857a531249cc5cb1fd909e614b8278915f0a6c97542ab85564b14457482190424d82498c157013e4ef2492c5090c1e11721d5d45524a61edc75e858884ef01442234117873605fc9bf88631102455c13b8116818b0d3ca7780c50a02154a184d6f927760eac3dc830892470b0c002940292430b0414b891f873658e49a74277801609da213c427239e0b9a48bd709051d23869938112917b4aa413e42ab85565a3a455c603048e22aa334c247262d15e602388a12619)))) (q (q (ReplayFast.packedGroup 6 0x5fc70b8f4482f7093401082930dd60ba415d83bb02f6023c00b92711082217442a89830642232442688f7120e0bf418182230cc61194415840b0ec220541bf843b11e223cc46b89350a2217420bdc7411d1d02f60398dff02c201ec0278e211c2a02f4a6d92371a1a248472440bd811e01cc03d817b017a0fa468640ef84e601cc077844b02c2536c6868057052605f4160891e82fb058491b83f281df058402b829300e637fc03d804f13ce023c07783e91a1a04dc05e81cd088502f609b808f00e601ec7218e1519f2006c19981531cfe176427396af017a575474240ef809e279c047817b002e03bc753839f1d5903be077844282f7390c7248e15003607949a78023108d03be00b808f109209141ce863310ae21542bd832103ce078c02388a111ee05f40bd942f0eca187449e8943125a237c19880ef03fe02ec3a286049043179c1d547419c423c1ca908f1084e712c42578f9b0e82117c4108273055612bc0388edd0af345840b9967284e712c42578f9b04e6117c41082ab095e013c79f909100ea39e44cc8edc84e712c42578f9b05d2117c4108649055612bc02784cb0af209cc13ac8ad1cf23cfc9ef910c84e7117c32486eb0556013c48494bd025e3cfc047905d1cf2008400b824d119e21044ef827304ea4dcc42e490988be19240278e791e7e343482e96530736233a2bcc4af2052117c41086490c760ba425792810556132c48489af0566022c2bc801b011e281488693df1cf12816347895b03c2210473c49af88be192431d82e925021bac1558d0d143a286a484c4af0af2006c047905d073e39e2410c07b104124164849488904312c404084af1f3612bc410905d0af2023c73c9091002e0e7c814840f1a1a04dc1cd88cf133d208625787411cf242441f4882110bf01cc76e4821811e12bc6868137039a054c814910303d60ac43b3910d29ce267a3b3c4c324421a3c48b4741895e15e60278f3e839b091442482a10399112e9838ee4881f057ca5e43f3a60e419a1f4c15f2b010e8600d814305420ccc1d082a106664c32148c75b08b90736199857910ad071e00d8e5c82a7008c410404f852259fc027409b80e6054c21180970ab649d40b3807b0136071c0e680cb0b160fa49c282b125b65b5c9bd404f85225b4c258804e83b7547c7c083fb07e5013e0ed829124ea0a4c0b3845f081e0aac027879100ea2a9c9f28d0d03ea1d9c22589af0e823ab23b3cf6d1ec21d068dc8601130d112e01c93d110c621944408983147a2862027c1db081e37fc02782911b4a3de48fe91b908961b5696b88cd0c1a4abc2a28c1088970a4402791b90c02142c22f82ab004249d41498167200e07d48ae898710ae40fc44088a12b06024c75f8d0d276e4262207c1db009e0a4493a80a3010201cc7bc8eb723724c0c84c8b9110ca1b544c1909b2a3e527c10b900683b712c40ed432f842e5a0c97441db83b6117c155804f0522059c99d8e551c621e4403a8aa71a1a3854724813302e645841cd8b4e83b7013c03d80811491013e14896d309620ba4148927502ce117c6ff81db0556013caef92371a1a10c48fe850b23724b5c466860d042e03442a280990b1e4b345ae917f1b2235343a095ae809f117c0ed82ab009e0a4493a8293014607d4375824d2372180404981451ec240bc2e2882b120a242c48388811192260c1819271008a06c4a5a41459092215c0a2885c83b737fc197804f052249d414980731a3e46e430081db00720ba47538a05048a215c45081ff065a547a197c4b1009e00e414884cb05d20164045832f01f623320edc8cd03b62daa197c04f00720a4426582e900b2022c93a832f04de54849a782bb2266142c981890328ce40bc81b85c328c50cbe02780390522132c17480590116008493a850b260628cc19740d98c660362197c2e91ffa418c22585c310bd036600c944b048a5bdc42b88550af60c840f381e3114244cc47b81ff226a509c865832f058a1d9c06c840e88970aeca33906a809f12c4148844b146e28ec51f95df009e343422f82ab052238c44d880931cfd28fe22f82ab052207d48dc860126760a4493a82930146390c0498e7f0b8a5224482890b028b2284464884d028928ee1488167147607cc91b8a3100e2392251dc45f05560a440fa933b0dd6392472194512b06343404994cf1cfe23242e2890b291128de03d807309623852225c4b100b20ba42658a37058228ec2254a3d82e60e6c099811294770a4493a829300f638c49818e7f022e3434a8f83fb1f0128de02c82e90522132c51b844a809f47f402788cc946f059c03d8a37246e392251cd3930b8a44cc4819488946f01ec7248a33ab060fca518cea7246e3ab2225d33b01150fce98183f323de5792148d2f9089601d41484a2d895e266a50ccffd293e392239fc2b7296d112e99d84af14aa4d1430084af0e7e2864148844b242e12c473c910d049a181a225ca192bbe525422f84af0e7e286436e95df052201cc155844b052e12c473c824d290e230c46288c90a0e22044c1890b049e0114a4496531f3606b4adc4a1f9192521a50cd33b08be0a4403982ab095e1cfca0592810dba295450e8a1b143256fca4a4a19943a4d143008a1902ca015c149844b096240a473c89878042261c6e04a1d918a260c2589029293e39e250dd4cf2b7640a2303d0bf27d6) (q (ReplayFast.packedGroup 6 0x5f413a8081055609e425884af009e3cfc73c8203002e42d44cb80ed10aa1b9c8f8910f03ee440a13ac27902fa12c413984af01b2013c265845f0bfa0c7c42f82ab04ea3cfc73c90910dba343482e8021216a093414b8a1f10b90c7e0be827301b209e425884af0996016418f83218296022a18fc057246e39e484886dd05264174126893e84f312c4257899f01b108ae04f812c83ef1be419140d981b205f622f84790c9211ec25784b100f639e206cc17d095e03644b3417d81b212bc4cd8071095e12c473c80bd095e05f40fb845f01b2266c03982ab0962527cac98983120e1b9c36e910d221e133c2e293ad220507de06c845f0c9201cc51640d98962117c06c8649055612bc0fb8203809e443479f94e727be282c84841f782fa12bc258845f01b2192415580bd009e07dc10185e11e7e440c6869401066641740f2829b1416087600d96510492548a101d0912206268ca00905c83ef05f425784b108be036432482ab004602f40bc963d0b8a28e4431886510ce44cc8ab88fb1256240ca17859d099e18643e786c50d760af484885e105a23434b43905c82fb12bc4ba417baae607da06cc08101b105160a18d0c81b312c405e814b02f603640a2817d13ea564c4fc417d817a013ca73824d0dd6015c149893f13ee55cc68690351e9244340a1817c82f702f40a580d9028a015c1498751017a013c12686eb127e12bc82e8f3f2052281ca00801710925224881857b1d42215206cc0bd0296051402b829302f655cc6868751095e40a488480d9039b1804982417d802e21241228333039a215c005964682f71d440a284af20ba36d4814414580f659e205ec4b102f602f40a280751d2d05ee0bd8145009e117c0be82ab043a080c77893df1f51080e101845f02fa0aac0bd8dff028a09cc0278ef11a9a005c07691f11f424b5c190421d828a27ac139420388be05f415580bd02f600840a28273009e07d410e822b002e277c07693df10ae3d8c02388a1259209243c886011f060ccc05a800b040508ae77595931de508760be845f03ea0aac0bd8dff028a09cc0278f611de2353400d824929163e840c1c3212d5e2f0c864417d810202f60a280bd1ef105ee13992c5028a38c20bac23714290516258814482e31a3c93d414584e64b14139814502e205ec0be8131011e05d42b4896f0042277c4f9871d10ae2154023888111ee17fca13874909b213a4487891b0faa4c920bec131011e45844cc815310ca44cc73f88fb12060874a1586e71d0a143c4298e8682f705d40b8814504e6013c0bd807d1c4105ee027817b00ea3a3a0bdc04f22c2218c43291331102260c47d8903293e08743738f071e923d2ca6d9419111e343478895c91e8905d613992c5009e02f478d8171028a09cc9648e550042277c4f9871d27be21542739099213e23dc1aa94270a1e27720b8c145034e09cc22f81f502e201d403e817502f6385477289f30c264c2a0bdc999137105c60a281a708be07d405e8273009e3c6c84d96fd0c2626e422e84e713e505166ff80bd04e6117c155816101020514964817125ae18346d292af233905c603d92c90c02058402b829300e602044f881710d6e0fa481f8e55130e401a0b8c17b026e023c03d80811bfe054c72a90071b4a4264ac981710bb105ee040804f1e3505c6b57909e828b117c15582730102278405ec4b1017903be0c18bd4817b117c05e82ab05d209cc02784cb01de00e4010814529b63434218817b0dd6093496486010c0e05f407689df027a217442a885b1192213447b889b0602197c3319427038206e411587650a1e16ec2e2816f02e2022c9b88fa082fb3bc47a482e91a6a536c68692d700920aac26588ad06423c444d88f4482f709cca6d8d0d0042117c155817501da277c09e885510b623dc44d9427038206e428785bb0b8a05bcb148fa522225adc9b889b682eb09cc02789e6828b03bc010845f017a0aac139804f03ea1bac12692c90c0205d4686958312da0a4c0a289df10ae21744c18881114223244838303291206bc9928f612c623db20a2c1451e0d05d612686eb004210c40ba89df10ae217445088c9109a0de4180865f0cc63d846be822b02e105d60bd8f0682e300844ef8983120e522442a88f7284e215c44080ed049a023c09889f3119e3c8c18f932502ea05c49e4837d274505ee150814481df03bc13992c51c6103be13992c508be02f41558273009205f44d994db1a1a05ec07785790dd64b5c67c8e151cfe0c84742861b2a2609e47244321a5925abc1aa94c30a2e27720bdc04f02f505f622f80bd055609cc0fa863b02fa0c84077833100e239fc96489ad0bee4f2c98790c886634b1470a4321809e38840388e8e82fb013c2bc817ba58a3882077c5c5120a404205ec4b104e6058403d8dff017a01cc02b82931c62353474b80210bce46744f5943f094e12ac2ab92c90dd60934a73875316ba24fca628fa90bea17e47b682bd0e2d02f66ff827302c201ec174804f01de18ec375807300ae4b24149929f017a09340bd94db246e1834686817d026e233c5298a5d073646ac6c8882082fb3a3c49f8f1082f71bac05e824d0c7601ec174816100ae4b2494f860100e6069c2b4804f02f60fa4686817d011e005c09b933914a6073452e91ab206a088e080919c82fb09347478f0729ce00647a4857b0d1e) (ReplayFast.packedGroup 6 0x1014aff8c9b0ff6325a48bccaf19661fc465847eb98f6203c65847858f0a12b23c3c7eb0fca0d6438d8786921f1774ad94909894e5bc2198c2a50661174609a85d0920f1b4cacc4767a8021d9a39dc55712611c561e187148393072439d48f3853223ca1ffc49107fd237e39588de8fff202c3ff47fd901a1ff216cc4bd05b10c8e2ac8322891f1dbc24743d98956245a079c3d901e52416b8f819492071a3c4ad4653896a194a479c6cd15490ffea1883fe91bf1c8ca7f48db8abe2f8a46bd65b25b1235614e94ac91a30dbc1b582df103d233e1af836f04d50bb617689ef16fd13861558fd289bb1dac3cd873509c213742a744e389c61eba42cc15d109e09523d7c0e90a451afe27686be8b971ebc2e5885923163f6a447c5112c8a3a6a429ccc510a6331a446cc8917ca0bcc5ce48499016212242fd2970fea201c5db47af8f5e5a447f148598b8e16fc7ec45cb8b9e172c2e18fe48fef332466387f719110dce61f8dad06e50306060958e90a71fc4664418981c60052073c18901cd212640888171939211e65a8811196121065b388411996204c6464841901a202c4028c8a8fff205c3ff8ca08ffb1fcc4058c8e86370c6c53c8a87078629ea3c5cc1d0f16307a3f1d297156a2e7a3eac42b109d1f364f690c719961fdc64547b78f6e313463447b78f6e0f4c1e48c568f6f30cc1e18c408d7f302416f86be8c3f30e462983bd18e91016aff9175198a1ff464443cb8f6e10141e58c45078a316212dd18304b645cc30f8805193d1ede21694d70809039e0738c3f24451ebeaa089388473007c11c47858f420eca3bcc4310b8a1c321e6c0ed003e409a0bac17525710f0659e8b7500aa29741e383c1079a2d8c5c08bb1070a22323b2cb6314ba2ec40868b948e9306343f185b28e2f1c5c5bf43218642015a3a2c43304e51d060f28eb88e2f2e843fb8ba28e1b352c1814259922600cc61f82590f0a5032373c42d2c211b760b994fb00aa2b9a365c897112a220489991c88d1b236c44a4649858205e4a71463191924d2a303c3992345097e8278f2f1f160e6c047825e8c0b171caa845d182e62d3c8b0459b887216b228ac05515c5029600c80a48a2305e428a44fd925e166a274cd2d1a561cd2052c2452702545c43280a50079133e0af806c88f710e42e681bc8153079400d813f01da170401e8857124e22842bb80a9038d0646899937722be129c0c8447988721734644427384e64e02225c6b5122e12b20f4c3f1083607a416f43a1808e22841d044438d7a46dc16f443783e64d140518057253e085c5298a4d08a6034c386854714bd10d62e095c68817013cadf95df20aa407c00c96ab293d0fce287814301da10c445b81b9038243fc0b7859525f643c21bdc0731fbe03b400b8dd71bb217f47c88dbb25ea4044273816f21e2117497d837b0a2e4ba21cfc3f300d90e761ce839f1cd90fce4b095e11f850f768a08206873f0e7472782471c7d0e769529085049240020aec367231e46da066c15d01f6142c06685e728ba4b345b493b286ff2d5c9a1437da71213f21a5c5e528a50d2628b926686631ea41ee43238f6e4ed218fc50b255e428c25642758986155442985d70f821dbc92e424b849610dc181423fa6861f843d74221a8662154938421b930649c2101c88b044203c20fbd13311ee23448af41f5ac1224da0c8c16f25d903663479238817b008c89988f700be25148af404f809e03640c882b529b24c8405e419181b2013c3c8845f010207d431d8479017a156c0ab92c922f605f627f81a10bca23542c6409f83d60ac4130821b244a18441a5828106b20b9cafc928d28fd013e027847725760362027c04f03ee064403889f0809f117c06c817d00e602f40ab8057013e5a9c02794db047e064406c96290962426a027c17d00e6013c04f819108be07d42588e55213e401c00b935e809f064402784b11e35027e06c92c501b202f40ab805703225a9c2ad84cb2a5a022c10187cd098e4b5c25692c9041a005404f9247096236920c8c19101b202f4b53815708be015c0be807304ea536c18f823f8c764b2410b82130c624b5c2ad84ff257606842c685e50a8a150c3bc87c706920e5c391823f2ac90c7e06c80bd02ae09d491b94db08be05f403982ab00e2064402796290d9612c4686911b1d06419c7a395b70042216485a42758322117c06c817d00e607d431d84cb017a01c4964863104d21bac0ab80570526156c0278707096251445558a5d1756114c30d81a1172a3d242a280ad137d05f613a817c8323036496280d9017a055c02b82932d4e156c02784cb08be0c7c155808b0f9a131c25692210d1a080ca6d92d709620cc40c886eb06450cc62dd81a08647536cb53855b09fe4c1c4988df9276506466868431098e4884267890b121a232444e82ff057a44940b78191248a36ac09e809f1a6a491a101c0d9017a156c26581570116131c256868b2442015c22f8435057618ec964930f04050c7e06c952d017909e69c985c51e4109d696280d884e721a416096be83ef036496281f684074f2c86241f780b205f606c80bd02ae156c265919d011503660fb807d03ee12c4257899d0046117c0be827303ee01ec32482ab01b217f425884af21221b741018d0d147210c4881940120ba4d3c160829729c107de13a84b1095e01d476e802308be))) (q (ReplayFast.packedGroup 6 0x2cac3258b248407549c27a848b275e4b14924875900e200ac984829300aa080c9dc80f90a561144b0c9223002a1db42fa916701421cd444488df0bfa2112101c29309164ebc9629527249201c412082132d42124c2fa96190a4a07a40bc9041058e3cdc875813f0b822aba0f4c4b31d9903d687385c10901027630194608097040407292c5129201c424f8459258613d49d792c5068e03d414982a3054a0a6402b806d02aa223c0ce8b132bba012c129963515ae4ba417582f316ae2bc40f48b108097183402b81550096222c104920122462c943d780a1162a0dc4230809d16ae412a07ad2c5093e01c41a3845901ea18342128987167a2f6c32e824317de1504101498785720ac4422c06d096612867668845209d1096038849f08b213d4025888b04260824891805717b62fb43d780e117c22ba423081791d8503d6962849f068e116427a88890bf217d43d784b3219a406407a8247171e2e642308baa81eb01c4962849f08b212cc76681790bea17e4398872509ea1414025971301ea015c0708ae881eb09048668ecd2032008ca628d25082a0af482790eb24fa1aec1599399084a01b407a84a08fb70e148c34585972a26fc59e80ad00aa2972184d29f08b9046e1b880a081cb046c07283090912115c22c860f2c521e6425985848c4f5aa43134585a5fe40648768dcb21d60a8c12286270b0a3b32072d30701c91dee25990cc899f0a4c15284cf00ad0396080811b2c5212749d784590c02182422b84f501ca0c242599019219a43b46e68dcb1e5e0a8c122801900421e04348806d066607fc44f88a711ee21741428d9700790c26b14846881cb127422b84e708b218049d7962908d21dec2598601203243348768dcd1b963f6479790eb048a00847f880ed1f16081cb028857061203923bdc6cd096640648668fd91e5e09141c380211fe203b48278f8b040e55cc42b80e581ca01b2234c4b31cd10a16287852308d20d741b6861904ca1a1a08dc101050a046a240ccc519463124240966927f112860bc843116210a1689c807b00e24c24250845708b21824b7e9629068a12cc7ec90ed1b9a406476690eb02f21e049a182a30d9a0b1ca71842d050a4d5a08dc07b02360402315c86301cb011c45080e4823712cc25093af2c52115c27384590c025bf480c90cd1fb23cbc0388ecd00464e4c6928863209e011c44088a12022039408d8f8a89c712cc876434d82060d3402942858fb620f2093c1271989004e00984e2824f50843bd93f5197e0dd48c48c488203040409389af0202261c3158285222e444473f86eb049a26cc20790ad136e418c14b807307063b8a4dbd23702c259b24d9d1111cfe11fc02790dd205e01cc77186332a4212bc88a906312de440a4d8caab08b126be03d8986932f12a4b499202930f18ac080804f050a437488886eb130e39fc23f8e7f1fde121c9e98f45011603b44cb484588620b04139927f001221124d0c45908ae57bc2fa930e85070a1c14196950959267e974802b0eb2488c24d899d805614ac07191dc933714942958a0c932f115c501852b2679261e962966c8d23111434847bf89224cc23ccc4f525fe122431484bf20f218bc5a18529281a09941ab8341280e5c6c48446918f7e4d62315d6290c5519ae4d080b48c5759bc08043458056149429d84730cd60d12313c4c10912115c22c803108e2189c99e848f0a56183c31589852bb21a0e3c98525106e1e6426e84ac8c0f17948554341893a1e0498d8629097e1dbc28c86832df24e3496542858962040208dd57300d9040608096292cd50406b35908321e243bc36f90f5020243cc4ba90ad054a0a147ed811b0862406c3488247251e43bc3019083048e0a9436f91e711421a5c1bc81ff1e620f6c93a8167237201c494f8a5c850b01cc03d8ecf167639aa08dd083215a0a9436f8fdb0862046c76782c70c0e538c8288173056253647c6411ba10642b47ed843102360ac4038927517aa39ac9498f308237420c8568fdb20a20b0cadb8341118623147c6915713065b4c03891471e6239ac0028009049a48ba080d66b210643c487786df21ea25d4856811b2036091c30182850d2217a40b0807b00ae09a415d8ba7020251648b88f31069e4022348d0f121de406c3018247215a0a9436f8fdb08620c0c46191e711421a5c1bc81ff1e620f241ed81672372082c54a8a9f22f64d92142d08321de406c12390f1215a0a9436f84c700e601c47ed826908622cf41e08b8105760a1434893672441046e87890ad054a1b7c4c38ecf02363f6c0b0807b246e39ac828893f849a0e0a08dc2a50c0e41443479233056248dc93d94d9023624fc7c6460788620a94160897d05fe0d040b788c31f1a455c3039566930f37446e7807309f23f6c23b843100e239ac1268303118a260c02280eb01da2334798497582d60d2a4b7c4bf12cf04049104171873205c24adc7cb22ee4b524a2cb3d22da273249fc17315d124f6134839d176509463fd8b8104a22eba3c3c7ef1992570c8d9878710811ff63fe8c2b191918160bc904927361812447c179111e55cc7544939827a2a7a49ad70b0fca1e6c2564931889a258464448d9848a351a0c0c18111b124be163801f294924b666495c3191124868d98cc8923f2e045768bb292372abc63383c718911016aff8405123620544018cd89237) (q (ReplayFast.packedGroup 6 0x3a697f90f71bae376424385ef08b2115c306861509ea090c9a18ed3167643f4923940704ae03963d0927a80970394025822301d21b7c87d8dd31baa0d1c0b085e9259218341d540e9844607a402580e5081e133c03680e902c2015c96486010c1a085c1098425042239cc6778ced1041084612690fb1ba6375441040e983d211a4080804b03d2088c267821104be103c158923703d610245f2814b038601cc57485950b2e2f845f9801301d2449c3b1929a84bf012c07280732aaa133c1c1421183d211a4111804b081e01b426781e901ca040412f90ed21f61f243d8824d17622fc424a821122d60ac46298c9907a2187c561814b22f10e0e12684b31d9a0e0c827442596c629741e883db2add10260ea923684bf121c2f793d308b2115c30a84f504865c84aaa824d08b21854267840f04be0ac40f58321167a0f64467940724aa4e0a12fc24d08b2185430684cf06fe097c7458b3b1e6d0dfe46882570e69097e22c840f00da0dfc19084b304be3b321bfc2e304262d4c02a871314ba050c8754257897e491c3eb87930d7e20ea121d54b2d5206b2111c1e90096039412186df216e43ec736901d00e63b44aaa822327ae4342111c1611b6a088c829425385822502121c24301ca07a41ce82690096040424392bb08b2115c98787250e6217d4aaa84e30c8e17bc3c1852901ea2e6423985950b2630fc56b842b1279090e07281e9073a09a402581a70202095c26782430ad2058495d92c909fe179ca1f84770c022e5407a87a50ba655bc34b8933129e25ac49486630e7a1ae2121c4cf04ae138c3bd8269073a17bc07a824300da0dfc2828507069e2d8c1fe87b104a62ec21fed01906663cba1bfc06d073a09a40d3845d08ae2e54300917d08ee2ec43d88e692032174c49988ef00e651ec766837903ee227a121c5ef01ea09a41ce8b3d034e0eec0af83e900e6111452e8b8106fe090c2b88b9517620fac1fd8b7516c610241bb843b11e225ac43d9479175e14f42a08529136226fc5cc847d0f1d0dfe7349019209e36d47664257873a09a487d901d05462cf4aaa816100e654b41a58a5d03b63e3c03681371e65094e0d483c0848715b42b58a5d07fa2ec2104c45d04071c7cb7a41e980f6012a07ccd3306fd03d6134839d1739012e02580e5020203d424393d727a6116422b850501f21b7c87d8dd31baa3f7473690e71e6606b4076813f1da206de00f93e081f3121c22b850508b203e47f18d5f1aba022c0d6c4c100624cf4af793350a4a14ac2fa8683112103e6243845708b2022c28293d327ae121caa584c100625aa499e95ef266a14ac2fa93430d0639cc2e58f3901da266a07ac04b01ca040407a86df1fba555473690d1004237546e990fb25764b2427f85e508ee180407c92d729b6183403692af086230440db40f9a6663e3c736839d203a03e415180192182059ca328857021b01b4099953e81eb012c072810101ea12cc7ec92c91fc63f642f284ff257638e47ee824d1aba357c08692d729b6183403692af07560a94608805517ba3bec4a28b3d016253d45e4410d9fb23f8c2f293331c723f7412682691f622e745ca82a30ba60434499858524a103d602580e5020203d495d92c909fe11dc30081ad25ae1834a6d806d054a10c40f48167119a5a8c2a2943f18224b343c992af122a1f1a0f4c1b703d20934181956f118a1e944c1804501da34ac79c8d2d16a107a67398cef19da17942d392af2a8e161c44387a52b3906de87d8dd51cda3ccc2d380ed0b5a3e3a0d6c269073a07a41019333021a26fc0d981b7035a29745c08ad702d64a42086c5331732164c2ca8bb315ae10acb2a40f99cda3ccc80e8f8f0546193207ac04b01ca040407c847701ea141c259810c840709a41ce81e9173904369a286010146439c8668e69049a0434aef806d049e0a9421887711f1610dc0bb805515d22cf45ea841d0e22067a086d0e71cd209341349019172a0a8ca4f84eb167a215c42e891900aa479c45088c910a229740ff88ab04961a2207ac47701ea114c29f853d0966439c8668e691e5e09340768045142e288442a863f2c4103d608684770966117430090e7219a39a479780f5049a008485a80ed115a215c42e904f23ce232414c8697049625143d28055253e085c3b2410d84d20e7408684530a6e2e742e090e7013a4062086c39d04d211dc22e8b950c0207a45ce85c121ce43347348f2f2032008485a80ed0546215c42e894523ce228446480550d2e07fc125810d14b907a65ca852d0a8a150c5cc89bf175e136439e8b8d12d2244427780ed0b0a0a8c71f40f581ea439a07cc04b01ca116422b84f501f207a4456834709664334734904f08fa093414c89b083d309a41ce930f171e17e42fa87af17562e64230877a81f34ebcaaa84b301eb43347348f2f27be43aa025c0e500961b7c96283468097012c96289488143549c27a848b275e49249848493133e2222025c04b2a4e13d424593af24921d6401580e50202080c02b80f5277203e429584512c32488c00a85f526a202844448155050103d60259249091600ac7e0804b2492122c9d794f500ae549c27a92c500e24c2422f803901ca04043b785250a5203d40f48257041226744cf899702aa4e0c03682a5094217045f241e989164b14a93924900e200acb5081e90bea5c4c0bc80e11626) (ReplayFast.packedGroup 6 0x4004727908504d20e74301915d0d8e215c4d88ba723ce114c07442578bde393c6cd819500e63acc12184ff02c258a41d5952d257611747ba84770c1a05fc800839d003215ea05dc00b0175090e259908084471db4239421388fa509a108c5e5075506a69528b8e82930bbc64440a9897e18a434780a882371b7c18141198dbe046207ac32d0bfd02862a980a10aa10396098943681c320fc20f88368143136c3d7409d8dbe0272025c04b258a03d2025c0a10236040402580f5009e438c0709629009e399c80b824500324b2407282690dd611fc5c784530bca088c99985c51f120aac039961d1d8d038697980e525921834a6d8d0d25ae375c0278dc921c6399c957810d05561714415890d0b4e2274070410d82c2467207cc04f21b103d605080c30095039602790de81c356347c440c3809e59c2050c11b1bae040402580e500f602849eb96fd029244e410880f881434f5c06186eb215237e405040c389164ebc03d81492a4e1164015803908be030cb50834d0bea03d4b0c40c389164ebc03d81492a4e06dc22c80710056030c08682e3035212bc76e8fe920ba05e41608c1915e214ec07091dc8353122c22c95270eb2015ca5e8217042634349dc853b155e312448d83db0352331a072d3d701c9084636c878881cb0404025811b1bae039424484590c1e115c3cc82430422189c04542438912115c27a93af08b21824307921300e6090c36c910d223e40d47a48e010b7a17bc3488d0d069e0ce419981431789090eb3c84f5095e443c6f48edd205244343488239803e091419c8414844709a40938b9c8323015c458845c81cb046c02580e50dd65992072c1010096046c0728149090e115c22c8759275e022c99e824313363fdc74380ed1e950396243845709ea11643ac811b1bae012c0c886eb215237e488e84bf0c5e491c2f7824301ca4c3c8bd85f5288e110c21e83e9256e193a072c48708ae11643ac84f5248e501c30692e901ca0dfa0c8c191042312bc8874191890e115c22c87590bde090c0c88269024e2e742668b8e832317bc243845709ea11643ac93af0c1a12bc6f48e7922123cfc76e824d08fe005c4c08239221a0af41bf9247246105262de85c51fd1049e95294511d050476257905c823712c40254119854a22aa086d5272492122c468899e81f318eca9392490916117c01c93d3068a328c241890112e2049c3c085410cf24ee207ac5250a5231246518cc1198a51e432594f68187549c24581b724921d6403d80710c1a25dc91b82b1018603d40b68281023a49ec347899681eb48dc06182b10bfa046c07c40e988ba4d1c2c740a992124882036c2470c065bca025c101009643fc074806d0152434c0a4901f1fbe4b1499d90e91e6a170409f80711da65b3c1648f911a1a55cc4d19054815305247ef80711da605e4a9384e709164924962933b21d23cd42e0813f015244e41a290fd2e32218c4338927113624ac2bb81bd0b3a1e9437340a9a676549c245802b2492376487b96a1014217d4b8990fd2c321b4c0718525155e046458d406d8096040487f80e90292407c73780191fbe03d4869806d21d258a427f92c90bca43dc3009333293e3e4442b888120223cd493a816728ca0a4c086406da1a6407c73782450b8202a479a940b0a0e4d1487b8601293e216c44d819100da093cac68f90832356fc8fb840a81531704010901f00320914076813f007a215c42d88811142455c1d0889b202234340e08f912ae641548fb81e5015207f419a871504f903d66eb8dd9090e4f4c9eb845908ae3cd4874850501e905267ef81490322434c962933b21d23cd42e0813f00e23b4c1648d0d0bfa01c47c896cf1da506460c88fde83ef053c9b180dc836f00ac26f84db08a200520c8c0711da605e4b7e8dd9258a028499d90e921fa3cd42e09719058e219cb83889b1f22524c0c841499fbe39bc0a490d31fbe39bc6eb8dd9036e43a4a6d84ff06464b242f2806d26664ba42188f910aae304479a81e981da16b20dbd30721ee3f7c73785c1036e3cd4aef850700da093c7c884352b1a415444a88ad11ee42fc87e41b788fa008407693df216a409c87e885710aa216c7698047110223dc44d837b284e0fcc03641918bfa34320a4cdd71bb2121c9e993d708b2115c79a90e90c2a03d60d680ed027e06dc76940e980f6012c87f81011cde07a414980e90292434c07a962921d239bc8698021203e09146eb8dd904f61e049dd849d1e6a1cac394845908ae1a4430084e700da050c19983a103fe23e4452828510e6279497740f58bde39bc87b847d0042407cac9949f21fa215c42a8073114244cc47b8ed327022e44a1781f720aa3e4407a83e90d1e064431e806d06f23cd20a4d3d721d239bc80f81490912116422b86090eb212241228dd71bb209ec1a084f504863cd487e86911da6486403683a110c5052673781e9052609a487b8dd71bb2121c22c84570eb2090c9878ed30bea17dc59d864721fa1e0c25f862f236e0dca074c101009639bc0f4829321fe103c03682b120aa03a40a480731da60b0408b952d1f21052673781e9260e43a486982b120aa39bc87b847d049a103c036821110aa49c4022801701d63cd40ad9345086e085c09d81491f210846899934f00e63b4a074ce6f03d20a4c07441e980ae01cc097815b02963b4c79a83431f21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba426581ad051e11a40f582b1061e48dc190808b07d210240e981cf03860f642398373090e114422c8b7b0c2a4954a0387072706012c19a888c88e707ac25e84832bda16c492b852128e911a69eb828f035a121c9e989fb2cca11fc3ba84590c0211cc06782e9254a132ca24808b10ae12bc1f488a122123cfc1bc8d0c851f4f5c244845708b2183c3049213035a033c6ff82e908d20dcc25084bf0c521a3c4899079227648845a19447003a123c295852928161e6444987a10cee0af4a34828f05260acc9bc89fb072e017c21694e08943033c1b982e90996128402b808b02be27ec3ba8245067253343c444a1852627ec3c48373299a09143ba4469891237fc25e848316864eea0d6d3d709420ac40399217019e0ba426581ad0e0e11a4a9b804b0fde0cd42f88be5012a24c4ab984ce894306b4235c487134111a623483728507130414144698d8a1bb437590a92b0e44720d6c0cf27ae1304aa58dff05d2132c244807308b257bc99e84570c12183c3328667091e54dca9a81ad0a4a14ac3c9837300961374229c5cb10a510ae00b8980874f1f44497437385d2132c36286ed0095054695e805e81ff251c01a800f097a2d0ca0a8151074e03fc1b9442587360fd60b98b4b10c64e5c0048007117904ee09d8e5b1c7604cc716413b8276253471a41db83b649d21dbd05d07363e6a1c0c44d12c22802148d237265e4892067c0cf0522013c9eb875e861f50d491b4291819e12bc52a421d87ea0e0207cc29b2741033e06780f9094107de0278e6681f3033c25793d71315033e25780cf03ee0654258829101f202043c882ab1a1a013c796813d043a3e24b5b80751d8d087679687911a1a156c0ab94d9043a4f94187834f202e0ccc52682492c52437a148c73f01023434155804f21b211ac0b391b92da601d455393e51f123b1c049904d22f605cc099839b033a0edc51a42598ea645ec3e341f7819e12bc0ca84b127ae07da10ec509178616320fbc25900ea3b74884847f03ee40a40408fe927a63cfc4cc818d1f3507de12c910908fe01d476e801f097e00641248dc10af62154899829120ba07940408fe927a23e6c2f081f71a1a3cfc14d833304390a4621a80811f3605cc7f4418d897e121c228845916860632140c01f04f304cc0b99397087e218a0bec34f0a120a42067c075095e1094265828125761e44067804f09623b1c02790e1003e58a4964817d01020aac95d847704f210aa0bec79109fe58a42ad81570b1a05f49f28729279510ae04082ab009e3cb4b5b8f8884f3059c04993e5154e09e2140c04f05011096257819508490ffe2e2942c87eb055c2ad84e5097a146c2ea96c12846481c9f88db2870312f428d855507ea19cc2c283ff095a476c215838103360db4b494425a7ae12c476e93d7221a4f5c04085970bc23fa42d38453084a4c1c2344453890e4f5c04085970bc23fa42d3845908a61204234d10301da005c00f85c523e2239c23f813d2171114e2d380ed0bc2007c243845709ce4f5c9e990291a1a0ccc471813d0172417443682ad08d244cc82484528b2f4f5c2cb85a70b7b5adc7cd45a7a7ae4f4c79f4597a7ae3fa2277d6b71f3911ce00c80171e0d09e623982790da213bc47190668b2b006400b8f048133026496545938a4a4cf22c2c5d5295d15c61e58d0c8adb4ecc3c985868aa71f6441d453f8316581a111c76f044513be81a86d1203913ae288923489c7023c09b83331e45136e9d992e90a4e116222ac49d2596115226cc4590a7e117209dc14102761602267c4c10062121c9d78188899b0fe402b44a1809e12c473341f7897e053c12784a100ae1434255856106260c14a2686bd0c5a07da0c6d2e90c2a126a07bc0f70319128604b814f154e1bfa241c4bd281d0f6e3cf83da83f7183c965960524aa0ebc0fd43b387661e7c3c24481890e13c4a58803526a111ce83188e3205d11a625e8561168654d2229c01f205e37c47a283332776334c07683af01720a34b92886c831b063411f4451890e2d6a11fc4872d79063624484bd09e2146c2ef8b43006a08fc0c695f306e510ee4bc8ff2847f12f42ef851b23f645ba07bc4c301ee121c5a140f7890e18bc25f85df0a3652c43a4862d01ee08fca8c43f3897a0fca12cc4bf090e2d0c37a86292e3646dc12c427b897e121c22c84571686080c3ac930f04f610de243845708b252c41aa96c8886b0ab4b8b8aa7023e4882212d307090e12f428d845908ae2d0c30a84f51c95102e14e914c87e74fb428d85612142003c2dc86ef02590f6e3d084ac875711343e4926e87072eec02a8a6c855305042e082a886ff1b344c8437b848e180cab742a982f20aa4b8c434d8cee49221a2c2cb1e150d063d487ab21210cd62e485c322050a0625890d884bf1bac37290de831311bca51818884af1b4c39c40e181c23552080c04b0202090e8438243009e4f5c83f42438ea2421a080c2810202012c12b8243211612c47e193d7258a179427f92bb20f6393c999847700423dd412f8f170613404489890b484bf179427f93331eea4b1472793d720f6008495d84772c52421422e8d9b032a059c30395b124ea163c35b860d0bea0a4c184813304be0aec3229089103624da142d24d29750a0612b8243258a022a121c4b10096090a13dc72f280d095e080804b211612c403d825684bf) (ReplayFast.packedGroup 6 0x816a5591cb27ed02ee1538333017608121fed1cb2431012602483fc873b01241ce439f80920e7a48ac0491ea913a602484e892270124934477180921dc21a9c04906a51dce0248772920b01244824911809247da487c0492a8d243602490fc9217012487c49018092374a478c04919dd23be0248d4491cf01246ec48e380923732468c0491b9d22f60248fe0916301246ef48ab809234aa44ec0491b0d224e0248f32912301246f0488f80923772444c0491ba121ee0248d5e90a301246894845809243da41dc0491cdd20ae024901e90430124869481b809241523ecc04921e11f5e02490fe8f5f01247ef47a180923cd23cec04921111e6602490808f1f01246cd4789809243a23c3c0491b951e1602490e68f070124876477b809243923bcc0491fb51dd60248e6a8ecf0124786476580923cc23b1c0491e6d1d7e0248f2e8ea3012470d474980923ce239ec0491a591cbe0248efa8e4b012478b471d809243ca38ac0491ce11c4e02490ea8e230124880470d8092420a37fc0491f851bd60248f8e8ddf01247f146ed80923f62375c0491b111b9e0248eec8dcb01247b446d980923a4a368c0491f211afe0248f928d7b01247ae46b980923e32357c0491f151a460248f948d130124715468380923e12339c0491ee9199e02490848cbb0124736464f809243ba326c0491fb9191e02490fa8c8b01246ea463f8092391231ec049207518ce024904e8c4f012482546238092414230fc04920a5183e02490588ba701247dd45cf80923aa22e4c04920ad171602490d48b87012486745a780923ca22cbc0491cc5162e02490128b0b0124868457d809243322bdc04920f515c60248dbe8adb012486b4521809239a2280c0491ce513960248e3889bb012472744cf8092406a265c049200112c60249022895f012471f44a180923ec2247c0491ff1122e024901889130124781447f8092408223ac0491ae511ce0248d7488d70124745446980923b52229c0491d35112e0248ece88830124768442b80923a8a204c0491d990ffe0248ec287570124707437780923b4a1b9c0491dad0d360248eb286831f443c34335a4aa5b62176c2490c06010cb11866285bf3aacadb8eba823b0bb408e42ab9a762b72111c7ab075506de35b83412115030e2ad80c281bf536c15881eb24661a3ca6c844a813f536c15894d9013d030e0ab858a80a71404ad6404fa63a037cb8b4049809e030c03d805300920aac015c4bf240618b4015848b0446488c89c845908ae185424781b709364ebc4ce42c583d60ac43b342ab80a6013c25f92030c5a44e4b5040c381864b140274053809e4b14029428f915e22cc2be405380a6030a13bc27708b1014e0278071051e0aac16284af096244348488fe92206132c76e971902f2014c433810112560ffa107c247041d0b1603e804e85574ff4027428f80f6013a029c04f0916115c22c802b09961c1c1a6866500a614acb0c428787d2022a12fc68f05b65b3411b8902846b157448741f7848248920e1c40f011506a600b92650089060617482690351013e258804e823b070c5de40cf8de20402027c11d03ee04746ff80cf05d2132c0278dc9046a0604a6d92d71a1a0a1c86f825f2592093430692af051e3b1c187801f209a0a5ca63428f849a11fca6d8d0d009e37246ff8073055610c427f828f209a0a5c3bc870d21ba16ec2e782c5098a15b4871890f21c10b1614b824d2782364c46280050012260c91f428f856249d4a6c8f2d1f12544c38e90dc850f58a411a4181819e013c08e82351b86371c174901700320914b1490df04be4b24134847f0c020a1c76386332a42512c2bd90e1209a215c42e868f2b062284464884d1c2e0ce410081ff05fa0c0c32f90dd03ce078c1bb82c50302188a143c04f2c52437c23f825f202e091403982ab050e4384147904d052a58c445388a310ba242c46280452b7a5222147c04f0d1e560c4d68d0d06721de486e4287809e437c23f825f202e091417484cb0d320e1c383904d2b06343419c8779167a0f0486e8287135908d60279671023b4f5c08e9678841f079414a8d9283874f145e8411da7ae04720d6c24d085504760e181ad019e083c97f8487275e27ec00f811d1a4e21944c184af22123cfc00b923e841f070c0d68dff019e0ba4265820f254a121c22c8457261e17d4a58837313f6007c11a827b023a0c8416082932989083e0e181ad019e37fc174848908b2115c304860f275e114410784bf20f218bc5a1852b0a4a123cb8d94070f26224c3d091c505be0d6420d9189019e0ba4265808b03be01540af8570841f033c0d6848908b2182422b820f046b04743c483870ee9083e6ff86d906e6380425e916f268612ac37686d906e6447c3ec82d883a70b1c0e7c2c120d1070e9eb80310982552c6ff80cf05d2132ca9b83730386073c243818d275e114422c95ef267a115c8f2861525d2147c07193350a561494a038793002a083c26e87a1041a015c039816d0f3a54a4892958b046a1abc22084530095073e97f80310982552c6ff82e909961c1c02587ef126a121c9d7845108b257bc22b818925d24d4499a85fd0f2611d412d41c38062070c489846a8387033ca9b83731bfe132c23582e900e6130424484592bde4cf422b86090cce1994247862700961e4c29285cb126a214a0d6cdff019e)) (q (ReplayFast.packedGroup 6 0x1f6441082430f1204fc2e082c9290255cc2fe8a3683371164300890903365204259875f09161e144d98799229e0de2484c50509ea17f448487ef020212cc09486c50bfa520422c860d0ef6238c3cc8179248e4d8c21884ad12fa1ad4b0686329213172c2f8870b0b622422372d213019e292437287a10fb2208412187890fae04fc0bc847b2736457a372c5f10b96066ca4087c915310ade02c92c50dca4b44a0591fd08ee2a5c93a820b01160adc1568977246a0ad4a40886513060a04270864d293e1282140c01f050200648ae89710dea193c46a861e952f022c1058167152d1b969eb92c500b258a495d8ab508ee022c55b8791290225dc91a886513062ae455e86e512812af639788e50ef11b96a40801f2d6e0c4c489860504f21d2437286f902e92ae637396510b012ade2cb84e50d121dd40a98750956b13fc9629629259253644c793332aea1d4c2f2808b0f8e0ad48bd4ab382ca52024a8c95122bd135e09484d6955b12cc24545b18b620402555c24505f52aa64108a6f0af5110e121805910360b0448894c50d8a110a4fbc7c9089a422c4b09288867b0e7c542425da9020cf415284ca833755cc2598a82820b515c995819a805344a4014801104c234cc12e810485a327dc40d404f8d1e0b44156804e954b48345464aa19cb610c43e4844d1cfa171c37187a919323234379810a95330e7c2268a69191905d61568174952f01f49f28aa70f22139441d881f903e520254ac5c127b50b16162815f246d088623e822095271b7c49f4a67a072594206ac7a7029655cca4087c902860a942198ab314ce2b0c06a8aa0928f3f1c1e690988d5b440c8488fe91522443a354c6fb063100ce2468947006652c431684c31686146c2ed952506aa04a435686a90b665b045a491db0e6a041c2a5874f0aa1282e2e68a0a952303b40bc9049273657f2547d37524be4cca546c44d0f922a82545c6f309a12a2616093cc8447090c3d7948108621e2411187d6950b52043e4844d14d249ba541ca330f312a063bd90110d5d29fe047813117ad27ce15c94808b6329bc4f94153811e04c40a943498baa155426185b10692486a082d2c1020929f60bc92b094f71e64151848a92ef25244bb494b827a252a53cc6cb256129de03e85208f73050ca4045538f72154a4bdc97b24412186316886094e7206c1d083e9290129be36286e3020129ae2598632819f1fbc0674a698f521ec43c14a4f8532293a531c71f271d29863c1848b0db61ea45af48df89aa2e7a314c49909721bcc26b862911bd297e9ba868b0a11293e1608a4e91670a8c0f2965f11664ffa52dc4b31fe9296600f863b25023ecc7e280190c060a8c36f92712dee531442b885d03c20af48f388a111920a2c08c82b31f9529567de8fb31faa36d47e24a4f85fa2304462913313065c04a244a49ad161eba456d419115909563b186bf2d6e1c520aec25502ba395a523c255076221841b3918e948b28d48124a4382e64a0c9e84a419cf640ac51a905e89df13bc73d4a3f89663d2251ec01f014928ee0b981791f4528e6259890c946b007c51a437b8dbe0dea51bc81b134620aa1f7c585048e162a0e4c14f012e0fbc1f080cb03925562519c789146615f251ac2452a2e081a519c6331a4a122a516c4b30da1287e79e8f0f0dbe093450ec299298d286e2bc86ae9433500431989a305824d3c24588692dfa17f4464878529021b7c93f4421a38a10840964a17853209ca50ace491cce268c7214a0b88721e9cb884a0788721b8c324473b8ab612b434592210a121cec9234a0582d6536c9e5858c9407243438e847f0b92520446a86be903f1dd4257863f11aa1a22189c7750eca5adc35c430586aa1e44a6c83050626207cb57845d266655d42eb91b493f7180c14e963093f312cc84f495b8f26256a4fbc39b0ba127d69ce915e92ff130c2b0814f280225fa4f9c6db0ccd27c624481e50ecd27be1998c4493db12cc3af49eb89661f6227ec17909fa5c624f3c4b311cd095e34c8256929305cc4a449e5ab7e34324f0c4b31ef1277e25987ae93733e9485f8f88936f442485f90d8866b12d45a19363066926ce2be963d0ef51d769bc834f0eba11724d8d2e908b126be0aa948080c344b4030499f896e503a4ced5c10171266e25987a09333407483a861e932f133c83a862293230a9459d498b8d8a46fc02549318966090a494c4b310750bb600c82ec89b71dbc26d437b85460dea484c1a71261126e395849a8ca75a9c32948df890a24a2015d3090055014e2f2805287e7429c1f9404b85d2012a430c4ab12111c3e39688de8a1b1c8428642cf83de0b3a2b1c5630e1d1c8e5a18e4a8a131424430449b8e46126a1bec37d08b91c663c987c48a1b1c6438f871b0a1a4eca4c3c023003e38624c0d1b30fca1e6c2c346618c3619823c5c7cd272a1e2a41fc83d26aa20fa4bcd4ef079525de288877892e321143ec95a90da125ae21882a105f525a600c801f048a4dba4a6c4dd0ce65adc39242ab8776069c0b981330556303c1c1494982f21ae24a2c1a70cba25149f2808a928b055c0b3894485031af4257882b0502123a4a2c8932d6e1bd2372c7670c7e5adc372494190761e84b5b86d0927b122435e96b7095d24ce0b986d0925312d4b73947c92370b1c8a98919a57a5972212c133084919ae02388a10cd5) (q (ReplayFast.packedGroup 6 0x1b44168882082f705b402b93e5154e0c443ae95cd063645dc249417580fa01640b884b31281051601f802b00b201f44c79481028225fc2b084c3028a23c439e9209240e05bc2dd8174828b452c345948106aa130c21a82e9032a586c9a184572722117423b93b30c0212cc41d881b1056211414d8a088227127c8a5845706aa105a01fc2e9032a00ac2618059007e01f408981450f12238c35781712c3610dc0b99481009e15f48af863310c61dc421f4145812600aa089c1130d5e1484b5b875e822700ac26185d50aaa13fc86492071c2e55dc22e83550d1646d43a982350e6900fe02c8113007e141c05d403f8056044c2b082e9032a130c02c814511c614843af898f2c3610d421b801f01da005c8a5835529021e14319857d0d1611f49a1803f14ce115c22e88570a5a479c2ee85630f120a7c9748a60828b016455a411380724b1453b402b8056208ca958497022609e4097868d2dd2115c03f805709ea14140a2858102f604e42598efe82f70a4c7f28efd1f8a38ec4728b911f96218ca5e82b322ae3ecc77b8fbc828b01fc0bd84b31c7a0adc1a181451dfd0d0e00f95730bfa3bfc164cfbf014a3ed213cc113005654ac34696e904f2160403f843b059200aca9582790b025ba403f843b096638f41a18efe88773f9477e83431c7509e6015849708ae141427a96e9104654ac0bd8279059312cc7f742798056125ca9588232dd2115c27a850502f6580402c802b092e54ac41196e908ae13d4282817b00fe16fc13c82c902aa11347e380950f92343454d87ab24190b2624b845708b2024402b84b91c7a141427a84971ad2491c25685652c0a4d8c4d88ff308764a7c8c68a570a722a8a15bc9471de909e624b952b10465ba422b84f50a0a12cc0bd41c18f364eea0bdc4590c0212e47f68d631ac23bf47e29247095a3fa42b2960513621f147f38fb3048e006c4598fbd2ae63f2c226875d250a10cc4f741138056208ca95811302f60214b74807f038204fc09a84b31de1070613c81c1025e015c824886322ae0b24b5b82b71f3d0b26149812f1dde3c640998f1f297a0acc7828ef71e1d0adeb5b8a911eed09e670e81311c5905ee089802b104654ac0bd808500fe09e415b84b31e8a5adc7d042b79c3e3a047298e2f0b9a10e40b9887f25e909e6015952b00fe208c13c9049079a219c259889b1e9629f478d427989663a1c0bc8e5514f238c20bdc1130056208ca9580852dd201fc0bd8e7503833e5cb5b8f3a82f705ec15b8f432d6e3e7a0bdce7d1ca238b453e91211129044e015952b2dd2044c0e0817b027e54520bdcf3b2c1e01fc042817b215a39d4846905b0bfa03b452241c1822604bc01588232a56070409f8141010a01fc02b829309663884686801f2ae617f47a58f1b1e223c1c21c88d88383044c01596e9104654ac346807f038239e43568f3e838304bc02b8293092e1164300807f02f2016404888232a560704824886310ce479c44d827912c20b247a1813d0fa50b262e381bf01da3c64ae98f1e84f3015c149849708ae141427a807f104654acab985fd0592412443488c92a5609e478c8a891e1d09e6a958595209221944c1801f09722a440768d9f007a491c94093c7277507061498e5104f255cc55041138056208ca9584970936044c302868d0056208c2598e7f003e445c24b84570a0a13d422c952b0b9a12e46f78df121323d149238439002e03b425681c10aca581444c89b1100253aa346c0850055181625c8085096618147a583cd1d0d181622b84e7096617040bc860512c234340de87ab2e1d18160bc81552ae617f402b82930c0a007c1e68f111e361d0478346059caa29f43468a14893700acb7488232a56125c25c811309363cec8838de51bc639d400b808508ae116484684f50a0a180492384ad22061594b0286e313624a0481288b311da05ec82d449b904654ac042849b12c21b943028e788dcb05e482482b710ce3d0c44d8bcc8c0b1f242268e7d1ca2396c3d482a51549126e0aa95730bfa015c149849b04f239e224dc2b705933d0c8169061211603b451a42b7a092219c44d81790b8e29f40dd80ed1e3109e673e8e51140e391a0bac0ed0375044e03f802b80b20adc0158507275e4b0ca0593d308ee02ec524805902e21dc408989eb29021704259882110761b4416486050ba2090c3eb839b0df205d440d41718e7e022a089c9770f1215f43bd85210d5e1e14011904910c62194440898322ba122caef94810ee209e408981710c6502ee4c7824e80570adc01580bb14910c4e09c8122817700e405d8941062613ac43188810966054e540875e817702ec24384570a0a00e402c898f29021b940cd81410eca1f6446887b1031a126c3ae84cf22ee0a9c19981528dcb121c22b84e70ebe1e1c3bd80ed027a06348248049133902ee05d8a488927115c22e849d22f9054e5e58055150d02ee01c80bb128212cc0a940bb807201644c79481017627ac0cdc3cd133502ee3af87890afa1dec4d9801701da218ca7c8047114211dc23e845708b21e142738601242602ec245402b856e066cb3b8493227200acb50419b856e59dc15b819b0dca1cbc27087790b025b3c37646e582a61b9425987a110425b3c3684909826a1b9a372c7650b8615e435c41538ebe15f43bd81530d5d066e03e92c3093e1b94524819b0f42) (ReplayFast.packedGroup 6 0x19641fd849282170e743cc85210f0a122c83792fc817b024405480d500560414259802b0bbe130c03d875f0f0e1e642908785002e03dc2be847d044249c42558855017a4dda082c4ff0bb103561aa802b0bbe01ec01b8059093a429cb14940b08ae1164a2184f50a0a1824b0d84e911c623bc2b895ed011e04e406a40bdad9602f206ac16f275102a6015809100f60164054850701f6056ca05845d27a606448f9805701a6039c94f839d00260354a40917d29de15342f7810b14d216c45d840d58152502c015807b02b6141c07d8191073a015c22e929f00b2039c069815d07f619642f7810b020216c43d38bb0815300ac03d803700b202a407380d5005602a4082805901ce12cc0aec02b07d200dc3c3879904f628ca082c059005602a4073807b006e070c06a40e780f6179c27f816127ae1174966941b00ae4ca45b4858f2886155c073810512ce573a082c70b02b9039e18783a325d102a6015807b006e58a498380a901ab520405084b30ebe1dec4728520815301ec1f484b30ebe1e64290848b147a18ca050c4b30d5d00de015952d00b200dc26185df1bce42540c58561285248242da85170fc2024403d814b0642586ca00817b09b60c341ce8269057614141f58659150500de015952d23fe016401b80a111ce375c41087a10f1201ec040814b097e121c3178451031a20ec121845708b220ac00f8505048a491ca03960526c6211413487230c5a14a42218aa3050e1ee2050c037005647fc02c809100f6052c05087ef019e040436280a908ee121c2d3857b0b2e16141268a4f002e5124313885710ba0a1c91b91e711422324a4081190b1502a605087ef020204a436280cf005617bc0a5807b00b20c84149952d23fe115c22c84f50a0a180494f9667097e18bc5a1818d0e46185c1ce851f0a5214ac316843d03be11c40b780e7003a0e5c196937907d202a4247863f03fe453c91a40a9896628743cc40a1805601ec02c8321052654b48ff80a1093a121c2c28aa90af6165c49f80d4814300ac03d8059064254b48ff845708b213d428280a1020a035425f8b4302ea1cc4094889d01524c3a06ac5c3155215b42d3857d0af6189c2df80d4820b116408284bf168619bc0bad4072c0a4d8c3858860820b2aa42c5857b0b2e038e12282528143116422b814b2a5a4c1c2fe820d042e1c2ca4087c90b6229a45618c5307a20f1c64c8c7503ba07641a88327031a0282048c081005500de015952d23fe016401b87a10f1201ec040814b1076090c00b803f10360a1c91b94810eba20ac0a18333048a024452680cf04d10246a4087890fae1f244b1403fa69e36d4432882b13064c1c9388844806f12cc015952d23fe01643af807b0102052c19085210f320a4c00b8a6f006e033c3c292711526215c42e863323ce22844648287246e520408c848a806f00aca9691ff0ebe01ec290801701021e6402c83210526052c22f8037007e12743c292711526215c31991e7050e48dc5309480807f016419082930f32148422c803f0f0a4a7c126847d171d00fe22b84f508b21e1c471802308be4c1c2458a33048a24ec0fd4037805654b4040879902961e1c471870b093a4c1c9dd845914661cac2b292210d6a07ea015c03f005601640718091092e54ac41185db15160c64362812902ea00cc22b845906aa13d4282817b1352491c9a192e9231a00dc0828b8b053638dc7eb8fb91f5e4a94129429b804612cc77f82c91c79041622b84e7020a12cc7338f890cae3cb2082c4b3020a0a6c0b981350af21b2c23d8f4a853738c47b08db51ed9041678d8e552d6e3de201bc5f90986041401b828b0d860ee491d4037898600da0bac07f0123038c04889de828b165c34196b70b4d024602c803f0122022a09dd34327224eca048c0e3007e00ac9fe849f012204ec3b986830af620842b8961b02e6115c22c93af0b0a0d5427a850526864ba42d386df248e17d42c583ef25ea5b341518631110d04ee048849f01c6008c9d784b302271b44b4f87a08123038c0158355093e115c27a914b0d164ebc28284e9027e50042b0803f00b2279c089832b064e0d5c1b181952d3a024444e8dd7120a108409681f929020a64218838281c700fc0158059028a125ca958a8b063204a4071807f00665ba422b8fd506aa3fa46b18fe71c7613d42828b3f248e11f452c8a5481c7051424b802b063204a454585db104654ac01f805902ea00ccb74845706aa13d4282817b13522cfc134928104f2038c226896102da29445be813b08fa2aea13ccf2b1f0e5adc73240e38056016424b831908ae141427a81290bb605ec4d496e92a56038c7cd85791e7d038e01585db092e0c64094803f00b2115c27a850502f60d5422c96e92a5600cc3628a8b1046130c59f9343248e4a042fc8279056604141458037995a0b5428e80e3006e5c4a13cc02304f215e478c8a1f1c3909e60118f77143a3daa0bdc4c30ac2481c9d3417580fe051601f802b0986051443d8d5d0dda1bfc21b961b01264b142ea855509c2193439784e5002e088208dc2a50235051602c803f011600fc01593fd093e4b142be87890f324ebc50c8a1b0ebd00fe015804f007e1ebc43d968b06aa0ba40ca84ff219211743c889dd0f7a46d2027c4970d5100fe01584c3007e15a40a2835502ea52043b8817b28164f4c02794810966)))) (q (q (ReplayFast.packedGroup 6 0xe8e0fd93ba85b302140144205aa6600a20ddc02b14b506ce03f8028833729945de81b31385052e36b956a82571b2c23d40fd88fa4732052d369217d00a605280810051018e3b385a725be224a014c9df00c6029403e84b3005220ec0cd87d880c70294031873f2901018e031814113bd018e4ef84b3014a098401487d90b8205e403181bb01d603f404b91f281fb00a43ec81790b824124433889b037a218c440801f014a0164368819d2c9223848fa83bf055a28ba031c0a500fa24a402a814f00c6016400f84b30da200a40b993d10fb2067436588e10ae6218c43285c1182a00fc9f087d7124e23ec0de850f0f9e03ac1df83c315ca2bac2bb882d1052139c574854f0d3611dc9e984671041029609580a523fe016409580a50116053c04b80fd23e504ae25980290fb228b4015859100c624c407f8867125605fc19f81010e0e502c05240ff858e4864a02937f0d1201ec28840a5814a03fca40893100c612cc4ef82a900521f62052c0ff2902018c015807b096624c416387a1107602944c587d928761b440a5823910564bc40318b3b040903fe259806312620b1c07f812b05b21cbc2c080292e0e1de216cc12b0966018c49882c70f421b4405297070fb104ae07f84b3126255cc3d7807b00c600ac40d883b014a262c1c3840f1055044e36294cc81ff12cc0318931058e00ac02c802901fe55cc0aa82e3050e262c3d0881b10c604fc8ab8a7520ea1c1c983882a81ff12cc01481a700c624c44bb940510c622043d084b30052069c4bb93250da1018e0158a3880bf005c07693cf0bfd00a6052802b121a1ebc014881b0596017c41080ff00c61b442b0811310764fdc43193af08ae1e84273813f002e03b40954063804600ac48682cb02e6018c4318881275e4c943d0411380be2084015890d0052206c9fb886310d2455c4ae8113105601f41218907040b4c1c4224113903607cc975807d122103fe23b805f104200ac48680291036081424e884480bf121c07f8845014a1ebc9fe883b00562434014881b0596007c02f886912ba52c408986190ac21a8c35386cf0f9e0b643eb40ff814a1ebc9fe883b00562434014881b0596007c02f8867113621a44ae851b097a375c24894b10c321a9c3e781130ac20fcc16c85af02de1f5c2dd85732976520407f87a08227007c9d78112805300ac4738dd7005200d62788487090600d4a58845927764d42078d307047d00a6410802901e2098603e883a81e30e8c158802b121a02943d7930700ae21149ef847d0c361e848e6814f126500a60528059011602943d78243050e21a4464882107460ac40118029022655cca408431260e009e015890d04860b1c41088e72d12211438382570c36308c1808c91048207b401380f08053090c4738dd70056243402c84f70052211497c94e680530ac41308029088e182c308873524aa0eb493d43a3814a1ebc41583a310760ee4ab99481093e4cec961845900fa1e842738601048618ac14343b9874620ec05287af0da24cec2bc87a08747008c015890d014a1ebcac988450746502c08943a38056243405287af2b26211401188e71bae55cca4081412776502c24e8cd3075e1e8422b80ed0666139c4b480b9048621b4156913326260a3213fd3df2b261222095d157008e02e405b80d5011a002c13f8399078a26bc095425584aa22f20a2c14509c1054601181512cb903de165891927ed029604183a3096600ac48680f7108a4c1ca05882b0f420ee400f9219048a0294539886281ef03dc1dcc081048503de90c886511f642fc6eb80f710410e8e03d8928872f1234a5843518d8a0c421a1d52b1e350c8624694b10a3612d48c68320835f2b3c5c481af16f90c869f1846e862712d424694a3168611b4b75851928fa1c6c3948b572a6a0cd41ec4311892e0c62186c5f726850ade16386d3056d0b5653e939b27250b463f791b485931c1c08042c58d924b1a15bd1350c364d2214ec2ef03710a6e376864d09424f5cac984e0850f00ac4869219058e20ec7bd91350fb24ff4410427bad0a1402129c4f5272107ee38d8729075e3c5438d870e83bf1b1c35041dd96ae26c20ecc02b1d09062e03d871482f7445436b911682eb12cc1bb415d87760e6cae6899282b704fc48441398d9a0e1a073c82b01ce2082085d0b71219039e1228021040d0356023915727f502f612680bd000a364a05ec2c30da6093417e8d93118a00248f440a9848a00644c188a32a7a4302048c7072426184caf1403f82f22a548244037853a180c12483dd2c6100ae01b8083005500de0158091006e177c03d803f0f424c0ca05878901f6141c0ad808100ae034c0c8839d04d204e201fc091005600dc03d883b002e375c07b8821003e239c02c81052c361e24422847d007e20ac040824904865124052885710360e841439480807f02446eb802b006e03dc410807b10760b14040881b007e090a01bc037012200ac3ec80bd015203ec28393af02b601ec0c88477107620ac00c8970815302443d0803701221b4404787d9017a00ac02c807b107602a404080e6817b00dc04886d1005601ec05e940b0f4102f641d808f2c5202a61898788812300ac048807b0152177c06a8105017a141c27b80fb275e056c22e8191288a517423b805701a64a7c1ce8293065a1d6c30b92470bea5b3415e810b0273) (ReplayFast.packedGroup 6 0x17401587050d8a00fc1638113243221a443388c911360efc25980cb08725b1c1808293048a015c983812f289e3c1a065c03f243221944c1801f005201fc04b85db022600ac7d58f4b2d8a0ee409f80ed002e146c01e81fb21c5025e0898029026a05cc25986cb08f63a1c00f969f2a563d2a02ec097005201fc08981b12116173402e813502e612cc3658e5529763c6a02ec113034e15a40d880290336176c095805d2ae6278202ec9e1012e044c0d38569036200a40cd85db025601fc25b908b0b9a00fc01580592d8a15841dc81550a3639340e485b502de0174433889b03b2032c21691bb037a0d6c1c8813f068a1e2a0ecc7190f2613ea065c02b0362066c01485db0772044c0d38569025605540e4908b0b9a032c3e641c98b564f9c3ca40cb8052066c01581b10bb6044c0d385690256055404b908b0b9a0e2c20193e7153a04fc2598f1a812f044c0d38569036200a40cd85db025601fc84585cd007e00ac02c81652b7e577c02b81d904260ee48598097282a07242d583eb07ca1f3429a80ca842738947bc8f59075a3d920ecc0590056044c0d38569036200a40cd85db025656fc17181652116173401f813509662f3c53841cf81da02da0d8c029033612dc4b284b3005606c411f907e836300a40cd84b712ca01fc259803f0226395484d93df0685066e25980c92131049e36394a0819312cc0898029019201fc72a83cd06850326014807f022605e401f802b00b20b1ca0282a910ce24ac19f80c90fa6049c1719573036212cc0cd41b182260f34b838e3283370b8cadf8f4a824f00fc08982a902f25014433892b067e03243e9889b10c6455c014807f0b82049c26a81b1037a04bca5e84b3033506c601f8113055205e4a02886712560cfc3e982c70b22069c02c81b10bfa0ae40ce8add05ee2bc20d8c03f022605e4a0284b310ce24ac19f886322ae066e01f811305521f4c7439037079a41d47a595bf20d5049e01f8113055205e4a02886712560cfc06487d3058e00a403f85c10b22069c02c8aef033a20bc8dd84b302aa17f46058a71036227549f496d51d0e40dc1228b4c8193044c2e0803f02f25014433892b0b3a0aa4163802900fe164401581a700b217ac06482e315de0674259819b039e306437e8d0d0bfa09a40938b4c839f10b42f587cf0d8a0be434d9525107a2d3460b878104d9066e08981a70b2201640bc803f058e170401485eb005603241718aef105e5014433889b09fa143c03f81bd037e302c09780eb08524a1ca5e836d04ca2d340e78c1905ea066c2ba83f71839073e2f584d310661542064c0290bd600fc0898179280a219c44d82c700fe17042c8802b034e01640e795bf056655cc0ce8aef15ce12cc06481bd2a0204fc77840c985e60bdc5688b1b0dfa03220e7c113007e0aa49f741af892e084a095c1b713ed00fe16c803f005627e201fc0292a5604ac22f81d9003e00e4089802b0052016401f8271027e03b4b4f81af049a09140e784b7288607ecb628d5122de3e9a0fdc029092e12ac0148319025212dc2ed920702260ba4015805908ae084ca9a879303761e7c17188db2a3614ac0b7915f13ea219c2b7889b053a27620e7c02b22264c1c81841af822604ac0ec801f04e25a7c00b80ed007e073c015803d10aa44cc9a7915f226a05bc15e81af03f60b546fa8df320ca0e8c88942d5839e044c09581d904e2007cb4f80ed002e00f442a913322be06bc0fd816f005212dc2ed95ed2d8a158416a85b508ee06ec18c812904271164186845683f700ac089802914763eb43428fa6835f044c09581d904e203b400b801f007a2154899915f02de4d3c47b969f039e00e4174802b005218ec23e82130a1e07ec51d8d511f5a353c7b785db0b66125c188899f104a2cfc13481ae83f704ac0ec847d10aa44cc89a82bd22be05bc9a78857114209c401f802b00520b546fa8df320ca07ec24b84592ae62cfc30090ad06f240c216ac113005212dc2ed856114cd09c60158a3e807f073c09581d902260ba401581a7005201642c885c102f20f3401f90490786219c2f5889b29260b540ce8ef30ba21b74360827104de0b8c57742d5822607641e6802b0b8205e482488671136524c792812b2ae617f47898db51e11073e09581d9003e044c0158439039e05e41e6904905aa2544434812f026a3c944648ef32ae652f47898f0905820a5455541cf805628fc08985cd0fde04ac0ec813f01da27d445b8895113244cc4c191352ca211dc259816f05d200ac01481cf222a267c2ed95ed063204a49dd8704878700ac0899119079a3d321dfd52b005104ae259812b005207640158113222a0f34a958f48825700ac01484b70256259411f84b300564382095c4b30052176c015812b0772146c870412b896600ac7d48113025612cc015911e877312dcb62856122b61ac20ecc02900fe12cc0ec412b826a05cc09543ad803e102a102c24512d506ee2af8ca48227044c0418028822712cc08982d91f8d044e0898ff30376081404a8b3a840b06cc71e4113837606cc014820505b20eb42598e3d1f8e3ed47f78245012a044c26843ad8052128c98a859105b208140dd81b3005600a42598e3d1f8e3ed400f921900320914163809510c621a420a88a111921b1436b90b104020bec7fb8fbf03c210b42f5878112ca20f441f84a92b21)) (q (ReplayFast.packedGroup 6 0x218c1e2954480b702242c8800500560a9402d898b0ec6122408980c90e5d044e002807b02c21d4491b801f142e1d9a02dc005054a022402d8083000a00ac78086cd058e017ca1c851102263be202dc005054a0ba40448591005601640d3817900be3c2406e923705c63c4c160838317f60f1c03f805b1c4503760ab819d0a290226002802b00063d043af80851e320a940448efd019305e402f40898006020c3af4061800a00ac001806101923bf47a0875f010e387416980891e3103262c8802b01925ba44c5872f0ec608e403d875081930324065d6e90e490326b7480c581021cba030c005054e025c03080031e32030e00180850ebd018603081f32dd2027eb1492c527ae224c3a8827f0b4d01860158060812f00ac0bc805f00c3000c7a096e90ec5017e00282c72d690176a958f18804f000c0158fea800b0014001805f00560174848910d058e009c73c89692432218c4349157119241d482e809700c23fa204bc0ed040a279479f402780fe009a030c083004d017e042802680bb5ba40134029812e5c62013c02b000a000c3c4890d004e206c014886322ae41d445782430f225202014c029107600ac4868027269a206a014c003258a1e22013c0030f124b1401382ad04860a4c015890d00061e2441d8b3b2c522112013c0030f12009ca6c86d0804f000c3c492750f42023c002958300ae5204097816106661ebc013883b27a257042ff402780061e240b087af02e6001493a87a129020ccc0978109005624340f9805900fa090c163843106720aac0c394e3084e16ec12b8adf094a0312002c003005201743c480050f5e018415894d90da2009c14393d104c2090a013c05d0052000c3c48061056249d43d094d90da2023c91b812f03d600143d794db2902375c015805910c621a44328047110223244c18bc10fb20874410802300be20ec03e809f048610c401340618052017400287af00061e24a6d94810056243440d82cb018649d4a6c87a10da20e6c0b9806114fd030e02e802b0052243440d82cb000a1ebc001878929b6520402c8293056a0b8c1218431084a0a1c368886310d2055cab1915711921e8404587012b6e0bec09e839904ae09045369567208a129420e81ab1b51001602e802900061e24a6d9481005624342f3807b02c2020441d923700ae090c00f921910360a4c431804722ae468c355914707321b44002800b278614fc9b687a11316139ca65827280bb00a4042800300ba5ba4848405dadd2030c6868083005601fc04280031cf244347f49219058e10c443488c900ba44243cb94c880bb000c03f8e790056443490c88691192030c686805d01063fa421882c70192436425a8965221e1b5cb0a8301220609042a48446818701fc001808329b6577c2fe8fe91cf216f479f405d805601fc0648003018639e486c905d221a007c25a829700ba2cec88789652211030e065807f0192020c06e8431018638c47c48f6d003e58bc14b86c504e5030e06480cb010603742f183bb005601fc0ab95630ab6030c999938509ce02340898e671e5a438435995c12431044e32984b5091a2d0a06ec5811ad2194c7eb40cb82120eec00180cb20ba0edc04182971fd2594c1fa40cb8056074c03f80c9010a020c084805900560b8c06e8431019656d415540dd805601646b28fd7012a3efc10e81171fdd032e084805908620aac14b8e4929823c42064c07f08be021400180c90c7600acb74910d1cf242441fe89b6819354cc00196e92211025e434895d0dae0b1c963405d8dae1d12014c029105500fe99094f88053000cb749028800700a4042803f00ba0b1c0898029000612cc04b84b712ca032490c88691192032c68684310256037436994c881bb00a425b896500560372095c05d007e000c2598097005212dc4b280c92432219447d801f022642fc09a812b1f4904d6014809700ba000c25984b712ca032401f921910ca23ec85f813520ce267c6fb8df9035e5b1209ac003096600a404b84b712ca0174064803f2432044c0658d0d086221a446483512781032e01f80c92432219447d80cb08be42fc09a89b90bfa55cc80e89a320cd04d600f8113005204aeb4f952b1e8d032e01580290196037619090de819700fc064921910ca23ec0158b3b0526032cab8823f1371032e064801f022600ac014969f2a5608fc79640c9805201fc0158e8301920adc01f40c98642399a04bc4b3019200a404b807f1cfd025e259803f00ba0b1c08980c9243221a446480971f42032c88886d316760934149830100ae10c40aa8d0c8197032400184b3012e3e84014811300ba00fc0d3805912ca129c0658f4501da25a4983902e8197053c06e4097803e12cc014811301925a7ca958f44800712cc001803f00ba0b1c08980c90056445c0bd85cd087254047d081b31cfe486443488671192226cb63829300ae04bc0a788b701da3d12001c05d007e00a42ed807f012e0c64268952508ee12cc0018e8329ce399a001c477022600fc0158029003e48644328867130623ec44d9651019626e409a8173275611ec001911d24e2438a065c4770bb60ee428785270a661194ab48f2c812f00a403f805d0d8a025c06584b3005201fc2ed84b7007e0b1c089802b1d0e38c42e685610772146c733802322a6529443387cf1136546c0b794931a1a17f4ab98a148197) (q (ReplayFast.packedGroup 6 0x13ac43289830f2252040b38aa727ca00e42c88003275e502c23b8281053500fe04d80290b22001400180590192141c01f92c30102148405d816709ba13943c893e5154e207a064d52b0051026e01482e9007f141ca95800300b24b0c9e98521011651c4066809b03b500a601496e9007d025e2e386e31911016e071905e807f025c01f80290006016c07280c9010654cc7f340c9800603fc00280831f8a0b4c7d9405b812e00fc014800300b6032407280ff000a000c169810280b700fc014805b01cb020c013405b812e00fc014805b0006039407c81ad0207020c7e240f9800603fa072c029007e025c0728083000600a401f80f881ff020c07cc07f1c75039623b8005000600ac31d878d003e11f406e8083096a2d0c7e28d61049a26442288a1d1f9607747de40dd8006020c7ea40c98006020c7d94097810a00a201fc029010a00fa031d01d0bfa3e6201fc1790052016c002802b000600fc8498deb1bda125c22b84f50192018c85e8431054a025c983878d0c92538c82f82bd2c19025e0158003007e424c02d80290192018c85e8db90c0240ac04b807f1cf5018e2fe8062819300a402d802b000601fc27740638056000c03f95731cf603b4520403f805201fc01f8029092e115c2738db90c0205e402d80030192007c00b80ed2092018c431886510ce4c1c0238983113600f412080dd01f204f407286b681f303b400b801f000a000c05b81b9001603e481e86b705960a7c8ac40f98862039612690b881bb48dc09780b9065a4892064c003000a394472d82a501c9018e001904910d223240319003012e1ada031c00500061b3416382d324fe402a01fc029092e115c273805b000a000c01f8063003e005c07690492d6e21944c1803d01ba0324ab98f5f05a63dda064c05b002e03b400f8003209221944c1803d10d225744318005019240f41698ffa819305e4014805b000a0b2c16280c881bb4c1c2fe8f99049a3dda064d157000a0b2c84e805900560b8c001902d25022e5c80185eb0dfa017c06a86cd036a3062031c03f00b600140018e512e320b1c431806322ae38b42fe95731c825a6c723403f80fe00a602d85910056000c064803f0e261bb40bc802901ba1abc0a996b7110a1484433807d2e321e62014c003007e03243768179000a00ac389805b290204f407c93070f0a1b1c014807d0a42005c07694f9209211dc431886708ae11648f380471136139c30081b901720f4c1e78696805300ac00187130b221e6401482c881f35204001803f09161d740248005054e000c01f80c90dda05e4015871300b6164402c80f90c6603943cc807d055a29dc56f80ed105e589c4e240e58862017a06ec0050056000c38985e102aa52f4ab9848b14f64e84319403f8192016401f80dd0072022a06ec0c90b22037201fc0c90b2200fc06ec059258a4f5c55a8ab6807f016c00b80c90b2200fc02c879129022ad455e85808193032406e80e50102027e2c8800500561e7404f96290fa21b249eb8667294215ea072c07b0102137206ec0c9000602043cc40c98b2200ac00182e900f6032438980dd01860b22064c2e90b2200ac06480e501fe1f44b1482c881ff00144c4895f10d603fa072c02b0192016c0c586bf003e2e4443288e513065204a6d932308fd03762c8802b1316000c06e40c981921644015800301021c2408080e52a5a1e62072c00300f61644015898b2a5a037638983a70a4103262c8802b00061fbc04082c9013e0324a968712819301eca9680c3800a000c29082d3260e122a04fc02b00060b24b148798812f001415380ed209219ac4314063811e039202dc06300b5022601587630102027c397405b81121c94015876300b601f406287512092007c95d962927ae219423b88932c9a169a044c59100560ba4044803900c61d8c4c5812b125e1f4498382c88113016c03192c50ea1018eb74805a80c31bf490f405b80061d7c08980030ebe016c0418efc80b7000c002802b1e82030c78c921910c6455c1698f050ebe34bc698805b08623c7ca5e85fd025e3bbc091800b12e6125c59f8f0f0e56077202dc00300c21d7c064800300c21d7c02d8113000600140158f410d9a007c06e921905a621a450b8f0511923c3cb639237054a0fc478f4061800a00acb748763258a4aecb1493d70ea211dc44985a7130e4b9430d88ff017e21ac9c980c480b7016c030806303e65ba4962817d0f2204ac392406380c2016c002802b00b202243b184892c524b1427f92bb27ae224c3a8845d08ee169c4c3821700c64b94a6c830f11fe020443584ea81135ba4030c05b064a001401580030ebe34c424b845709ea0184042930701123c643c6807f1e3e38740ee801f142e3c3a030c05b00061d7c6dc94f5092e115c2c880592312040c041882f1dfa05e456689ab161e00ec089405b80b6018408b94db012e5ba4095c00500561d8c24482d30ea1025e03d896d00fe1cbc1498096822f000c3af80dd022701fc70e40dd800a000c0158f410d9a0b1c00f82d324323c144348a1711923c3c0fb830080c3000c03080cb8ebe03260428f1880c3016c3c880ca80b7000c02d94812dd23c7a02dc06100b60324062c0dd018a1c9206ec08501063bd2064c06101125ba40bc81a700b602242c880590e4a122415a807d27ca53643a8812f01ba067437384eb15ea) (ReplayFast.packedGroup 6 0xd488284d10d8a37b46f5801f2a664eec815899f00b500d600f803f004e00a41748013000a000c163921905a621a44648035204a35dc6bc80830d0a4eec7d9902d133e2e5c9e64035807e54cc013c0230052007c00980050056000c0138e7b1cee39d411f891b1cc9009e01f80230052007c009802b000600d4882910b0bb612dc11f952b21b63d040418017004e08842b084ee806b00a400f82e9002600140158003058e0b4c02c8b3b014a01245cb9025202a35dc6bc803480b3007c90c88691192001416982c705d2000c01580290f1a00fca958f3d01063f9cb5b927f00c642e2024c03f003e001405f861913220b1c05280490bfa2cec0118029000654ac02c827901b9016600f82e900460a4c32a8005053200fc01480130056000c11f831320b5012601f80290026000c8568397214900fe0118029003e0ba4002802b00060164389852105a6122c01f87851322070ca40403f803e00a401580030e26030c011c029003e004c002802b000601fc3bd871327fa1b34163857d0046246c8a994a50f0a218c43487cf23ce25749c3861900921e0c2ee8781007e50e420a842d048220e49a389d2807f01fc014800300261dec9fe857d000a00ac389801f05d2246c01f87848093007c001802905d201ec03f86ed000a00ac38980130ef64ff42be915310d2232448d8785058e4f3401fd6fd14f500a6b74803f005215542ea948102d6068201fc029020a5ba4024803f0052024c00f800500560164b1492c5047e2ad40a2837f09c90126b74801f000a00fc36682c7243221a4464927f13220124b14864c80930414014403fadd200a4049802b00b200fa014d6e9002600a496287748053007c0098005005242b402489912dd258a43274049802600ac02e4029802600ac02e94db003e004c00282d32dd2133a00fc02900fa004c00f96e90e1900a600f80bb09fe007c962807d003e012400980290bce178c3bc87750c9e02248aa9235059625243118157154d022603e8049003e004c43288fb217e4f5c2e1402980fa012400f8013266600a43ba86b90c9e02043bc897727a2218c432888111f64c9485f876525a2170a03ec01f2dd2007c049805900fa041496286ff156a253203ec01f0126026c04494db056a01f404094d9290258a404f88928113022400f96290189026e044863b0136031600f84ff08ba1e4412c90c88137001401580890c761c0c024809b0c361b1c22f801f0baa0164a6d82b500fa0204b4494d929022fb44d4829f02a20af4062863f2462190c46b40c58092026c00f94db290218ec03e8081056a5364062800502a20af430d845f00565a2404487030d8e2fb414f85d500b226a499093df0192174c28b88d6818b012404d861b003e024c06287510dce05cc07e4089803e175402c80bb01120ad403e808129b226a4066409f8cba193404f86f4819b065404d801f0baa012402c92bb09fe4b2423b832325d2145c06489450c99032601180050d8e186c97291cd11fa05bc4ae92cf0b65022600f809300b2022408292c5156a24f42504089813602ec066801f0aaa1e8c0298093069e032404440cd803e032e30092c8819352041998005054e012400f8059051e032404082ad178e45ec81986170bf22ad49a040c98092007c002861f12b24b1431f40bbac52007a04fc137011e03b49e88a4310c6011c44085ff077a29fa04dc09b013e007c04980bb010a007c02c92c5156a051205dc0810135027e00f802b00b20654040821c8137007c01493d70af5012600f80130056012402ed6e90e39012600f802b00b2024c014803f820a4b1455a825480535ba400fc02b0006007c38980852125007e014801f000601fc0428e508053007c014803f010a1ada01fc01f0026000c01f8085211900fe01f801f034e00a400184b7010a012426889650e8611340db8961013649bc09e805c8137001400182a72a66400a024c01f010a000c847803f005654ac78c832127be41f200fc03f00520014009802b000606543cc877b11c6026c24580490f0a027c00f8959081615f401a8632813f000c53b4049800629dc001809b0916238c009877b000a00ac00f840b0c66012401a857c8093000c002809b0916007c2058633055a520415388e3034e00ac22f805727761274a058cd30e52115c3af804902da1d7416780ed075e18e44e2828d0a820c2c18386868137000c04d857d0006238c009877b000a4c1c3c28a7727be03dc0a8875f0c660af427b88d68137000c009877b005603c201fc003007e021400181028053000c014809b010a040a04dc029000600fe3cc80810dd900a60018029007201fc53b87988053000c01f8059034e00a400f898f02aa55cc0028003010a52f4801840b207900a600180290d5e02147bb4029800600a401fce51010a1482014c1a700520164a9581708053000cb5b80ca802700a4a95809b05d200fc01c80290056000c02c80130e26099c44785030116108c2f38b6b03b5004e015809b05d2164401f898b125e1f440808709059200a401c805901861e0428185e5011603ec3df95e90026153204dc0292a5600a4001809b0f32027c35785070e7e093a04fc02b00061c4c01f802902fe502c9e987850afa186c07e409b807e027c01485030846059c2c8802b0f2202049f28aa70136280c45e409b8052140c211803f0102))))) (q (q (q (ReplayFast.packedGroup 6 0x12340b9845708b201b4a95846d261e076c294852b0bea03b44e0864b1379060604296e9000a0394078821d02fe1264a0586cd2776115c0ed84e7010605cc05a8387038606f4ab9899f04da3fc40ab412380724b14259800480db0ba401c818104d202a426a8b3700aa23145c48a53036a0c0a020c01900420056218926100810006366863b0c3623cc00092e3057a0054036860108be1a64174845d02460ac40f58995246e111c13b968928fe57e410f88cf06fa0f9c9ad41239b7206da036c61b0d9a000497192e511fa213400a88f30c76117c34c865f0482093417582ef0966001496b812329b60ac4912968917a649d48d240158d9a186c00092e511fa21343348117002a197c3008db8802b045c126806c800323cc30d863b08be1b3400e8021002a000408b806d80fe0622000c0010012091c30188a900d9005600a8123836e01fc0914015a4021b3434c82b103d65a2400a818b0336125c066419b80fe01620c5c2b105d22f6465582a50e0e01fc0cd818b08ae137c0ee427b853202f2087d53308d904263aa871881df1fbc36485c70fa22482068c7a70b9a1b8c23c8aaf07f2331a04cc29b01310226044870c81330aac00f407d84d20e7438589be803f59dc27f80ef290259dc0b5834b02121a2400f81310ea2115c22e967701de5204ac1863f02d6536c25784dd107614048d5843901321634b2196810aaa15643ba849d00fa121c523871481331174b3b816b00ae536c25788f128e21e943dd83fb06f6034404c865c803f0424344845708ba03bca40967702d6015c26e883b003e1dd42aa858d0f820fdc28091ab0dc610e454f410988ae03bca40967702d6015c26e90c50d4a4ccc3e083fb07ee1d442a28501087227fa00fc59108ae117407794812cee05ac02b84dd107604240bb810f04f651942c7850123560fdc00f427b90761374537845708ba59dc0b594db093a09a41ce8a5d0bca46aa087c83b09ba29bc22e86012cee03bca4095830c7e05aca6d84af05461d44487801b110e44bc2db88a7116a225407490b1263e16eca9d40ef853651c447880cd054212bc07784c72cee22e432e883b055a137436f92d709fe117430692af2a720d4c30083bb05521d4409e873b0d122454047827b110e043c487816f069109eeb3b85b711d61a5c198827a85530a6c0779677019a23c4a3882a1095e4b5c27f845d0c1a4abc27c84c7063e14b460840ef8536033403a829b09ba10c438a82a1095e59dc96b88f128e220ec15286cd055249cc22e87070c02183495780ef1186479c34b87a50f52161c28085d7059103be32e84dd0e2a1b34152967725ae576c08d863f04820ac491b922524ea03ba154c29b09fe59da06ac2c322ae248c06a42a7aa9615c2150c2a70542140c96180cd0776059c93a957d01260a4c03a86890eea1374218829d0a064b0c26e81f3107629bc181940b07390a860f983bb0eba0aa415684dd05421d44199813d054e07ccb148269073a293402a8b30855b0aa4155c07501990aa696282a7acee0a6e0388058833b05ec0e9808f2902252c02c80cd01da056c0ce901102ee220c8978871112a17fcaeb843107a60ef41e7809b27ca0ad457589a715c20a6c8bf40b9ab5601ba05ac333027a006c150824501da02d405c81fd10e6002442d803c816b03b445288a710e6217405a8007040d0a162e0901102ee0a1214ec13302ee230c46388811136044491e95d6853707ac06d8389020e0e4c916428f886209142f98303119221d2143d24b07ee565a001c00305bd0a060018a3084ff000c68e42798006347a139c0031a3109c60018e1484db000c74a42618006214212cc003059909560018ec68473000c75b422180063a7a10ec0031d69084e0018e0a83f7000c74741f7800633fa0edc0031d1907660018ec883a7000c36c41cf800634020e1c0031d7506f60018eaa836f000c2e741b380063a220d8c0031a1d06be0018ec4835b000c708419b800638320c5c00319c106260018e06830f000c74b417f80063b6a0bec0031dc105ee001846a82f3000c76f4175800611a20b9c0031d3905c6001845282b7000c225415780063b620a9c0031dc505460018eb0829f000c74c414580063b2a09ac0031dcd04ae00184408247000c7044117800610aa089c0031d4d042e0018ea48207000c77440ff80063ab207ec0031dc903ee001840881f3000c68540f78006337a078c0031a2d03960018d1481c7000cb9840dd80060ffa066c003075503260018376818b000c68d40c38006348a05fc00306e502ee0018d20814b000c683409f8006340a04dc0030699025e12386d3060502264cb871c80fb1b5c4d2407b8da6042a031c05f108a1b8c333405f8dd21b6c121405d8d1e385a02cc00306ee4b1402c405b80060166259840880930a4c1528ab300ad00fe00b81ce806300c42608487031100d600181748057056c35781310ebd00a651187f11441009e34c84390fa2171c49640238d3216442e38340803f10e404b401380063b72002c003000a01c403f8408800b000c29080771c21000e0018005003e00a4011803f004e00d400982a32a663902009c01f006a000c0118029007e009c25180131cea020c71d84b712ca39f421c85db000a00ac73d82c70d9a5b1c02f9439118205bc73288dd25b900d601f8027000a00ac01480130006) (ReplayFast.packedGroup 6 0x5ec076805904da130c01a80fb0aaa48840db80c901c6098408796b101020d54a40845d053e04f4045830503a657341cd809b23b6589c04e815c8137520401f810502e203340bd80ed013609b4064803501f6155426185b511ea151405f91b50f5227f204ec055138d026e01f826d0fba1f84082803501f60204087845d236a4322040c03f04da00d407d80e304c25aba01fc26d007e028c095403f807e031408b8081022900fe01f80cd0136093406480bf0db600d407d80ff05260274a6d94810f5210cc065956e813b03fc14980cd0136093401f863b0e16032405f86db006a03ec02c811704d202748bd92bb27ae11dc06f80dd021a05c408780412901037e25384ab148d00fe051812b01be045c074803f022b043ca408171006a03ec064815b022a059c1058aa703110456087948102e20334124803501f605ec07693d7156a037499081d30042138a087c03501f61e4401f40e9806a03ec0b0834b0192045ca4080e90b6e232445380810232026a074c0cd022e006401a80fb10ba020407f809b057649c44b780dc81bf028c09587ef019200d407d80e304c2536ca4080c50136040415286df01be06dc08785e902c22dac0bd80e92a5a074a074c03501f604dc1cd811512a613fc074410f818a00fa07fc03501f60164a1a8056818b00d407d82b529b60204a6c9275033a05c2051c0352c5203ea025c26d000204d4b7480f8800315a409a801f0002012c0518057010a0a4c11c810f01fa093407f8281022609bc16180bd297a0b8c23b80c508b24a7c52540ff826a00040258085047203f4369801f049a020c110805703e6083cac9826901fe09541599739090a51f40628d0d261e297421885f50e0a29444198aa2821f000402580850472020c11080570526007ca9997050932044c3008457003209142738bdf01fe0acc68680b5021d028e09a80a30106012a051c1350002012c051810faa5607ea051c135003e057c2b480a302da04d40008221003e343402580850096125c22b84f509ce36e43ac80ed002e000413f8239016a044ca99860d01fa580c12a823f021e0cd414d85250a560b8c07f85c1058627520afc12f009600040b2815f02aa07ec0c396750002005c110804b1e4e3fc443988710536216c44c8175010a08e20bac4b701da005c45b810312ca03f4938823f04a904d609a81a52dd205d20d2c4b302f106063719556825b064c11540a5825a003c0cc408797aa2efc20d91df05c1007e00f808700ee59da043c087003f007c0c080cc803f069400f80a4834b007cb7480cc803f0ba403b8073003d02960528270810f01cc04396e90131007e00f8086817312ac145828d00220e6405c40cd80b203320d1c4b301f905362598238820b020c039803500e6041404180fa81f3000c00940f787961004a4040e18fde018c3858b3c818b3434009814101060882061c41907c6196c91083b2817718d435d405b80b6203c4018bb8814b12cc0d6409f926e15842d481f4810f139471e84b32dd238ea030c1290622009e03b8027032a0ba4094836306c20d5c1b28327065609cc062808300fe09fc04f81a301ee09ac36f824d15ae0f5c0bb85c1039e2e7409685eb0a264a640618463123d009e013836306ca01dc314807f2881009e0ca8027055a12ec24b84d6804f0ba415683610e5a1fb4094836306ca09cc05d82e7010e027c0d18027018a1c9c07c86d30b820f5c5788b250d3e2cb2013c087004e030c174836106c60b9c05d82ad0e5a1fb409483570f02018407087b51a660294560827e81f30ba41b0836305ce02ec09480c50e4e1b4c6608cc90d3e3062043c02701860ba41b0836305ce02ec39687ed02520d5c04380f701f20534062872704d61b4c1268bb317561a7c5a9414d855a0d8439687ed02521c843c0806101c211143e540f9804e030c13982ad06c21cb43f681290e660d94192814d2a3e58bc20381cf034a07dc29180f9026e05842cc402785d20d841b182e7017609cc156872d0fda04a43f787d10dae33240138c290b7e027c32880e5010e587cb1780f704fe12a40d881df290a0312156c3610e5a1fb409483570bda17ac03b82730176027c061819505d210e4227814a855712cc08142a989660882150c09110550a6e000815284ef131425b84c304db012c0ba41dd83ba1c92109c5710f1e1914b01888e83bb12243b383870ec500a60148a24836b2ecc5d787f11761062e0ab821d02fa166c1364123892a4a8202dcb870fea2e12025c001019100fe02c808a80031a6409180030096045c00084b301f6059ca6d93e5011600fc04d40018006016c04d84b301f658a400180fb02460334095800127ae037202dc00300b6000c0258117056a05eca6c94db010205c40ce96290246000c0668699025608fc9ef80dc8313074c46a81b68097000c25980fb02460334b1493d70256256406e403f8bce05841748105257658a427f93d7287e1f7c02584c925922da4168401b803609140769411007d000623e800083030214109400389665ba4001808302e5000e04296e9043a1b3407281810216001434c84972a5636e4a99860d0c2a115c0ed817f09ce13d400b80ed2c0606bc24081571fe209b42fe8335038606f400182a5027a03544614181add2021409181f3030218ec13486030d8e1a64002821d2502256415181af0106)) (q (ReplayFast.packedGroup 6 0x7ec80e84cf04ae181c0bb895702a22b5c30c808300d254ba069d275052647f423b91b90c0201cc0638099004207cc00c8245218202a442b88c5114242c4069881b01fe0604303860e81a709cc0b3850b00e6031c04c82452372180493a829323fa11dc01090c110ae22840ff832d01a603ac00c820103ce078c858885511ee02a444c88c528da5b4cadf94810862081402084670d8a06fcb768093020106fe30e8943117e096420981b9037e04cc2dd88ef0dea1afc966862484e749d414991b90c0201cc0638099003209148fe84770042430442b88a12162215447b80a9118a580c23382732b7e5204102869d008109ce24e861e84e305342598156818f031c99d801e818f502c063426f803242c48a090c0818f292408b87af018e174c14c887b1aba19341ea88bd02320ed4250411982b647f48dc860d119a1434299831e818f1ebcb4581172b7e52043a387af2372059c8fe92c50c0248dc23b801f0942008405490c1129e231442b88a102321274326400f871e031c00780250f66041a05dc24d0175016e02d871682470a8c064c0cb060502e600c889701922262000c0b90001009e013812284db0a9c0004089804e0222109c027042500c60188000810f009c04341dd804e077203ec02700f904b60968000813f027c000426b935a0002070c02701c109a601382a080bf009c02f4265804e0b22131c027067909860138a8c84bb009c12e425f804e16c2048c0270121033e01380ce84af009c5374255804e29ea121c0272375088e0138222847f009c542423b804e095a11cc001004e097a115c283000108a6013838084434c64000421daa72000210dc9a100010406013810080c7009c031420bab1600020fdc027073907e6013839e83ef240c00041f5874a00020edc4f900010766013877e83af009c39c4185830a00020e9c02706a5073e01381f88357009c0d541c3804e0cea0e0c027047506f618a8000836f009c33d41b3804e1b820d8c027122106be013908a835b557400041a585ba00020d1c0272d990676857800083374eb40004199abde00020cbcd8b0001064e0cb8000831f552c000418dab4200020c5c98500010626a898000830f485c000417faa9a00020bec199000105ee013929e82f34a540004175804e53920b9c02723d505c649b800082d308a4000415f804e47420aec02703ad01be037800080cf019c000402f805e00020adc4c70001055e013824282a7009c7e34151804e1c2a0a7c0270f3905360138798828b009c3c7413d804e1c9209bc0270e0d04d601387088257009c3864117804e1bfa08ac0270ce5044e16d8000821f009c224410d804e1132085c027089d040e013866681ff009c15d40fd804e18f207dc2d7000103e6013857a81e3009c13540e9804e0992012c02500010396013826881c7009c26540df83260002032c065000101a6034800080d701ac000407180e2000206ec4c10001033625d80008197006446188c50193228493540c5849a505c85f407780ee000205fd59f000102ee33090be810b106c20f808509d902d6013835b06ce113a052c7cd014a201c3fd8815194102960528803101e3372052cc9d0fea327a03cc0790001028e2738477035102765fa8bf7100e2faa04dc001038254e2045c5dd106d021634580ba8107000426381690c0e4ca442c4081aa6e0002039c073000101fe2e589ed226e5a2a03ac0010a6e164a036c0010ac2064c9f380a505c9016685d890d0d9e2112027c917009e32e43fc8cb4809f1fcc4028cb680972104424804b101e201c64b404b9092326440a8cd6807f1ff43fb40358f0600ce25987d6805b00041ae8369031e00b2013c0750001006e22e853d08b1004e1a3884480071eac3d38d0c80030004a958034800300fc00d80130002066c025803506aa000c0bf801f020a05cc07880e5092e0c4402784371b722cfc362821d035e18040859281004d006e00d80350622000200dc09d0002041415480350336012c37d814d0336007c076813f002e006a013c2a308fa01b200dc0030346066c00f80350002012c37b81050966040c45b8899130649c401982548007066c01a80011516012a000c001007e055c2598152800300d4013803f00b2020c00081db035e05cc25a8485010218a4411817f02fa171cb9c807f08ae02142288759003e0874076824d0316063439182690a4a14ac4dd400180b200d400d800104c607640018254803702fc0418027011600d4411848508ae021427384b3020607ec1108239027e03b47f888b7030e225c44c818d008e260c00d81128117020c02c80350366053c24b8823027e03b40a28457010a09542738a0b02a1020e041803480b3009c01f803500b2022c04d81db010613d428280f1248e00d441184b909ce05cc05180b5017f066c00f40b5843a03c401a84970042005c076818b095a1594b75810b048a02d401e81c310ae22846dc957300261804b2f81bc8147021401a409b806a022c02c8027013602140a6409b89ea141401a882309ce36e4041819b003e026c04ec4b303f5026e15584b3002e00d425c82790442491c09f80ed1fe212b445b81872c0a226410d80fc811700d401f808100fe0002040c03501f205e2013c02700690166a988034807f5ba401ac03f04da130c082803501f60164087929c80b300fc0828171019a) (q (ReplayFast.packedGroup 6 0x46fc021413384ee16e205fc15b017d04b612b804282571584096411984ee06ea08bc277240d04560898fd0821f09dca07410384ee482207ec00f112503e600787a081d7003c3b340e3801e1d9206dc00f0ec5031e007875e818b003c3a440c1801e1cba054c00f0dcd025e00785a68127003c2444089801e22aa03ec00f0e7901ee126804280db07dc1f0822080b31df441c404380ee010c0398116808701dc13884ff00ee0164095800f027a026422b847727ae03e401080430a8a4ccc1848114808701dc9eb80f908ba115c02c8043029e01b433a813680db01dc0ab812b013204040ef849d0205010e03b8059001e04f404c80ed007205140ca804302021fbc0369629004601f2036c07702021fbc0ad81a71172536c01182288087056c03b805902564f5c07c80990042115c23b845d001e04f40768017007205140ca867502a2179454781152022220c4c188fb0086509c0fd850f25ae18342a692af104e4ed202cc07700f601dc02c814f001e04f404c93df2c52040a02cc19500ee05140c140498baa13fc0c2806d1f99003ea05800e80471b1412f88450d8a017c080400f801e008c039804927ae1382024c0230a165a8c8dc927502ce003c136804902b62da4197805927ae162a02cc023001e01ec02c802300e2003c136816724ea46e428596a30092056c5b4832f03f647f423b86010526007c05488c52dda022404981010c0e0542049c0930045022693a829329024a74218958902010166011800f27ae1612024c0230a165a8c93a8071237205ecb69801f02ce003c136813700b2040c2c2890b03ae1bd406e8b69065e07ec80e8a5d070e04cc060804880b304dc01191fd08ee49d403891b902f65b4c00f816700b202241268097105611fc35e90b704f629742478133018356fca4040978a165a8c8fe91b9001e09b436a4089801e01ee9eb80f880b304dc01191fd08ee49d403891b902f61804149801f03e60064124917b00f61a54024826b2162040444f88a30fde01648b188c50fca0224b768bb30fa2053a03dc24903e60a4c00795bf290201ec07c8157029e08ac36383c080f709240548431118a025c08d890c8093008c00793d70c4d008e007802327a62082011c00f09664f4c2be400f801e055c024807b0fde003ca059345004605140ca850b02ce49d410880930bca18342fa826502024b34a1f80ff103a02fa03dc073018e003ca0580232902055c0a881af03f2043403187a919321f24abe816713a20452024c4b30299008e007807302ae031c04c81652b7e577c02b80fd01c60a4c0f28e592816040a007c073018e026401080390046502c9a28601001e0594adf95df296e07ec1498507275e11dc01380c114d5003ea05800f02a2008c03980c729021f240fc810d00f601241318a69028232640d9878280f71f240a887890fae000c0318c98801f01cc06380990072502c9a286010042003c28393af08ee01ec0b295bf2bbe52dc06d81fb05260304013407ba816003c0119481002601ec03980c70862008c9d7847701324d14300824d018a1c4c48687b1009255ba06dc5c90c3e1b4c062400f81d61a643f78073018e026401c940b268a180401180210a0e4ebc23b800f02ca577ca5b81fb0526009c060848f0c66187c86080a91cb21b7c42e894f118a078c181869705fa2134125842f0f5a198c12c86370eed030603980c70132008c01080c110ae430455640c1a81601cc0638099007207ec9a28601004600844508aad00323afc4254027905609bc40d400f81d6520400781d3052e206a007c0eb02b6141c12795cd00e6031ca408431013200e4a0593450046003c07281fb22fa03fc5998b41166a0f243ed8b30801f03ac0ad8507049e573401180730ee2031ca4084310132502c9a2895b01b6003c93783cb042a046459a400f81d6036c0398023018e026401c845f28164d140ad94810a0e093c3b8800f08624ebc23b802103b2009c0609227021e073c1b38085034a1b1441a883324860cb41c4854d0a1e119447c88fd11d223241ef8303023309343c287b11089036e0ad802300e64d14a408507049e1dc402a800f8a0e093cae693af00ae03fc10b820d12b6064418d80db001e06ac0f6841d00dd03ae0ad8073018e026401c845f28164d1401188ad2b7e044c91080e503f645f48bd82032902034c28393af049e11dc2b3823901b2177402a86c50cb2010424540d384ba0ce4415408389661e0a02ec23f0445008e8fe84772372180403980c70132017434c808328162334049823b026e151413280c50046193a041c08300ba034c8fe8073018e026424783d5093a4072041c05d01a6059c285946d24ea5b4c8fe84772372180403980c701320ac4adf847310561af4a4086cd086204cc062901d124a182433a92af153e30442c688310219017606981670a1651b493a96d300e6031c04c803901060ac4adf847308fe20ac35e948102b601742188625099e0a740fd811b2039020e069927502ce5b4c8dc8073018e026401c940b012605ec04186bf1216262c23f8137049a536c52e81332901020e04981670a1651b493a96d323fa46e403980c70106536c466820d0232520406d85330a8a0dac3b5888911de04cc0cf85988107056c8dc8073018e026401c9275281605ec04980d32da647f423b86010a16117c41586bd01fe) (ReplayFast.packedGroup 6 0x4b404c804301525204a6d85fd000f001c23b80450142215a003c02b025a026400b804308ae139c0508857112e230c01e82fd003a001c15e80b700de21b40b7912f226e04440d285c10d7102a600b84310606230c46280471306011401e8477000e115c27386b28143220425981a4810b02640d38043001e0dc41af836f0c8a09b401c80e900f6008423e89b5002a27ca03ec1a70132003c0cd807d0c7601ec042837106be0dbc477803901d204c4043c9b500aa2632042c19b046a003c0d380990c76010c36f807b010a0d549d992e909ce5abc22c802b08ee06a404780a0810b0d941ab8363025200e407489be80ff0dc41af803916f501f61aa819b0132005c98389010c8a1bd404082352dd616149d984770042139c43790b48033020c00c80990126054c03f808900fa0d5404293bb01f90216044809900861b7c30184b30246031c21882752901020e04c80ed00fa022407580190126054c03f961b010203f472c809680ff033c07e8e590966025c9eb80c680334c1c07e801901c6049404c807b011201f402192d729b652040e784310236053405488c302ee10fa00cc08900fa060c092400b80121fbc03b80990086002c07680eb01b61b340dd930704ca03f40408145012d002e03b800b003201fc983861e80ff01dc00585c901d600243f780990c764f7c0bd82648017006400487ef00ee069c04c8043001e02540418017001601fc9838265026e0504485808529020ae40d840858132010c218811b118a260c04081650b89002e04c807b00164c1c485400b813201ec120808300861b340428477010e42d442b885d008e455c46489732b6e002c0f09481057252f410c812f01e9021e04c8021260e121c2c2408580861b3404c807b0482020c00b87ef08b2115c90986010c1a139c1328137031e240404288c301e256dc21694810572041c29d85532685021602186cd23ce03542598697025e3f243c240838132010c06d807f00f64c1c07e407f85861b3417e88c3118a455c4c192ad12e5006603b8099012a002403f808300321fbc04380bd007a01140108477010a189a05ec077010e172404a800900fe020c3f7809910ae455c05e8265032a564c0bdc0810c4d02f6b148a6a810f01dc04c8095001201fc04180190fde010c09c808710ae22844fd965f039a242a043c099007a011401084770b8a021622c821b03321994040810081070264021848f08fe024c36682c3002e0bf446188c522ae260c955897280ff02640bd8042801301dc04c8043012a01fc0418087017a0214004817b848a12cc24596292549002604c80430dc606ec00b8181118623148ab8983007a0114004847708b21804091848f228e11fa05ec099008603b40758093048a060446188a1096627ec063962901f902160ad808700ee010c04186e3012a01fc04c80bd02a24a9402889bf17020704042841d041502f604380770086020c371809500fe026424e845908ae180405e84e70246282c09f809282b30d5c1b0810a817b010c3008609024611d4239817b0915021e041809500ee01fc05e8159010e4c1c0a841598132010c076930700fa022407580fd00f65bb446188810966031c96b94db039e060ca4080a92b92038a05ec083012a01dc03f8099026a021c076930701d603f406d80bd08ee4aec092c4b3018d021e02186e30132069c007808705722f544e681c3071e00e2043c0430dc6069ca40810d03221ea45ea8c9900aa1f2454f92bb09fe05342a293328107025403b81a700fe0264021860f018a03b40928083026a1c4436682c3010e015415c9481021a24e2041c099018a03b4041807b260e191a041c8b11122010c0ac8303118a260c022847703b6020a0acc8b11122010c09686df06aa4eec3234125818a010c258824503ca04e438880a70ada0084103885710ba455c0e388c9213a09f40478303057a0e64348817f025901fe04c8043034e10e40fc860f03ba52f425881390e2201fc2b680a783160236243821a80ff010c04c81390e22079412280c501da005c0d3800f0042081c42b885b1142455c0e3889b213a09f4046808f057a0e64348817f03fa029c0ac812502de01fa0eec16b010506c659e89cd072601341b680e8812b0a4c03b804303ba206c0d880f900ae4c1c14b807100e621146868017012a536c0aa87890da2023c14287d901022084010816510ae2204118884283bb010c15282a30532520424781d9a9b629aa0ebc1d718f1074e33881d283af1fac40b880b18fd074e119839501d107165c0880f176105d60e2817482e705cc4bc4107939a272417c89b481e31b34161829905fd00e601c810681d300e407840e5807203a2028c03901c9007e028801e80f301e400f407180e2007a012c025003d009e013804280bb07e402e4123848a048a04dc76b0135035614c80d48083091402040ef8b2203ba09dc1bd0275073e0ad873a837f01ec4ab41bb801e07720d9c27712a902ee36980ba810b0d9c04241af852a2f7a000c4a70001063e0c782128357056c52f40bd817a010a0d2ca81018d06564cc80428323069c114417b82b614220b3c07b2671059603d916481a7034c021402d86ca00b2061c15b0185055e08983368057003c0154153801e27c20a7c98b0085036608980d8829b003c4894095812a054a0a2c3d50085050685b8042827b)))) (q (q (ReplayFast.packedGroup 6 0x1c09583610ac206ca044c113032e1a3c04d81a2806300c43f780890102001c023c0090036465c05f4007802a041403b80810086003c3b487ef026a022c0158439000e043c04a8003008e023c3684003802a1fbc0b6800304c1025600a8099018e1e1c389857d27764f7c3c240478086011c07c808f90fa0342023c0070132010c0768017011e22dc44b8899008e260c259829101cd022e00a8a48811315840c2852f026500c600480770fde00c40b880bf0cda0542018c077006201cc043c0150fde17c409a803e8063021c25487ef006201cc08640318fde01cc018808503e9021e3f7808700e600c2043c0fb083201bc008828900e602163f7801d0219020e1c8824280bf07ac1578178804f009c49a403f807e017a030c0490d1e168a029c1c5173900fe36287ff007d012642781190fcd00c61c8810a8043217c3f1401d8566002200ac043001200c400e87ef00e200542f385e3027a04d40109629246e015c1598051254a04340fc8b80804300542c18021006200743f785e3026a05ac43e815d04b5008627f8009009200c400e87ef2e1624d49a991b32a0a5a0402a828c802b0124018801d0fde005427f8980802b4aec23b8031003a1fbc03b8135027a014c021804900e2121c24e806102d6520400a80830fb2170c32781270c36089c05d4015803a00c409e804300e2036c48585c5121a005c03d8021054a005403988bc81070074021816b290210cc01887ef026a04f43e8815f1935018603b8085006200743f78135027a06840308557010502160248031003a01c4473826d1112223c0ef84ff0c8a127411e407d86be0dac085405f80fa00fc407880319b5014e00e87ef00a6155c27988d30b1205ac18b40538eda00c400e805300be01dc09e80610107010c00e807109fe50fc9668b6908aa4ecc02892a517662e74401825080c30074018813d00920c94133808911a21f4427f8cbb18aa02cc562405f806200743f780770269014e03b8053008600c400e87ef027a04d40b594810866017c030807d807e326c3fa8c9880c300743f7815e80bf05ac2bf84ad01ba058400e80310fde04d40868405232e006a029c76d009200c400e84ab0bf6234c02987c302c604a4030826711a235740778dd680a712ac46980090d2600c400e87ef0f8e1d2c03b813502be1012024d6290aaa09dc018801d0fde002492b84ff0092432422e8189279501061fc810c8063002403b815b003a1fbc0cb868f031a087413585590aae00c459c8150803b010403b801d09fe01c4021800900e658a495d845d26661bbc32680c10f5e560c9eb84770c02014c2c086df002e023ca4084e1020209944a581bf0042044c3478619260202fc02a881d287d010603b8071008613fcb1492bb00121174ac193d708ee520402f85e52666014c1328023030e4a940698065012e0104049406581da02a2029c00904d615540c480532065017e03880092b065204b148043018a1f5c32380ed054a01ec36f80a8807b005c01bc167108900c60b880278faa1fa40b4401d8bca179c3774019845e03a2005c0e50c810026004800700ee025400580730ba612840f280710032138472c864d2c525a2a00cc043094204e405388bc801701cc03b8009000e002c2e993070c9a03046ae887b00e2005c25986ed25ae536c9eb81cf290213842c081650736215c44095c480174c1c003807700160414040801880174c1c0048077028204dc003800f04ca002c01880730033174c45e864d09c20514038400b8fde010c2fe80730ba622f43bc81f9021a0b0c606950502950026003807700e61eba003c0770086025404c80071bae206c47380f9002e03b400493071056091424e9629277611643c48601027e06bc05c88b7121a1f5c1aa80ce801301dc04c800701f203b440d8043001e0254422807b00122434369820f028a02a441588211a1a17f4018400980ee0264003884500f60254004800b09b202343008821004211f4013400b80ee026404a8007001201440ad884500f603e407688e71bae021c4da813f026203fc3c486d10ab64dd40d5868b140a1172004c0090132211403d80f901da069c021800f0fae054402f84390152343415c80e1139a2f540e1804c8013056c04c884500f603e407688e71bae010c004948101521b1401195cb0fba0d5411a895b2dd64ecc29e808a8013026407c80ed11ce375ca6d94bd0bfa1e2409786d1050a023c3ec8355046a5bac05193b2800f01dc04c8043012a002400586990106001c07580190c3e1b7c03d80a92902076402180990c3e01ec36f87ef091e180c09180cb085e0bf404686270042527c23e8e5905da215c0f188a104b207fc0a388ba803301dc003889d0dd60024005961b019d001e04a80770012002c0418019003a001c1aa8037093a58a4acb924b08ae45dc14384cc806f002c004809500ee020c00c801d000e00dc2aa85d711ea045c0329201030500de0408036800f02640ad8043025a033c95280a92902001c0aa834b011a00de259809909161e142be8021006d001e0218099025a4a94054948112ea001c04c401d80ee026404a80090016006400b808302b61fbc03e8101025a033c0948085003a01ec327803d08ba185405094db0bfa1e1414286f48143010ca408431096616b43c281cf0de900f604c84e71fe21bd40d58346803b) (q (ReplayFast.packedGroup 6 0x3603b801b00ee001c021843129020024ab98a2d000e01dc04c800b050a27aa005c015000601dc01a801500ee002c00688e3000e002408780430862520400e808104720252005c077000e02640d38009021e003c0ab80810bba1e04983849d00fe4eec1ab83630252002a006c0770036005403b8013000e01dc04c80170012010c2189481003a020411c84b3121a059c410400780e601dc0454003802a000c3f787c9000e00341578008801b005400380030fde00643ab800c8033001c00c821f03d6002200cc015000e000c3f78753001b1f145ab8008800f001c0068018803712cc07c4019802a000c3f78a6302b60024ab9897a800f005400380030fde003403b8043027a04d403985cb0be2007402b80411119003600a827700061fbc38c81092331001e00187ef000e46cc172817d06ce0d640728024800f01cc00a80070fde01c4028800d06be0d5c1ca8077001204d420293bb021e17c2006c07100a20394116822f002a0d8c1b780030fde002400e8a6305120ea49659304800f1fbc1c68073016a0394038400380e61fbc001807d016a0434003838d0386056403880e500be0022001c00d093a001c006801f0fde000c02887690a7a118c83b91d6801b001c3f7801b0042000e03b87ef02a2006400180070c4201c40048051001a061c5ab87e68037006403b800f000e1fbc22c867929ea19dc310804b002a01dc3f7876b0086006421c800300e600742f88d5d01ee586c9f3401980ee001c3f7801902a219fc20840198036006400387ef0096008633c84588037006c00c80770086001c010853900ea149401486e3104200b46438461004e3252016c0430dc620844028c8508c2009c64940298036006403b80071932320c0168029104100b600a87a70afa00a62308c91004f222c22c40218032115a00dc019000e1fbc63f8c7b03ae201463e86790a72116a00cc49d000e00642a1825b0ed6007c03b800300c6014464c801b0f4e03e429b85451902280405680ed153e07543d7401b802a121c0398009030e1bb45ab80948033001c00f80770fde00fc025853d0d02151c2988063232a475c00c8a01190632646448c8118861cdc2c880d70ad602c448e400d86ce0d64074400380ee003400a8043290210cc00787ef00e61dc40b6826100061ea43c4400d80ee005400d800d0fde01cc2f8401b800e037c2b08103037a09dc0388009021e495c09d934304a61154028400d80ee00340c2811901be57b40ce856104ee1fbca4080092802495c43c8135039204ec025805502e5003600a8073000e1fbc00687e90036003ca4085cb0f6e21dc9ae401b80e6003400387ef019a01e400d804b109e24d41b383590de603a200dc0190d0219f40d64019872a475c074871b06ce0ec2006c0070fde029401f8769072a478c33e871f0e9e0544066807909a6074c00c80e9033200b4017822d0a4647e4026854a800f01cc038800d000e008400d802700522ed440a8813174213545d840299012203440788df175d009e0038b83170a20144038b8109aa2dfa00dc021000e003400d87ef001200a45c18b85100a2e04094802702a100a600a80430fde07e421c801d0dda1ebc3d386e316822ec41518151260e1282010c007001a006c3f78021009604a403b81510012009e04d81348043001c006801b00ee00543b587ef008617c400482770b3e087408c806127ce5b7c1b0817d2776004495282b10511006e00a87ef014a096c09484d502a217c40048135031a586a006c077002a003403887ef021a056403e800700860214004805707c60fc49168169027a04d400d85f10b96570c429401b800e1fbc13b810f27764a940da841f0091003603880150fde056403e800d003613540a880470be1006e003800d003600840da8077002a1fbc0ac807d0be2018cb0d813c8043003400d87ef04860e1400380210076016c027402180361fbc121838f00d200a401889d713b21fc44ed401b80d61fbc2d287d4801b1fbc121838f070a001c00d807b001a00ec013802100a6016e0218009244a12749524053908e202c4038cae8043107403587ef00a6134c02d88190041016e02d87f5100e32da02dccb50ff632e2029c0150fde056403e85cb02a2011eb0d8134804f1fbc034810d004e307400e804305d62fa2018c2f10085009e3f78243070a01ec03480271896306c079808517cd009e3f78243070a01ec03487f1004e307c62780f3010a0272013c8050ec21fbc1218385071e01ec0068375083a01ac034810d077620640108c4918320c74079822517ca05d41f08ab118ce02ac427840d2a1e16ac46580af197900863f782be801b01a40108a1113aa278c50780f30fe220144e58a13001a2832010c41d00d601a43f78021144e20443fd8a231456206415f402190161fd44038a2113ae28a44f4800d01e6273a00dc7ef083a001c010881904860e3c035810d0386056403e80092ae6067ca9a9548800f1fbc01880070396020a003c073002a00c4035806900ee010c3f780070be2172c0388009023a009c158808702e202fc02d866d2549001e03b87ef000e0024040801b008e465c04440078062037c003403180e600543f78031011e1fa403b80430be2172c0db800902d2541409e813518320524029408f80ee00c413b87690fde0204004801b0e9a465c04493e70092) (ReplayFast.packedGroup 4 0xca490080670511003e001800701320014082800f0ede0dc41af87691122063c01c85dd093a1542000c0150016000c00380092ae600ac002801d00ae043c0068277032e044c0fb8115043a063400881ef03e2030c1f6855d00de064c39a816f0b4216a40dc88971102000402c869080270054092400d802a001c04c80ed0036031a002c003001601c4006826502021b1400280430012061c0468051254a087400f8293003a0c0ca4088c30026038c1d084ce8027006c00480130031007e00a821d030e056c08a805707b6047c95a82090acd0066005801d00aa52040a18a508027054441a8825017e08dc110806d0242196ca40814303a1003603880030016003408086c5000a010c00d80190fb200240398091093a1de4267801308b10066001800d02021b14021801f260e002413480730032034c12287af00ca520200fc4b300090066ab9808b001600140f48a2c801b000c08080050de200ca002c003002a1e0c00680cf029e0054005849d0f1200140638043260e01cc22c848b0dda004e30080ed02450036004800304ca061c00a800b0f0a1e2424586030086091c12a8023018e01cc376809901da0322005c015000e01dc0218099086252040049573001600343bd80c7034a1abc07688831fe2260c273845708ee1274022807b0f09))) (q (ReplayFast.packedGroup 2 0x240038099000a010c3eb80f90022066c0c380d90da220ac06986c5051d0046003809901f2005c4738dd7000a0024087890d01024eec01b882080030014004810f000e026400e80010102004400988e701f2243441093bb0079004e00480050002020408780070132003e0098017001e12cc04a4011864e) (q (ReplayFast.packedGroup 1 0x5400580430002520400182a5000a0414004800d000e0264a008187043a1dc404f805d0d8a1bc495280650606024c07e86030195000e00180012902) (ReplayFast.packedGroup 0 0x3b800701320014004810f00060004040800e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36484 : (runProg 6 (evenMask 217) (s36484,get4 s36484 0) p36484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h70 h72 h98 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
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
  have u102 := (R u38 Z1905 38)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s36484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3273,Z7504,(R u1 Z3 1)⟩,⟨Z906,Z5008,Z906,Z906⟩,⟨Z1548,Z5525,Z1548,Z1548⟩,⟨Z2541,(R Z6704 u118 118),Z2541,Z2541⟩⟩,⟨⟨(R u72 (R u70 Z393 70) 72),Z3443,Z7661,(R u72 (R u70 Z393 70) 72)⟩,⟨Z1069,Z5121,Z1069,Z1069⟩,⟨(R Z1841 u34 34),Z5721,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨Z2693,Z6877,Z2693,Z2693⟩⟩,⟨⟨(R u108 Z609 108),Z3658,Z7817,(R u108 Z609 108)⟩,⟨(R Z1226 u8 8),Z5248,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2155 108),Z6106,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2904,Z7200,Z2904,Z2904⟩⟩,⟨⟨Z742,Z3879,Z742,Z742⟩,⟨(R u27 Z1402 27),Z5369,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2368,Z6398,Z2368,Z2368⟩,⟨(R u108 Z3095 108),(R Z7350 u118 118),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3294,Z7544,(R u1 Z92 1)⟩,⟨Z936,Z5051,Z936,Z936⟩,⟨(R u91 Z1590 91),Z5572,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2619,(R Z6761 u118 118),Z2619,Z2619⟩⟩,⟨⟨Z455,Z3489,(R Z7686 u118 118),Z455⟩,⟨Z1106,Z5146,Z1106,Z1106⟩,⟨(R u98 Z1860 98),Z5752,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2827 u39 39) u53 53),Z7084,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z660,Z3721,Z660,Z660⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5298,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2207,Z6162,Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z7244,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z774,Z4918,Z774,Z774⟩,⟨Z1469,Z5401,Z1469,Z1469⟩,⟨Z2412,Z6478,Z2412,Z2412⟩,⟨(R u121 Z3150 121),(R Z7389 u118 118),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3317,Z7580,(R Z164 u8 8)⟩,⟨Z989,Z5068,Z989,Z989⟩,⟨Z1645,Z5601,Z1645,Z1645⟩,⟨Z2650,Z6800,Z2650,Z2650⟩⟩,⟨⟨Z491,Z3545,(R Z7724 u118 118),Z491⟩,⟨Z1151,Z5187,Z1151,Z1151⟩,⟨(R u101 Z1997 101),Z5843,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2857,Z7127,Z2857,Z2857⟩⟩,⟨⟨Z687,Z3789,Z687,Z687⟩,⟨Z1347,Z5325,Z1347,Z1347⟩,⟨(R u108 Z2265 108),Z6251,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2952 57),Z7281,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4949,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1503,Z5431,Z1503,Z1503⟩,⟨Z2439,Z6578,Z2439,Z2439⟩,⟨Z3200,Z7423,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3382,Z7622,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1031,Z5086,Z1031,Z1031⟩,⟨Z1773,Z5674,Z1773,Z1773⟩,⟨Z2672,Z6838,Z2672,Z2672⟩⟩,⟨⟨(R u91 Z550 91),Z3589,(R Z7794 u118 118),(R u91 Z550 91)⟩,⟨Z1196,Z5210,Z1196,Z1196⟩,⟨(R u121 Z2102 121),Z5960,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2873,Z7162,Z2873,Z2873⟩⟩,⟨⟨(R u70 Z712 70),Z3829,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1383 91),Z5347,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),Z6326,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7317 u118 118),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z830,Z4983,Z830,Z830⟩,⟨Z1528,Z5484,Z1528,Z1528⟩,⟨Z2469,Z6628,Z2469,Z2469⟩,⟨Z3251,Z7466,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3277,Z7514,(R u1 Z10 1)⟩,⟨Z913,Z5030,Z913,Z913⟩,⟨(R u27 Z1554 27),Z5532,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u98 Z2570 98),Z6735,(R u98 Z2570 98),(R u98 Z2570 98)⟩⟩,⟨⟨(R u72 Z399 72),Z3449,Z7665,(R u72 Z399 72)⟩,⟨(R Z1089 u69 69),Z5127,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R u98 Z1847 98),Z5734,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2699,Z7044,Z2699,Z2699⟩⟩,⟨⟨Z618,Z3692,(R Z7837 u118 118),Z618⟩,⟨(R u72 Z1235 72),Z5253,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u98 Z2160 98),Z6122,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R Z2909 u118 118),Z7213,(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨Z753,Z3890,Z753,Z753⟩,⟨(R u91 Z1423 91),Z5375,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2377 u102 102),Z6420,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3105,(R Z7367 u118 118),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3302,(R Z7554 u118 118),(R u65 Z117 65)⟩,⟨(R u27 Z947 27),Z5055,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1597 91),Z5583,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2626,Z6770,Z2626,Z2626⟩⟩,⟨⟨Z469,Z3496,(R Z7702 u118 118),Z469⟩,⟨(R Z1120 u6 6),Z5167,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨(R u101 Z1896 101),Z5776,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2833,Z7099,Z2833,Z2833⟩⟩,⟨⟨(R Z668 u69 69),Z3750,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5305,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2252 108),Z6182,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2939 121),Z7257,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z778,Z4925,Z778,Z778⟩,⟨Z1482,Z5405,Z1482,Z1482⟩,⟨Z2424,Z6501,Z2424,Z2424⟩,⟨Z3173,(R Z7395 u118 118),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3323,Z7587,(R u72 Z172 72)⟩,⟨Z1005,Z5072,Z1005,Z1005⟩,⟨Z1653,Z5634,Z1653,Z1653⟩,⟨Z2654,(R Z6815 u118 118),Z2654,Z2654⟩⟩,⟨⟨Z504,Z3550,(R Z7731 u118 118),Z504⟩,⟨Z1160,Z5195,Z1160,Z1160⟩,⟨Z2009,Z5849,Z2009,Z2009⟩,⟨Z2861,Z7143,Z2861,Z2861⟩⟩,⟨⟨Z698,Z3800,Z698,Z698⟩,⟨Z1355,Z5329,Z1355,Z1355⟩,⟨(R u108 Z2270 108),Z6274,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2956 57),(R Z7290 u118 118),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z809,Z4955,Z809,Z809⟩,⟨Z1507,Z5439,Z1507,Z1507⟩,⟨Z2449,(R Z6592 u118 118),Z2449,Z2449⟩,⟨(R Z3208 u118 118),Z7436,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3388,(R Z7630 u118 118),(R u72 Z334 72)⟩,⟨Z1038,Z5102,Z1038,Z1038⟩,⟨(R (R Z1791 u33 33) u39 39),Z5691,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2676,Z6857,Z2676,Z2676⟩⟩,⟨⟨(R u91 Z558 91),Z3599,(R Z7805 u118 118),(R u91 Z558 91)⟩,⟨Z1201,Z5218,Z1201,Z1201⟩,⟨(R (R Z2138 u34 34) u44 44),Z5982,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨Z2877,(R Z7171 u118 118),Z2877,Z2877⟩⟩,⟨⟨Z716,Z3859,Z716,Z716⟩,⟨(R u91 Z1388 91),Z5351,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,(R Z6340 u118 118),Z2329,Z2329⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7324,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4988,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1533,Z5492,Z1533,Z1533⟩,⟨Z2477,(R Z6664 u118 118),Z2477,Z2477⟩,⟨Z3260,(R Z7476 u118 118),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3281,Z7521,(R u65 Z26 65)⟩,⟨Z920,Z5040,Z920,Z920⟩,⟨(R u27 Z1566 27),Z5544,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2582,Z6742,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z417 1),Z3463,(R Z7675 u118 118),(R u1 Z417 1)⟩,⟨(R Z1094 u69 69),Z5132,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u108 Z1852 108),Z5743,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u101 Z2745 101),Z7059,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3708,(R Z7843 u118 118),(R (R Z640 u5 5) u45 45)⟩,⟨(R u72 Z1241 72),Z5264,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2188,Z6138,Z2188,Z2188⟩,⟨(R u57 Z2923 57),(R Z7224 u118 118),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z764,Z4908,Z764,Z764⟩,⟨(R u91 Z1427 91),Z5379,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,(R Z6440 u118 118),Z2382,Z2382⟩,⟨(R u121 Z3132 121),(R Z7374 u118 118),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3306,Z7559,(R u65 Z127 65)⟩,⟨(R u91 Z970 91),Z5059,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1620,Z5590,Z1620,Z1620⟩,⟨Z2641,(R Z6776 u118 118),Z2641,Z2641⟩⟩,⟨⟨Z475,Z3519,Z7708,Z475⟩,⟨(R u70 Z1127 70),Z5175,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5784,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2840,Z7109,Z2840,Z2840⟩⟩,⟨⟨Z672,Z3758,Z672,Z672⟩,⟨Z1321,Z5314,Z1321,Z1321⟩,⟨(R u108 Z2257 108),Z6212,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2943 121),Z7267,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z789,Z4934,Z789,Z789⟩,⟨Z1494,Z5413,Z1494,Z1494⟩,⟨Z2430,Z6518,Z2430,Z2430⟩,⟨Z3178,Z7403,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3339,Z7607,(R u72 Z186 72)⟩,⟨Z1011,Z5077,Z1011,Z1011⟩,⟨Z1658,Z5644,Z1658,Z1658⟩,⟨Z2661,Z6823,Z2661,Z2661⟩⟩,⟨⟨(R Z510 u66 66),Z3569,Z7772,(R Z510 u66 66)⟩,⟨Z1178,Z5201,Z1178,Z1178⟩,⟨(R u72 Z2047 72),Z5854,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2865,Z7148,Z2865,Z2865⟩⟩,⟨⟨Z703,Z3816,Z703,Z703⟩,⟨(R u27 Z1365 27),Z5335,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2274 108),Z6288,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2976 121),Z7299,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z815,Z4967,Z815,Z815⟩,⟨Z1512,Z5457,Z1512,Z1512⟩,⟨(R Z2458 u44 44),Z6612,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3219,Z7443,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z3415,Z7637,(R u72 (R u70 Z380 70) 72)⟩,⟨Z1044,Z5108,Z1044,Z1044⟩,⟨(R Z1814 u97 97),Z5699,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2682,Z6861,Z2682,Z2682⟩⟩,⟨⟨(R Z588 u44 44),Z3616,(R Z7809 u118 118),(R Z588 u44 44)⟩,⟨Z1208,Z5231,Z1208,Z1208⟩,⟨(R (R Z2143 u34 34) u44 44),Z6006,(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,⟨Z2890,(R Z7185 u118 118),Z2890,Z2890⟩⟩,⟨⟨Z725,Z3863,Z725,Z725⟩,⟨(R u91 Z1392 91),Z5357,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2345,Z6358,Z2345,Z2345⟩,⟨Z3052,Z7332,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z875 65),Z4993,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1538,Z5504,Z1538,Z1538⟩,⟨Z2485,(R Z6680 u118 118),Z2485,Z2485⟩,⟨Z3265,Z7482,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3286,Z7540,(R u1 Z38 1)⟩,⟨(R Z930 u66 66),Z5044,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u91 Z1580 91),Z5568,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,Z6755,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z441 65),Z3471,(R Z7679 u118 118),(R u65 Z441 65)⟩,⟨Z1099,Z5136,Z1099,Z1099⟩,⟨(R u98 Z1856 98),Z5748,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2806,Z7073,Z2806,Z2806⟩⟩,⟨⟨Z645,Z3715,Z7848,Z645⟩,⟨(R u72 Z1246 72),Z5293,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2198 108),Z6150,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2930 121),Z7232,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z770,Z4912,Z770,Z770⟩,⟨Z1447,Z5393,Z1447,Z1447⟩,⟨Z2401,Z6462,Z2401,Z2401⟩,⟨(R u121 Z3142 121),Z7384,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z141,Z3313,Z7567,Z141⟩,⟨(R u91 Z979 91),Z5064,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1626,Z5594,Z1626,Z1626⟩,⟨Z2646,Z6785,Z2646,Z2646⟩⟩,⟨⟨Z482,Z3527,Z7719,Z482⟩,⟨(R u70 Z1138 70),Z5181,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u101 Z1987 101),Z5788,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2853,Z7120,Z2853,Z2853⟩⟩,⟨⟨Z678,Z3776,Z678,Z678⟩,⟨Z1330,Z5320,Z1330,Z1330⟩,⟨(R u108 Z2261 108),Z6238,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2947 57),Z7271,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4940,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1499,Z5417,Z1499,Z1499⟩,⟨Z2434,Z6530,Z2434,Z2434⟩,⟨Z3188,Z7414,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z300,Z3353,Z7611,Z300⟩,⟨Z1022,Z5082,Z1022,Z1022⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z5661,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,⟨Z2665,Z6831,Z2665,Z2665⟩⟩,⟨⟨(R u27 Z531 27),Z3575,(R Z7784 u118 118),(R u27 Z531 27)⟩,⟨Z1189,Z5205,Z1189,Z1189⟩,⟨(R u57 Z2067 57),Z5870,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2869,Z7158,Z2869,Z2869⟩⟩,⟨⟨Z707,Z3821,Z707,Z707⟩,⟨(R u91 Z1379 91),Z5340,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),Z6306,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2980 121),Z7308,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u72 Z820 72),Z4977,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1518,Z5468,Z1518,Z1518⟩,⟨Z2465,(R Z6620 u118 118),Z2465,Z2465⟩,⟨Z3240,Z7462,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u72 Z386 72),Z3433,Z7642,(R u72 Z386 72)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5115,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1824,Z5710,Z1824,Z1824⟩,⟨Z2688,(R Z6871 u118 118),Z2688,Z2688⟩⟩,⟨⟨(R u108 Z600 108),Z3644,Z7813,(R u108 Z600 108)⟩,⟨Z1219,Z5241,Z1219,Z1219⟩,⟨(R u98 Z2148 98),(R Z6020 u118 118),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2894,Z7193,Z2894,Z2894⟩⟩,⟨⟨Z733,Z3873,Z733,Z733⟩,⟨(R u27 Z1396 27),Z5361,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2356,Z6380,Z2356,Z2356⟩,⟨(R Z3076 u44 44),(R Z7340 u118 118),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z894,Z4997,Z894,Z894⟩,⟨Z1542,Z5509,Z1542,Z1542⟩,⟨(R u121 Z2523 121),(R Z6692 u118 118),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3269,Z7493,Z3269,Z3269⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3274,Z7506,(R u1 Z5 1)⟩,⟨Z907,Z5017,Z907,Z907⟩,⟨Z1549,Z5526,Z1549,Z1549⟩,⟨Z2554,(R Z6706 u118 118),Z2554,Z2554⟩⟩,⟨⟨(R u72 (R u70 Z394 70) 72),Z3445,Z7662,(R u72 (R u70 Z394 70) 72)⟩,⟨Z1070,Z5122,Z1070,Z1070⟩,⟨(R (R Z1842 u34 34) u44 44),Z5728,(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨Z2694,(R Z6878 u118 118),Z2694,Z2694⟩⟩,⟨⟨(R u108 Z610 108),Z3689,(R Z7834 u118 118),(R u108 Z610 108)⟩,⟨(R Z1227 u8 8),Z5249,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2156 108),Z6110,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z2906 u118 118),Z7207,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z747,Z3880,Z747,Z747⟩,⟨(R u27 Z1404 27),Z5370,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2371,Z6402,Z2371,Z2371⟩,⟨(R u108 Z3097 108),Z7351,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3297,Z7545,(R u1 Z101 1)⟩,⟨(R u27 Z938 27),Z5052,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1591 91),Z5577,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2620,Z6762,Z2620,Z2620⟩⟩,⟨⟨Z459,Z3491,Z7697,Z459⟩,⟨Z1108,Z5152,Z1108,Z1108⟩,⟨(R u108 Z1861 108),Z5770,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2829 u39 39) u53 53),Z7087,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z663,Z3722,Z663,Z663⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5300,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2222,Z6166,Z2222,Z2222⟩,⟨(R u121 Z2935 121),(R Z7245 u118 118),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z775,Z4919,Z775,Z775⟩,⟨Z1470,Z5402,Z1470,Z1470⟩,⟨Z2416,(R Z6482 u118 118),Z2416,Z2416⟩,⟨Z3155,Z7390,Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z165,Z3319,Z7582,Z165⟩,⟨Z999,Z5069,Z999,Z999⟩,⟨Z1647,Z5604,Z1647,Z1647⟩,⟨Z2651,(R Z6803 u118 118),Z2651,Z2651⟩⟩,⟨⟨Z492,Z3546,(R Z7727 u118 118),Z492⟩,⟨Z1152,Z5188,Z1152,Z1152⟩,⟨(R u101 Z1998 101),Z5844,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,Z7137,Z2858,Z2858⟩⟩,⟨⟨Z690,Z3792,Z690,Z690⟩,⟨Z1350,Z5326,Z1350,Z1350⟩,⟨(R u108 Z2266 108),Z6262,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2953 57),Z7282,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z805 72),Z4952,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1504,Z5432,Z1504,Z1504⟩,⟨Z2443,(R Z6589 u118 118),Z2443,Z2443⟩,⟨Z3203,Z7426,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3384,(R Z7624 u118 118),(R (R Z326 u5 5) u39 39)⟩,⟨Z1033,Z5087,Z1033,Z1033⟩,⟨Z1785,Z5675,Z1785,Z1785⟩,⟨Z2673,Z6848,Z2673,Z2673⟩⟩,⟨⟨(R u91 Z554 91),Z3591,(R Z7795 u118 118),(R u91 Z554 91)⟩,⟨Z1197,Z5211,Z1197,Z1197⟩,⟨(R u121 Z2106 121),Z5970,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2874,(R Z7164 u118 118),Z2874,Z2874⟩⟩,⟨⟨Z713,Z3830,Z713,Z713⟩,⟨(R u91 Z1384 91),Z5348,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),Z6328,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7318,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u1 Z833 1),Z4984,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1529,Z5487,Z1529,Z1529⟩,⟨(R u108 Z2472 108),Z6654,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3257,Z7467,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3278,Z7516,(R u1 Z15 1)⟩,⟨Z914,Z5036,Z914,Z914⟩,⟨(R u27 Z1558 27),Z5535,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2571,Z6736,Z2571,Z2571⟩⟩,⟨⟨(R u72 Z404 72),Z3456,Z7666,(R u72 Z404 72)⟩,⟨(R Z1091 u69 69),Z5128,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R u98 Z1848 98),Z5735,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u101 Z2738 101),Z7045,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z621,Z3694,Z7838,Z621⟩,⟨(R u72 Z1237 72),Z5255,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u98 Z2161 98),Z6126,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R Z2911 u118 118),Z7215,(R Z2911 u118 118),(R Z2911 u118 118)⟩⟩,⟨⟨Z754,Z4904,Z754,Z754⟩,⟨(R u91 Z1424 91),Z5376,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2379 u102 102),Z6426,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z3106 57),Z7371,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3303,Z7555,(R u65 Z118 65)⟩,⟨(R u27 Z954 27),Z5056,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1598 91),Z5587,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2630,Z6771,Z2630,Z2630⟩⟩,⟨⟨Z471,Z3508,Z7704,Z471⟩,⟨Z1122,Z5171,Z1122,Z1122⟩,⟨(R u101 Z1901 101),Z5779,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2834,Z7101,Z2834,Z2834⟩⟩,⟨⟨(R Z669 u69 69),Z3754,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5307,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2253 108),Z6202,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2940 121),Z7259,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z781,Z4926,Z781,Z781⟩,⟨Z1483,Z5408,Z1483,Z1483⟩,⟨Z2427,Z6502,Z2427,Z2427⟩,⟨Z3174,(R Z7396 u118 118),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3325,Z7597,(R u72 Z173 72)⟩,⟨Z1007,Z5074,Z1007,Z1007⟩,⟨Z1654,Z5635,Z1654,Z1654⟩,⟨Z2655,Z6818,Z2655,Z2655⟩⟩,⟨⟨(R Z506 u66 66),Z3563,Z7732,(R Z506 u66 66)⟩,⟨Z1164,Z5196,Z1164,Z1164⟩,⟨Z2011,Z5850,Z2011,Z2011⟩,⟨Z2862,Z7144,Z2862,Z2862⟩⟩,⟨⟨(R u70 Z699 70),Z3810,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1356,Z5330,Z1356,Z1356⟩,⟨(R u108 Z2271 108),(R Z6282 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2973 121),(R Z7291 u118 118),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u72 Z811 72),Z4959,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1509,Z5441,Z1509,Z1509⟩,⟨Z2450,Z6606,Z2450,Z2450⟩,⟨(R Z3209 u118 118),Z7438,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3390,(R Z7631 u118 118),(R u72 Z335 72)⟩,⟨Z1040,Z5103,Z1040,Z1040⟩,⟨Z1799,Z5693,Z1799,Z1799⟩,⟨Z2677,Z6858,Z2677,Z2677⟩⟩,⟨⟨Z565,Z3603,Z7806,Z565⟩,⟨Z1202,Z5220,Z1202,Z1202⟩,⟨(R (R Z2139 u34 34) u44 44),Z5986,(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,⟨Z2878,Z7174,Z2878,Z2878⟩⟩,⟨⟨(R u70 Z717 70),Z3860,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u91 Z1389 91),Z5352,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,Z6346,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7326,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z862 65),Z4989,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1535,Z5493,Z1535,Z1535⟩,⟨(R u108 Z2478 108),Z6666,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3262,Z7477,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3282,Z7531,(R u65 Z31 65)⟩,⟨Z922,Z5041,Z922,Z922⟩,⟨(R u27 Z1570 27),Z5547,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u98 Z2583 98),Z6744,(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨(R u1 Z424 1),Z3465,Z7676,(R u1 Z424 1)⟩,⟨Z1095,Z5133,Z1095,Z1095⟩,⟨(R u108 Z1853 108),Z5744,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u101 Z2746 101),Z7060,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3710,Z7844,(R (R Z642 u5 5) u45 45)⟩,⟨(R u72 Z1243 72),Z5273,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R Z2193 u44 44),Z6140,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2924 57),Z7225,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z765,Z4909,Z765,Z765⟩,⟨(R u91 Z1428 91),Z5383,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2388,Z6442,Z2388,Z2388⟩,⟨(R u121 Z3136 121),Z7375,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3308,(R Z7561 u118 118),(R u65 Z129 65)⟩,⟨(R u91 Z971 91),Z5060,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1621,Z5591,Z1621,Z1621⟩,⟨Z2642,Z6778,Z2642,Z2642⟩⟩,⟨⟨Z478,Z3521,(R Z7709 u118 118),Z478⟩,⟨(R u70 Z1129 70),Z5176,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5785,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2841,Z7110,Z2841,Z2841⟩⟩,⟨⟨Z674,Z3760,Z674,Z674⟩,⟨Z1324,Z5315,Z1324,Z1324⟩,⟨(R u108 Z2258 108),(R Z6222 u118 118),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2944 121),Z7268,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z790,Z4935,Z790,Z790⟩,⟨Z1495,Z5414,Z1495,Z1495⟩,⟨Z2431,(R Z6522 u118 118),Z2431,Z2431⟩,⟨Z3180,Z7405,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3341,Z7608,(R Z191 u66 66)⟩,⟨Z1013,Z5078,Z1013,Z1013⟩,⟨(R u98 Z1752 98),Z5648,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2662,Z6824,Z2662,Z2662⟩⟩,⟨⟨(R Z511 u66 66),Z3570,(R Z7773 u118 118),(R Z511 u66 66)⟩,⟨Z1186,Z5202,Z1186,Z1186⟩,⟨(R u72 Z2056 72),Z5863,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2866,(R Z7149 u118 118),Z2866,Z2866⟩⟩,⟨⟨Z704,Z3817,Z704,Z704⟩,⟨(R u27 Z1374 27),Z5336,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2275 108),Z6294,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2977 121),Z7301,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u72 Z817 72),Z4968,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1513,Z5459,Z1513,Z1513⟩,⟨(R Z2461 u44 44),Z6614,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3233,Z7453,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z381 70) 72),Z3417,Z7639,(R u72 (R u70 Z381 70) 72)⟩,⟨Z1047,Z5110,Z1047,Z1047⟩,⟨(R Z1815 u97 97),Z5700,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2684,Z6862,Z2684,Z2684⟩⟩,⟨⟨(R Z589 u44 44),Z3618,Z7810,(R Z589 u44 44)⟩,⟨Z1212,Z5235,Z1212,Z1212⟩,⟨(R u108 Z2144 108),Z6014,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2891,Z7186,Z2891,Z2891⟩⟩,⟨⟨Z726,Z3864,Z726,Z726⟩,⟨(R u91 Z1393 91),Z5358,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2348,Z6370,Z2348,Z2348⟩,⟨(R Z3073 u44 44),Z7334,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z883,Z4994,Z883,Z883⟩,⟨Z1539,Z5505,Z1539,Z1539⟩,⟨(R u57 Z2490 57),Z6682,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3266,(R Z7483 u118 118),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3291,Z7541,(R u1 Z43 1)⟩,⟨(R Z932 u66 66),Z5045,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u91 Z1584 91),Z5569,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2600,Z6756,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z443 65),Z3472,(R Z7682 u118 118),(R u65 Z443 65)⟩,⟨Z1100,Z5139,Z1100,Z1100⟩,⟨(R u98 Z1857 98),Z5749,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2811,Z7074,Z2811,Z2811⟩⟩,⟨⟨Z647,Z3716,(R Z7849 u118 118),Z647⟩,⟨(R u72 Z1247 72),Z5294,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2201 108),Z6154,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2931 121),(R Z7235 u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z771,Z4913,Z771,Z771⟩,⟨Z1455,Z5398,Z1455,Z1455⟩,⟨(R (R Z2404 u39 39) u45 45),Z6464,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u121 Z3143 121),(R Z7385 u118 118),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z161,Z3314,Z7570,Z161⟩,⟨(R u91 Z980 91),Z5065,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1629,Z5595,Z1629,Z1629⟩,⟨Z2647,Z6787,Z2647,Z2647⟩⟩,⟨⟨Z483,Z3539,(R Z7720 u118 118),Z483⟩,⟨(R Z1143 u118 118),Z5183,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u101 Z1988 101),Z5813,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2854,Z7122,Z2854,Z2854⟩⟩,⟨⟨Z681,Z3784,Z681,Z681⟩,⟨Z1331,Z5321,Z1331,Z1331⟩,⟨(R u108 Z2262 108),Z6242,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2948 57),Z7278,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4945,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1500,Z5420,Z1500,Z1500⟩,⟨Z2435,Z6532,Z2435,Z2435⟩,⟨Z3194,Z7415,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3355,Z7618,(R (R Z321 u5 5) u8 8)⟩,⟨Z1027,Z5083,Z1027,Z1027⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5666,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2666,Z6833,Z2666,Z2666⟩⟩,⟨⟨(R u91 Z541 91),Z3577,Z7785,(R u91 Z541 91)⟩,⟨Z1190,Z5206,Z1190,Z1190⟩,⟨(R u121 Z2093 121),Z5871,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2870,Z7159,Z2870,Z2870⟩⟩,⟨⟨(R u70 Z708 70),Z3823,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u91 Z1380 91),Z5341,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),Z6314,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2981 121),Z7311,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u72 Z821 72),Z4978,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1519,Z5469,Z1519,Z1519⟩,⟨(R u108 Z2466 108),Z6622,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3241,Z7463,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z390 70) 72),Z3434,Z7652,(R u72 (R u70 Z390 70) 72)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5116,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1825,Z5713,Z1825,Z1825⟩,⟨Z2690,Z6872,Z2690,Z2690⟩⟩,⟨⟨(R u108 Z604 108),Z3645,Z7814,(R u108 Z604 108)⟩,⟨(R Z1222 u8 8),Z5242,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2150,Z6022,Z2150,Z2150⟩,⟨Z2895,Z7194,Z2895,Z2895⟩⟩,⟨⟨Z735,Z3874,Z735,Z735⟩,⟨(R u27 Z1397 27),Z5362,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2361,(R Z6390 u118 118),Z2361,Z2361⟩,⟨(R Z3077 u44 44),Z7345,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z898,Z4999,Z898,Z898⟩,⟨Z1544,Z5510,Z1544,Z1544⟩,⟨(R u121 Z2525 121),Z6694,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3270,Z7495,Z3270,Z3270⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3275,Z7507,(R u1 Z6 1)⟩,⟨Z908,Z5021,Z908,Z908⟩,⟨Z1550,Z5527,Z1550,Z1550⟩,⟨(R Z2562 u34 34),Z6710,(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z3446,Z7663,(R u72 (R u70 Z395 70) 72)⟩,⟨Z1073,Z5124,Z1073,Z1073⟩,⟨(R u98 Z1845 98),Z5729,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2697,(R Z6881 u118 118),Z2697,Z2697⟩⟩,⟨⟨(R u108 Z611 108),Z3690,Z7835,(R u108 Z611 108)⟩,⟨(R u72 Z1230 72),Z5251,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 (R u98 Z2157 98) 108),Z6114,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,⟨(R Z2907 u118 118),Z7209,(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨Z749,Z3881,Z749,Z749⟩,⟨(R u91 Z1421 91),Z5371,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2374,Z6406,Z2374,Z2374⟩,⟨(R u108 Z3098 108),Z7362,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3299,Z7552,(R u65 Z115 65)⟩,⟨(R u27 Z941 27),Z5053,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1592 91),Z5578,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2621,Z6767,Z2621,Z2621⟩⟩,⟨⟨Z462,Z3493,Z7699,Z462⟩,⟨Z1110,Z5154,Z1110,Z1110⟩,⟨(R u108 Z1864 108),Z5772,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2830 u39 39) u53 53),Z7089,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R Z665 u69 69),Z3724,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5303,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2250 108),Z6174,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2936 121),Z7246,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z776,Z4921,Z776,Z776⟩,⟨Z1475,Z5403,Z1475,Z1475⟩,⟨Z2418,(R Z6484 u118 118),Z2418,Z2418⟩,⟨Z3158,(R Z7392 u118 118),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3320,Z7584,(R Z166 u8 8)⟩,⟨Z1001,Z5070,Z1001,Z1001⟩,⟨Z1648,Z5606,Z1648,Z1648⟩,⟨Z2652,Z6810,Z2652,Z2652⟩⟩,⟨⟨Z497,Z3547,Z7729,Z497⟩,⟨Z1156,Z5189,Z1156,Z1156⟩,⟨(R u101 Z1999 101),Z5847,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2859,Z7139,Z2859,Z2859⟩⟩,⟨⟨Z694,Z3795,Z694,Z694⟩,⟨Z1351,Z5327,Z1351,Z1351⟩,⟨(R u108 Z2267 108),Z6264,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2954 57),(R Z7284 u118 118),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z806,Z4953,Z806,Z806⟩,⟨Z1505,Z5436,Z1505,Z1505⟩,⟨Z2444,(R Z6590 u118 118),Z2444,Z2444⟩,⟨(R Z3205 u118 118),Z7428,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3385,Z7625,(R u72 Z331 72)⟩,⟨Z1036,Z5088,Z1036,Z1036⟩,⟨(R (R Z1787 u33 33) u39 39),Z5688,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2674,Z6850,Z2674,Z2674⟩⟩,⟨⟨(R u91 Z555 91),Z3593,Z7803,(R u91 Z555 91)⟩,⟨Z1198,Z5214,Z1198,Z1198⟩,⟨(R Z2112 u97 97),Z5974,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2875,(R Z7167 u118 118),Z2875,Z2875⟩⟩,⟨⟨(R u70 Z714 70),Z3854,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u91 Z1385 91),Z5349,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),(R Z6338 u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7320,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u1 Z836 1),Z4985,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1531,Z5490,Z1531,Z1531⟩,⟨(R u108 Z2473 108),Z6656,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3258,Z7474,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3279,Z7518,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z916,Z5038,Z916,Z916⟩,⟨(R u27 Z1564 27),Z5538,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2577 98),Z6737,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z406,Z3460,Z7673,Z406⟩,⟨(R Z1092 u69 69),Z5129,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R u108 Z1849 108),Z5736,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2740 101),Z7047,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z630,Z3696,(R Z7840 u118 118),Z630⟩,⟨Z1238,Z5256,Z1238,Z1238⟩,⟨(R u98 Z2163 98),Z6128,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z2916 57),Z7219,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z760,Z4905,Z760,Z760⟩,⟨(R u91 Z1425 91),Z5377,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2380 u102 102),Z6434,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z3112 57),Z7372,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3304,Z7556,(R u65 Z125 65)⟩,⟨(R u91 Z964 91),Z5057,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1606,Z5588,Z1606,Z1606⟩,⟨Z2632,Z6773,Z2632,Z2632⟩⟩,⟨⟨Z472,Z3512,Z7706,Z472⟩,⟨(R u70 Z1124 70),Z5173,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z5780,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨Z2837,(R Z7104 u118 118),Z2837,Z2837⟩⟩,⟨⟨(R Z670 u69 69),Z3756,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1307,Z5309,Z1307,Z1307⟩,⟨(R u108 Z2254 108),Z6204,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2941 121),(R Z7262 u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z784,Z4930,Z784,Z784⟩,⟨Z1488,Z5409,Z1488,Z1488⟩,⟨Z2428,Z6503,Z2428,Z2428⟩,⟨Z3175,Z7397,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3326,(R Z7602 u118 118),(R u72 Z184 72)⟩,⟨Z1008,Z5075,Z1008,Z1008⟩,⟨Z1656,Z5636,Z1656,Z1656⟩,⟨Z2656,Z6820,Z2656,Z2656⟩⟩,⟨⟨(R Z507 u66 66),Z3564,Z7770,(R Z507 u66 66)⟩,⟨Z1174,Z5197,Z1174,Z1174⟩,⟨(R u38 Z2022 38),Z5851,(R u38 Z2022 38),(R u38 Z2022 38)⟩,⟨Z2863,Z7146,Z2863,Z2863⟩⟩,⟨⟨Z701,Z3811,Z701,Z701⟩,⟨Z1357,Z5333,Z1357,Z1357⟩,⟨(R u108 Z2272 108),(R Z6284 u118 118),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2974 121),Z7292,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u72 Z812 72),Z4962,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1510,Z5443,Z1510,Z1510⟩,⟨Z2451,Z6608,Z2451,Z2451⟩,⟨(R Z3210 u118 118),Z7440,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u72 Z336 72),Z3412,Z7634,(R u72 Z336 72)⟩,⟨Z1041,Z5104,Z1041,Z1041⟩,⟨(R Z1812 u97 97),Z5695,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2678,Z6859,Z2678,Z2678⟩⟩,⟨⟨Z576,Z3604,Z7807,Z576⟩,⟨Z1203,Z5221,Z1203,Z1203⟩,⟨(R Z2140 u44 44),Z5998,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2879,Z7180,Z2879,Z2879⟩⟩,⟨⟨Z720,Z3861,Z720,Z720⟩,⟨(R u91 Z1390 91),Z5353,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,Z6350,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7329 u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4991,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1536,Z5499,Z1536,Z1536⟩,⟨(R u108 Z2479 108),Z6668,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3263,Z7478,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3283,Z7533,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z924,Z5042,Z924,Z924⟩,⟨(R u27 Z1571 27),Z5550,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u98 Z2587 98),(R Z6745 u118 118),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u65 Z434 65),Z3469,Z7677,(R u65 Z434 65)⟩,⟨Z1096,Z5134,Z1096,Z1096⟩,⟨Z1854,Z5745,Z1854,Z1854⟩,⟨(R Z2748 u118 118),Z7062,(R Z2748 u118 118),(R Z2748 u118 118)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3712,(R Z7846 u118 118),(R (R Z643 u5 5) u45 45)⟩,⟨(R u72 Z1244 72),Z5288,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2195 u44 44),Z6146,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2925 57),Z7227,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z766,Z4910,Z766,Z766⟩,⟨(R u91 Z1429 91),Z5386,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2389,Z6450,Z2389,Z2389⟩,⟨(R u121 Z3137 121),Z7376,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3310,(R Z7564 u118 118),(R u65 Z130 65)⟩,⟨(R u91 Z973 91),Z5061,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1622,Z5592,Z1622,Z1622⟩,⟨Z2644,Z6782,Z2644,Z2644⟩⟩,⟨⟨Z480,Z3524,Z7710,Z480⟩,⟨(R u70 Z1133 70),Z5177,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u101 Z1985 101),Z5786,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2842,Z7112,Z2842,Z2842⟩⟩,⟨⟨Z675,Z3762,Z675,Z675⟩,⟨Z1327,Z5316,Z1327,Z1327⟩,⟨(R u108 Z2259 108),(R Z6224 u118 118),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2945 121),(R Z7269 u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z793,Z4937,Z793,Z793⟩,⟨Z1496,Z5415,Z1496,Z1496⟩,⟨Z2432,(R Z6524 u118 118),Z2432,Z2432⟩,⟨Z3181,(R Z7408 u118 118),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z3351,(R Z7609 u118 118),(R u72 (R u70 Z287 70) 72)⟩,⟨Z1014,Z5079,Z1014,Z1014⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5649,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2663,(R Z6826 u118 118),Z2663,Z2663⟩⟩,⟨⟨(R u27 Z518 27),Z3572,Z7774,(R u27 Z518 27)⟩,⟨Z1187,Z5203,Z1187,Z1187⟩,⟨(R u72 Z2057 72),Z5866,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2867,Z7150,Z2867,Z2867⟩⟩,⟨⟨(R u70 Z705 70),Z3818,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u27 Z1377 27),Z5337,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),Z6298,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2978 121),Z7303,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u72 Z818 72),Z4972,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1515,Z5460,Z1515,Z1515⟩,⟨(R u108 Z2462 108),Z6616,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3234,Z7455,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),Z3418,(R Z7640 u118 118),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1053,Z5111,Z1053,Z1053⟩,⟨(R Z1817 u97 97),Z5703,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2685,Z6869,Z2685,Z2685⟩⟩,⟨⟨(R Z590 u44 44),Z3620,Z7811,(R Z590 u44 44)⟩,⟨Z1214,Z5236,Z1214,Z1214⟩,⟨(R u108 (R u98 Z2145 98) 108),Z6016,(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,⟨Z2892,Z7190,Z2892,Z2892⟩⟩,⟨⟨Z727,Z3866,Z727,Z727⟩,⟨Z1394,Z5359,Z1394,Z1394⟩,⟨(R u38 Z2349 38),Z6372,(R u38 Z2349 38),(R u38 Z2349 38)⟩,⟨Z3074,Z7335,Z3074,Z3074⟩⟩,⟨⟨Z885,Z4995,Z885,Z885⟩,⟨Z1540,Z5507,Z1540,Z1540⟩,⟨(R u121 Z2516 121),Z6684,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3267,(R Z7486 u118 118),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3292,Z7542,Z88⟩,⟨(R Z933 u66 66),Z5048,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u91 Z1585 91),Z5570,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2616,Z6758,Z2616,Z2616⟩⟩,⟨⟨(R u65 Z447 65),Z3475,Z7683,(R u65 Z447 65)⟩,⟨Z1102,Z5141,Z1102,Z1102⟩,⟨(R u108 (R u98 Z1858 98) 108),Z5750,(R u108 (R u98 Z1858 98) 108),(R u108 (R u98 Z1858 98) 108)⟩,⟨Z2813,Z7076,Z2813,Z2813⟩⟩,⟨⟨Z650,Z3718,(R Z7850 u118 118),Z650⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5295,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2203 108),(R Z6158 u118 118),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2932 121),Z7240,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z772,Z4915,Z772,Z772⟩,⟨Z1461,Z5399,Z1461,Z1461⟩,⟨(R (R Z2406 u39 39) u45 45),Z6470,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R u121 Z3144 121),Z7386,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3315,Z7572,(R Z162 u8 8)⟩,⟨(R u91 Z982 91),Z5066,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1642,Z5596,Z1642,Z1642⟩,⟨Z2648,(R Z6790 u118 118),Z2648,Z2648⟩⟩,⟨⟨Z484,Z3540,Z7721,Z484⟩,⟨Z1148,Z5184,Z1148,Z1148⟩,⟨(R u101 Z1995 101),Z5819,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2855,Z7124,Z2855,Z2855⟩⟩,⟨⟨Z683,Z3786,Z683,Z683⟩,⟨Z1344,Z5323,Z1344,Z1344⟩,⟨(R u108 Z2263 108),Z6246,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2949 57),Z7279,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4947,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1501,Z5424,Z1501,Z1501⟩,⟨Z2437,Z6570,Z2437,Z2437⟩,⟨Z3196,Z7417,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3357,(R Z7620 u118 118),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1029,Z5084,Z1029,Z1029⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),Z5667,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,⟨Z2667,Z6835,Z2667,Z2667⟩⟩,⟨⟨(R u91 Z544 91),Z3578,(R Z7788 u118 118),(R u91 Z544 91)⟩,⟨Z1194,Z5208,Z1194,Z1194⟩,⟨(R u121 Z2096 121),Z5872,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2871,(R Z7160 u118 118),Z2871,Z2871⟩⟩,⟨⟨Z710,Z3824,Z710,Z710⟩,⟨(R u91 Z1381 91),Z5345,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),Z6318,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2982 121),Z7312,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u72 Z823 72),Z4979,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1524,Z5477,Z1524,Z1524⟩,⟨(R u108 Z2467 108),Z6624,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3245,Z7464,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),Z3437,Z7654,(R u72 (R u70 Z391 70) 72)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5119,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1828,Z5714,Z1828,Z1828⟩,⟨Z2691,Z6873,Z2691,Z2691⟩⟩,⟨⟨(R u108 Z606 108),Z3649,(R Z7815 u118 118),(R u108 Z606 108)⟩,⟨(R Z1224 u8 8),Z5244,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u98 Z2152 98),Z6026,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2902,Z7196,Z2902,Z2902⟩⟩,⟨⟨Z738,Z3875,Z738,Z738⟩,⟨(R u27 Z1398 27),Z5363,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2362,(R Z6391 u118 118),Z2362,Z2362⟩,⟨Z3091,Z7347,Z3091,Z3091⟩⟩,⟨⟨Z904,Z5000,Z904,Z904⟩,⟨Z1546,Z5516,Z1546,Z1546⟩,⟨(R u121 Z2529 121),Z6698,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3271,(R Z7498 u118 118),Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3276,(R Z7509 u118 118),(R u1 Z9 1)⟩,⟨Z909,Z5029,Z909,Z909⟩,⟨Z1552,Z5529,Z1552,Z1552⟩,⟨(R Z2565 u34 34),Z6734,(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R u72 Z397 72),Z3447,(R Z7664 u118 118),(R u72 Z397 72)⟩,⟨Z1077,Z5125,Z1077,Z1077⟩,⟨(R u108 (R u98 Z1846 98) 108),Z5730,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨Z2698,(R Z6882 u118 118),Z2698,Z2698⟩⟩,⟨⟨Z612,Z3691,Z7836,Z612⟩,⟨(R u72 Z1233 72),Z5252,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 (R u98 Z2158 98) 108),Z6118,(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,⟨(R Z2908 u118 118),(R Z7212 u118 118),(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨Z751,Z3886,Z751,Z751⟩,⟨(R u91 Z1422 91),Z5372,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2376 u102 102),Z6418,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3100,Z7364,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3301,Z7553,(R u65 Z116 65)⟩,⟨(R u27 Z945 27),Z5054,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1596 91),Z5579,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2623,Z6768,Z2623,Z2623⟩⟩,⟨⟨Z465,Z3495,Z7701,Z465⟩,⟨Z1113,Z5165,Z1113,Z1113⟩,⟨(R u101 Z1895 101),Z5774,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2832 u39 39) u53 53),(R Z7092 u118 118),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨(R Z666 u69 69),Z3743,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5304,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2251 108),Z6178,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2938 121),Z7247,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z777,Z4922,Z777,Z777⟩,⟨Z1476,Z5404,Z1476,Z1476⟩,⟨Z2420,Z6486,Z2420,Z2420⟩,⟨Z3172,Z7393,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3321,(R Z7585 u118 118),(R Z167 u8 8)⟩,⟨Z1002,Z5071,Z1002,Z1002⟩,⟨Z1651,Z5613,Z1651,Z1651⟩,⟨Z2653,Z6812,Z2653,Z2653⟩⟩,⟨⟨Z501,Z3548,(R Z7730 u118 118),Z501⟩,⟨Z1158,Z5190,Z1158,Z1158⟩,⟨(R u101 Z2000 101),Z5848,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2860,(R Z7142 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R Z697 u6 6),Z3799,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1354,Z5328,Z1354,Z1354⟩,⟨(R u108 Z2269 108),Z6270,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2955 57),(R Z7287 u118 118),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u72 Z808 72),Z4954,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1506,Z5437,Z1506,Z1506⟩,⟨Z2445,(R Z6591 u118 118),Z2445,Z2445⟩,⟨(R Z3206 u118 118),(R Z7431 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3386,(R Z7627 u118 118),(R u72 Z332 72)⟩,⟨Z1037,Z5100,Z1037,Z1037⟩,⟨(R (R Z1788 u33 33) u39 39),Z5689,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2675,(R Z6853 u118 118),Z2675,Z2675⟩⟩,⟨⟨(R u91 Z557 91),Z3596,Z7804,(R u91 Z557 91)⟩,⟨Z1199,Z5215,Z1199,Z1199⟩,⟨Z2117,Z5978,Z2117,Z2117⟩,⟨Z2876,(R Z7170 u118 118),Z2876,Z2876⟩⟩,⟨⟨(R u70 Z715 70),Z3858,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u91 Z1387 91),Z5350,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,(R Z6339 u118 118),Z2325,Z2325⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7323,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u1 Z840 1),Z4986,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1532,Z5491,Z1532,Z1532⟩,⟨(R u108 Z2474 108),(R Z6662 u118 118),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3259,Z7475,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3280,(R Z7519 u118 118),(R u65 Z25 65)⟩,⟨Z918,Z5039,Z918,Z918⟩,⟨(R u27 Z1565 27),Z5540,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2581 98),Z6740,(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨(R u1 Z411 1),Z3462,Z7674,(R u1 Z411 1)⟩,⟨(R Z1093 u69 69),Z5131,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨Z1851,Z5737,Z1851,Z1851⟩,⟨(R u101 Z2742 101),(R Z7050 u118 118),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R Z639 u5 5),Z3707,(R Z7841 u118 118),(R Z639 u5 5)⟩,⟨(R u72 Z1239 72),Z5258,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2170,Z6134,Z2170,Z2170⟩,⟨(R u57 Z2917 57),Z7221,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z761,Z4907,Z761,Z761⟩,⟨(R u91 Z1426 91),Z5378,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2381 u102 102),(R Z6438 u118 118),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z3118 57),Z7373,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3305,(R Z7558 u118 118),(R u65 Z126 65)⟩,⟨(R u91 Z967 91),Z5058,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1614,Z5589,Z1614,Z1614⟩,⟨Z2639,Z6774,Z2639,Z2639⟩⟩,⟨⟨Z473,Z3517,Z7707,Z473⟩,⟨Z1126,Z5174,Z1126,Z1126⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5783,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2839,Z7107,Z2839,Z2839⟩⟩,⟨⟨Z671,Z3757,Z671,Z671⟩,⟨Z1318,Z5310,Z1318,Z1318⟩,⟨(R u108 Z2255 108),Z6210,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2942 121),Z7266,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z787,Z4931,Z787,Z787⟩,⟨Z1493,Z5412,Z1493,Z1493⟩,⟨Z2429,Z6504,Z2429,Z2429⟩,⟨Z3176,Z7402,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3337,Z7606,(R u72 Z185 72)⟩,⟨Z1009,Z5076,Z1009,Z1009⟩,⟨Z1657,Z5637,Z1657,Z1657⟩,⟨Z2657,Z6821,Z2657,Z2657⟩⟩,⟨⟨(R Z509 u66 66),Z3568,Z7771,(R Z509 u66 66)⟩,⟨Z1175,Z5198,Z1175,Z1175⟩,⟨(R (R Z2036 u8 8) u39 39),Z5852,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2864,Z7147,Z2864,Z2864⟩⟩,⟨⟨(R u70 Z702 70),Z3813,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1358,Z5334,Z1358,Z1358⟩,⟨(R u108 Z2273 108),Z6286,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2975 121),Z7296,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u72 Z814 72),Z4963,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1511,Z5452,Z1511,Z1511⟩,⟨Z2455,Z6610,Z2455,Z2455⟩,⟨Z3211,(R Z7441 u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3413,Z7635,(R Z352 u69 69)⟩,⟨Z1042,Z5107,Z1042,Z1042⟩,⟨(R Z1813 u97 97),Z5696,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2679,(R Z6860 u118 118),Z2679,Z2679⟩⟩,⟨⟨Z579,Z3613,Z7808,Z579⟩,⟨Z1206,Z5228,Z1206,Z1206⟩,⟨(R (R Z2141 u34 34) u44 44),Z6000,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,⟨Z2881,Z7182,Z2881,Z2881⟩⟩,⟨⟨Z724,Z3862,Z724,Z724⟩,⟨(R u91 Z1391 91),Z5356,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u38 Z2343 38),Z6354,(R u38 Z2343 38),(R u38 Z2343 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7330,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z868 65),Z4992,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1537,Z5503,Z1537,Z1537⟩,⟨(R u108 Z2480 108),(R Z6678 u118 118),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3264,(R Z7480 u118 118),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3284,(R Z7536 u118 118),(R u1 Z37 1)⟩,⟨Z927,Z5043,Z927,Z927⟩,⟨(R u27 Z1572 27),Z5567,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2589 u118 118),Z6753,(R Z2589 u118 118),(R Z2589 u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3470,Z7678,(R u65 Z437 65)⟩,⟨Z1097,Z5135,Z1097,Z1097⟩,⟨(R u108 (R u98 Z1855 98) 108),Z5747,(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨(R Z2775 u53 53),(R Z7065 u118 118),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3713,(R Z7847 u118 118),(R (R Z644 u5 5) u45 45)⟩,⟨Z1245,Z5292,Z1245,Z1245⟩,⟨(R u108 Z2197 108),Z6148,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2926 57),Z7230,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z768,Z4911,Z768,Z768⟩,⟨Z1446,Z5388,Z1446,Z1446⟩,⟨Z2392,Z6452,Z2392,Z2392⟩,⟨(R u121 Z3138 121),Z7383,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z139,Z3311,(R Z7565 u118 118),Z139⟩,⟨(R u91 Z977 91),Z5062,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1623,Z5593,Z1623,Z1623⟩,⟨Z2645,Z6784,Z2645,Z2645⟩⟩,⟨⟨Z481,Z3525,Z7718,Z481⟩,⟨(R u70 Z1135 70),Z5178,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u101 Z1986 101),Z5787,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2847,(R Z7115 u118 118),Z2847,Z2847⟩⟩,⟨⟨Z677,Z3763,Z677,Z677⟩,⟨Z1329,Z5317,Z1329,Z1329⟩,⟨(R u108 Z2260 108),Z6234,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2946,Z7270,Z2946,Z2946⟩⟩,⟨⟨Z796,Z4939,Z796,Z796⟩,⟨Z1498,Z5416,Z1498,Z1498⟩,⟨Z2433,Z6526,Z2433,Z2433⟩,⟨Z3187,Z7412,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102),Z3352,Z7610,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u102 102)⟩,⟨Z1018,Z5081,Z1018,Z1018⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z5656,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,⟨Z2664,Z6830,Z2664,Z2664⟩⟩,⟨⟨(R u27 Z522 27),Z3574,Z7775,(R u27 Z522 27)⟩,⟨Z1188,Z5204,Z1188,Z1188⟩,⟨(R Z2058 u102 102),Z5869,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2868,Z7151,Z2868,Z2868⟩⟩,⟨⟨(R u70 Z706 70),Z3820,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u91 Z1378 91),Z5339,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),Z6302,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2979 121),(R Z7304 u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z819,Z4976,Z819,Z819⟩,⟨Z1516,Z5462,Z1516,Z1516⟩,⟨Z2464,(R Z6618 u118 118),Z2464,Z2464⟩,⟨Z3239,(R Z7458 u118 118),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z3432,Z7641,(R u72 (R u70 Z383 70) 72)⟩,⟨(R Z1063 u5 5),Z5113,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨Z2686,Z6870,Z2686,Z2686⟩⟩,⟨⟨(R u108 Z598 108),Z3642,(R Z7812 u118 118),(R u108 Z598 108)⟩,⟨Z1216,Z5240,Z1216,Z1216⟩,⟨(R u108 Z2147 108),(R Z6018 u118 118),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2893,Z7191,Z2893,Z2893⟩⟩,⟨⟨Z728,Z3868,Z728,Z728⟩,⟨(R u27 Z1395 27),Z5360,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2352 u45 45),Z6378,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R Z3075 u44 44),Z7337,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z888,Z4996,Z888,Z888⟩,⟨Z1541,Z5508,Z1541,Z1541⟩,⟨(R u121 Z2519 121),(R Z6690 u118 118),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3268,(R Z7487 u118 118),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3293,(R Z7543 u118 118),(R u1 Z89 1)⟩,⟨(R Z934 u66 66),Z5049,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u91 Z1586 91),Z5571,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2618,Z6759,Z2618,Z2618⟩⟩,⟨⟨(R u65 Z450 65),Z3488,(R Z7685 u118 118),(R u65 Z450 65)⟩,⟨Z1104,Z5144,Z1104,Z1104⟩,⟨(R u108 (R u98 Z1859 98) 108),Z5751,(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨Z2824,(R Z7079 u118 118),Z2824,Z2824⟩⟩,⟨⟨Z654,Z3719,(R Z7852 u118 118),Z654⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5296,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2205 108),(R Z6160 u118 118),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2933 121),Z7242,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z773,Z4916,Z773,Z773⟩,⟨Z1467,Z5400,Z1467,Z1467⟩,⟨Z2411,Z6472,Z2411,Z2411⟩,⟨(R u121 Z3149 121),Z7387,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3316,(R Z7575 u118 118),(R Z163 u8 8)⟩,⟨Z985,Z5067,Z985,Z985⟩,⟨Z1644,Z5599,Z1644,Z1644⟩,⟨Z2649,Z6798,Z2649,Z2649⟩⟩,⟨⟨Z485,Z3543,Z7722,Z485⟩,⟨Z1149,Z5185,Z1149,Z1149⟩,⟨(R u101 Z1996 101),Z5839,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2856,(R Z7125 u118 118),Z2856,Z2856⟩⟩,⟨⟨Z684,Z3787,Z684,Z684⟩,⟨Z1345,Z5324,Z1345,Z1345⟩,⟨(R u108 Z2264 108),Z6250,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2950 57),(R Z7280 u118 118),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4948,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1502,Z5427,Z1502,Z1502⟩,⟨Z2438,Z6572,Z2438,Z2438⟩,⟨Z3197,(R Z7420 u118 118),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3359,Z7621,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1030,Z5085,Z1030,Z1030⟩,⟨Z1765,Z5669,Z1765,Z1765⟩,⟨Z2670,(R Z6836 u118 118),Z2670,Z2670⟩⟩,⟨⟨(R u91 Z546 91),Z3579,(R Z7791 u118 118),(R u91 Z546 91)⟩,⟨Z1195,Z5209,Z1195,Z1195⟩,⟨(R u121 Z2100 121),Z5958,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2872,Z7161,Z2872,Z2872⟩⟩,⟨⟨(R u70 Z711 70),Z3825,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u91 Z1382 91),Z5346,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),Z6320,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2998,Z7314,Z2998,Z2998⟩⟩,⟨⟨Z826,Z4980,Z826,Z826⟩,⟨Z1526,Z5481,Z1526,Z1526⟩,⟨(R u108 Z2468 108),Z6626,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3246,(R Z7465 u118 118),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),Z3441,(R Z7657 u118 118),(R u72 (R u70 Z392 70) 72)⟩,⟨(R (R Z1068 u5 5) u53 53),Z5120,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1837,Z5715,Z1837,Z1837⟩,⟨Z2692,(R Z6875 u118 118),Z2692,Z2692⟩⟩,⟨⟨(R u108 Z607 108),Z3651,(R Z7816 u118 118),(R u108 Z607 108)⟩,⟨(R Z1225 u8 8),Z5245,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 (R u98 Z2154 98) 108),Z6102,(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,⟨Z2903,(R Z7199 u118 118),Z2903,Z2903⟩⟩,⟨⟨Z739,Z3876,Z739,Z739⟩,⟨(R u27 Z1401 27),Z5366,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2365,Z6394,Z2365,Z2365⟩,⟨(R u108 Z3092 108),Z7349,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z905,Z5003,Z905,Z905⟩,⟨Z1547,Z5523,Z1547,Z1547⟩,⟨(R Z2537 u97 97),(R Z6702 u118 118),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3272,Z7501,Z3272,Z3272⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36484 ok36484)
