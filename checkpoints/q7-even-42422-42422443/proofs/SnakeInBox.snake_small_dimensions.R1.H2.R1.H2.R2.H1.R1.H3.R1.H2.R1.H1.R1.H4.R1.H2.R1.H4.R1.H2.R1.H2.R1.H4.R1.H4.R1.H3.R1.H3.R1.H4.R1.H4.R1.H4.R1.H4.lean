import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s24260 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 837764097751072812) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 981871586225848350) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 1022418280012775438) (lf 4765294659) (lf 4765294659)) (node (lf 17114734831) (lf 8560226086891635212320) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403045515) (lf 1080963973643681797) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 1026915279752052780) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 124809335046180) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 135256306679992)) (node (node (lf 14161240211) (lf 112155958018053) (lf 14161240211) (lf 14161240211)) (node (lf 3825639445) (lf 8855419040162426601526) (lf 3825639445) (lf 3825639445)) (node (lf 1558297154224275530) (lf 7010438366023221690382) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457325)) (node (node (lf 52229017165847) (lf 1035947769988956250) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362559541) (lf 1144019866924793920) (lf 4362559541) (lf 4362559541)) (node (lf 9003074085041039229092) (lf 7231844335302459260950) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342697))) (node (node (node (lf 1597579) (lf 1026915281966759980) (lf 1597579) (lf 1597579)) (node (lf 12282290339) (lf 7084360466799689891884) (lf 12282290339) (lf 12282290339)) (node (lf 1026932878448541828) (lf 1022431474555158548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507057856689) (lf 7674674293757002055728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7527046280383705464964) (lf 102263641767994) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819161231) (lf 8043618184630142189620) (lf 12819161231) (lf 12819161231)) (node (lf 131406606508239) (lf 1022431476434206768) (lf 131406606508239) (lf 131406606508239)) (lf 1040449)) (node (node (lf 100066162565254) (lf 113255469662213) (lf 100066162565254) (lf 100066162565254)) (node (lf 34638441930775) (lf 7600977394952135344186) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832853197) (lf 7010483402019495477262) (lf 14832853197) (lf 14832853197)) (lf 3309887)) (node (node (lf 88521357615247) (lf 1144039658738401380) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956063) (lf 1144026463994544204) (lf 69823350956063) (lf 69823350956063)) (node (lf 62129454243941) (lf 990899680227917846) (lf 62129454243941) (lf 62129454243941)) (lf 3408255))) (node (node (node (lf 319495) (lf 864790093561856052) (lf 319495) (lf 319495)) (node (lf 11879653543) (lf 9371765739143089799212) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 1022439171270885398) (lf 7047028807) (lf 7047028807)) (node (lf 2056439) (lf 990899682912272446) (lf 2056439) (lf 2056439))) (node (node (lf 3288473615) (lf 1144016568994218042) (lf 3288473615) (lf 3288473615)) (node (lf 16174686381) (lf 981883680853753908) (lf 16174686381) (lf 16174686381)) (node (lf 12396576851988690042896) (lf 1022439174357893188) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293453)) (node (node (lf 14698143899) (lf 1144027564110495822) (lf 14698143899) (lf 14698143899)) (node (lf 9076626847213796245654) (lf 1144016568389910586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587355) (lf 990896381156114446) (lf 17114587355) (lf 17114587355)) (lf 3375445)) (node (node (lf 8191210140077751713934) (lf 9371720695450234617886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325111) (lf 139646433149012) (lf 12819325111) (lf 12819325111)) (node (lf 811051) (lf 990893083426488346) (lf 811051) (lf 811051)) (lf 774706006252159006))) (node (node (node (lf 1187975) (lf 1080962874132037637) (lf 1187975) (lf 1187975)) (node (lf 1532075) (lf 8486367059599694495788) (lf 1532075) (lf 1532075)) (node (lf 14698504331) (lf 1130504672277626912) (lf 14698504331) (lf 14698504331)) (node (lf 8523800663) (lf 8560226107782356140102) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027071633) (lf 1026926274868150277) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 8855274924974350483510) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 990869992742436876) (lf 6107586579) (lf 6107586579)) (lf 3162395)) (node (node (lf 14832378005) (lf 119855827861590) (lf 14832378005) (lf 14832378005)) (node (lf 12953526441) (lf 8855355995265201438784) (lf 12953526441) (lf 12953526441)) (node (lf 827491) (lf 7231862348601457147924) (lf 827491) (lf 827491)) (lf 3539291)) (node (node (lf 2886000675) (lf 7600923336363444011038) (lf 2886000675) (lf 2886000675)) (node (lf 532537) (lf 1022405085738827788) (lf 532537) (lf 532537)) (node (lf 1663147) (lf 990893083829141536) (lf 1663147) (lf 1663147)) (lf 86870478995486)))) (node (node (node (node (lf 286739) (lf 864785695515344940) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 1026907583170658334) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 124809334865934) (lf 13624729795) (lf 13624729795)) (node (lf 16040911055) (lf 990893084097576996) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 1144014369366392837) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 8855419034664868462636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784583) (lf 1022418281623388198) (lf 52232238784583) (lf 52232238784583)) (lf 2089087)) (node (node (lf 12147925139) (lf 981896877879017548) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740181) (lf 9371972910223507357750) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765570287405265141786) (lf 990874390923231246) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309873)) (node (node (lf 17044242358287) (lf 1080983766396960858) (lf 17044242358287) (lf 17044242358287)) (node (lf 483381) (lf 9371927879724791709760) (lf 483381) (lf 483381)) (node (lf 1892455) (lf 8191075027137100775446) (lf 1892455) (lf 1892455)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 1080958476085460997) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 8855247897879028072492) (lf 1384489) (lf 1384489)) (node (lf 47834057990211) (lf 1022401787874983958) (lf 47834057990211) (lf 47834057990211)) (node (lf 1085498367919587504) (lf 990899681972748336) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 81605370651179753903570950) (lf 981886982274367546) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1071961176731369614) (lf 9371783757939645825076) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125297862) (lf 1022421581366280248) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3195139)) (node (node (lf 3825410071) (lf 981897977390645326) (lf 3825410071) (lf 3825410071)) (node (lf 30239992635415) (lf 8486421110491804434490) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 990879888481452046) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 122606218076311) (lf 1144040758115811430) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216672799) (lf 9372026965513663807564) (lf 69823216672799) (lf 69823216672799)) (node (lf 132506789404901) (lf 990906277297782806) (lf 132506789404901) (lf 132506789404901)) (lf 3539327))) (node (node (node (lf 1368199) (lf 927840488210939956) (lf 1368199) (lf 1368199)) (node (lf 12416524453) (lf 837764094462738476) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1022408385213284378) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 8191291221909447508030) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 927847081589604357) (lf 5435957261) (lf 5435957261)) (node (lf 16174817457) (lf 1144013269855027252) (lf 16174817457) (lf 16174817457)) (node (lf 16174948559) (lf 1022439174492110918) (lf 16174948559) (lf 16174948559)) (lf 3244303)) (node (node (lf 14698111115) (lf 119852807913477) (lf 14698111115) (lf 14698111115)) (node (lf 94298575369917379513745432) (lf 8486529196882861523002) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 17114587295) (lf 990900779202691086) (lf 17114587295) (lf 17114587295)) (lf 3490133)) (node (node (lf 1297071879269629968) (lf 8855247890182446678046) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 17114325179) (lf 1144046255204073556) (lf 17114325179) (lf 17114325179)) (node (lf 1941731) (lf 999920073890840602) (lf 1941731) (lf 1941731)) (lf 837756401169678366))) (node (node (node (lf 1384593) (lf 1144013270325116980) (lf 1384593) (lf 1384593)) (node (lf 1417261) (lf 918828887621337132) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104516) (lf 120957017284640) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7986667575) (lf 999920077514719312) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 1035933476337795136) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 8043645207327418089526) (lf 12148170915) (lf 12148170915)) (node (lf 186922681647172) (lf 8191075021639542636556) (lf 186922681647172) (lf 186922681647172)) (lf 3244321)) (node (node (lf 990879889287708812) (lf 126452763508822) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228341787) (lf 8412643144694621651008) (lf 4228341787) (lf 4228341787)) (node (lf 1876195) (lf 999920073488187412) (lf 1876195) (lf 1876195)) (lf 3391845)) (node (node (lf 12013854883) (lf 8412580075608140677150) (lf 12013854883) (lf 12013854883)) (node (lf 35737953509409) (lf 1022424876948422668) (lf 35737953509409) (lf 35737953509409)) (node (lf 16175177901) (lf 7674701306558673305632) (lf 16175177901) (lf 16175177901)) (lf 1026907585385365534)))) (node (node (node (node (lf 1335429) (lf 927836090164428844) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 8855419026968287068190) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 46734412161093) (lf 1022405086275698708) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958095) (lf 990906278237306916) (lf 1958095) (lf 1958095))) (node (node (lf 81000834017446539126980612) (lf 864793391962521658) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243179) (lf 9371981911925203976236) (lf 12819243179) (lf 12819243179)) (node (lf 52232104501263) (lf 1022431475763118118) (lf 52232104501263) (lf 52232104501263)) (lf 140204310257855)) (node (node (lf 47832447049751) (lf 1080976069681348684) (lf 47832447049751) (lf 47832447049751)) (node (lf 828761849185206420) (lf 7600923351756606799930) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610245066955) (lf 6493947546356924235790) (lf 122610245066955) (lf 122610245066955)) (lf 3178809)) (node (node (lf 52228882915343) (lf 1035953265466703877) (lf 52228882915343) (lf 52228882915343)) (node (lf 532525) (lf 8855473088855513284672) (lf 532525) (lf 532525)) (node (lf 108203214782563297027211302) (lf 7674674279463350894614) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506547))) (node (node (node (lf 565253) (lf 1144008872278605868) (lf 565253) (lf 565253)) (node (lf 7046766631) (lf 7527091331768779194412) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 1022413882503069718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1085497268139327664) (lf 999920075367235632) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10671497359) (lf 1026922978682372154) (lf 10671497359) (lf 10671497359)) (node (lf 11215908654132547092496) (lf 864790090273521716) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8781650092566125265038) (lf 1044959920468590648) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3514795)) (node (node (lf 1269787) (lf 1035941170838618117) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 8855364999165921312826) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451407) (lf 7674593210272011567118) (lf 69825364451407) (lf 69825364451407)) (lf 3375437)) (node (node (lf 105014031999119) (lf 1144046255808168048) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691405471) (lf 1026933971449725006) (lf 106115691405471) (lf 106115691405471)) (node (lf 16175145189) (lf 7010483408616565243930) (lf 16175145189) (lf 16175145189)) (lf 105562176487429))) (node (node (node (lf 204805) (lf 98964972683316) (lf 204805) (lf 204805)) (node (lf 15637881001) (lf 8855274919476792344620) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 1022431474957811738) (lf 13893214411) (lf 13893214411)) (node (lf 1859763) (lf 8191246189211708604484) (lf 1859763) (lf 1859763))) (node (node (lf 9731956877) (lf 105562042433600) (lf 9731956877) (lf 9731956877)) (node (lf 106114751766673) (lf 9371972909123995729972) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432081) (lf 1044959922079203408) (lf 14027432081) (lf 14027432081)) (lf 3277077)) (node (node (lf 8043618172539877081226) (lf 126450682986501) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288719541) (lf 9371981919621785370682) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 5903633724897170210836) (lf 1827037) (lf 1827037)) (lf 3473751)) (node (node (lf 1319071) (lf 8855256897381701435422) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 1144046255204073558) (lf 17114325151) (lf 17114325151)) (node (lf 1958115) (lf 990882088712699936) (lf 1958115) (lf 1958115)) (lf 918821194328277022))) (node (node (node (lf 1812045835) (lf 864791192939266102) (lf 1812045835) (lf 1812045835)) (node (lf 3288703013) (lf 9371864818334892130348) (lf 3288703013) (lf 3288703013)) (node (lf 1495239061920055308) (lf 1044959918857977888) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 17114783975)) (node (node (lf 10134659219) (lf 1144019866924613637) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 918834385179476022) (lf 12282388627) (lf 12282388627)) (node (lf 186922681532436) (lf 990893082486964236) (lf 186922681532436) (lf 186922681532436)) (lf 3178789)) (node (node (lf 120957017686156) (lf 131950455947350) (lf 120957017686156) (lf 120957017686156)) (node (lf 11584834533905444192282) (lf 105558888316992) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876069) (lf 7231817313704694988822) (lf 1876069) (lf 1876069)) (lf 3359079)) (node (node (lf 55528894341157) (lf 7600977379558972555294) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691389105) (lf 124809334849548) (lf 106115691389105) (lf 106115691389105)) (node (lf 1080994217999302828) (lf 7674728328156437577760) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1080950780913909790)))) (node (node (node (node (lf 1335431) (lf 94566926172204) (lf 1335431) (lf 1335431)) (node (lf 10847144912192706764806) (lf 8855473070163815612446) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 125907840311491) (lf 1022418280415428628) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584161841) (lf 990900780813303846) (lf 7584161841) (lf 7584161841))) (node (node (lf 11611021453) (lf 927843783054671877) (lf 11611021453) (lf 11611021453)) (node (lf 12819243151) (lf 9371765743541136310324) (lf 12819243151) (lf 12819243151)) (node (lf 122609573945547) (lf 1022418282294476848) (lf 122609573945547) (lf 122609573945547)) (lf 1148555360443547838)) (node (node (lf 100615985488019) (lf 1144026464598868044) (lf 100615985488019) (lf 100615985488019)) (node (lf 1098977826827436180) (lf 8412580091001303466042) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675162) (lf 7674539167076483022862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391803)) (node (node (lf 52231030431767) (lf 1080989263820882020) (lf 52231030431767) (lf 52231030431767)) (node (lf 35738356244511) (lf 9371873843126332932172) (lf 35738356244511) (lf 35738356244511)) (node (lf 8781695141208057757862) (lf 7674701301061115166742) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3219847))) (node (node (node (lf 1613957) (lf 837768495663366196) (lf 1613957) (lf 1613957)) (node (lf 3825606697) (lf 8043600165833586163756) (lf 3825606697) (lf 3825606697)) (node (lf 126457193447558) (lf 1022431474689376278) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056437) (lf 990900782021263416) (lf 2056437) (lf 2056437))) (node (node (lf 7600770206283894702214) (lf 1080966174076698682) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91882494649641645356941328) (lf 8855301945472603127860) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62127843434573) (lf 1044959920871243838) (lf 62127843434573) (lf 62127843434573)) (lf 3260681)) (node (node (lf 10404368998033136959498) (lf 1080977169192976462) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015642742935) (lf 1080966172667183162) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641437727) (lf 990888684574605326) (lf 52232641437727) (lf 52232641437727)) (lf 3440975)) (node (node (lf 8191075032088930599054) (lf 7084324430306089467934) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200686117047) (lf 9371927887421373104206) (lf 140200686117047) (lf 140200686117047)) (node (lf 909411) (lf 990879889286758426) (lf 909411) (lf 909411)) (lf 125353386082309))) (node (node (node (lf 335889) (lf 1026919680013271092) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 864785692092792876) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 1022407286104293408) (lf 13893198019) (lf 13893198019)) (node (lf 2007221) (lf 999920076709412932) (lf 2007221) (lf 2007221))) (node (node (lf 10805715085) (lf 105562176667712) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 7527109351664846848054) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 127558584336488) (lf 1728595) (lf 1728595)) (lf 3227927)) (node (node (lf 10403094669) (lf 139646433132549) (lf 10403094669) (lf 10403094669)) (node (lf 12416639145) (lf 918839882871832640) (lf 12416639145) (lf 12416639145)) (node (lf 1810641) (lf 6789122476433113088020) (lf 1810641) (lf 1810641)) (lf 3391835)) (node (node (lf 1581217) (lf 8486340030305348829214) (lf 1581217) (lf 1581217)) (node (lf 4362592305) (lf 1022395190134030348) (lf 4362592305) (lf 4362592305)) (node (lf 1859787) (lf 7674638256163890004000) (lf 1859787) (lf 1859787)) (lf 86867055984645))) (node (node (node (lf 9597722763) (lf 927841587856785462) (lf 9597722763) (lf 9597722763)) (node (lf 11068262641749675245580) (lf 8412643133699505373228) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 1022424878559035428) (lf 121510062301325) (lf 121510062301325)) (lf 2023609)) (node (node (lf 10403111059) (lf 927853678659469317) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1080963973643927606) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 999920072951316492) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309861)) (node (node (lf 34636831121435) (lf 1026940568519524357) (lf 34636831121435) (lf 34636831121435)) (node (lf 1126004372998078618) (lf 1144019866924777536) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1603336999258325028) (lf 8191048005539336503318) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506535)) (node (node (lf 99517145063587) (lf 8043708244528061857822) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115624272032) (lf 1022401787338113038) (lf 106115624272032) (lf 106115624272032)) (node (lf 8523735143) (lf 990900780410650656) (lf 8523735143) (lf 8523735143)) (lf 810742499852582956))))) (node (node (node (node (node (lf 155655) (lf 864785690750451717) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 1080950779504394270) (lf 125905692598437) (lf 125905692598437)) (node (lf 13356277955) (lf 1022424877082640398) (lf 13356277955) (lf 13356277955)) (node (lf 16175194319) (lf 999920074293493792) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 1080963975053443126) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 1080958476085805100) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1022439172210409508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2089211)) (node (node (lf 7748434236364146507923) (lf 112159112216652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 9371927874227233570870) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558297154224275482) (lf 7231799294908138962958) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211569)) (node (node (lf 34636831121423) (lf 1035947770123173978) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362559533) (lf 8412697187890150195264) (lf 4362559533) (lf 4362559533)) (node (lf 8707908163813707907236) (lf 7305631311597431685142) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359083))) (node (node (node (lf 1335443) (lf 1026915282100977708) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 7527082324569524437036) (lf 15503515811) (lf 15503515811)) (node (lf 125358017388676) (lf 124809334915092) (lf 125358017388676) (lf 125358017388676)) (node (lf 132507057660081) (lf 990893084902883376) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1171471) (lf 102263507566650) (lf 1171471) (lf 1171471)) (node (lf 855780697633505422) (lf 8412553066105004310580) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122609573945487) (lf 124809335144496) (lf 122609573945487) (lf 122609573945487)) (lf 8523751489)) (node (node (lf 819742003734659206) (lf 113258623844430) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772698647) (lf 918836584202731578) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810651) (lf 7231844330904412749838) (lf 1810651) (lf 1810651)) (lf 3350935)) (node (node (lf 105014166282391) (lf 1080990361923141637) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638576148511) (lf 1080976068271849548) (lf 34638576148511) (lf 34638576148511)) (node (lf 13282128667113555558440) (lf 8560172038198548529174) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3441023))) (node (node (node (lf 581639) (lf 918833285130780677) (lf 581639) (lf 581639)) (node (lf 12416524455) (lf 7084387488397454164012) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 1044959918186889238) (lf 5436416069) (lf 5436416069)) (node (lf 2023651) (lf 8560172060188781084734) (lf 2023651) (lf 2023651))) (node (node (lf 5435957263) (lf 918839882200645637) (lf 5435957263) (lf 5435957263)) (node (lf 12953460905) (lf 1080962874132299828) (lf 12953460905) (lf 12953460905)) (node (lf 12396716465226540187664) (lf 1044959921273897028) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3326221)) (node (node (lf 12550627475) (lf 5772050437) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 8486484160886587736122) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967070879) (lf 8191210130727875624974) (lf 14967070879) (lf 14967070879)) (lf 3391829)) (node (node (lf 10625612834976808763408) (lf 6715425577628246376478) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 105015911309471) (lf 1080983764853276756) (lf 105015911309471) (lf 105015911309471)) (node (lf 614443) (lf 990896381961420826) (lf 614443) (lf 614443)) (lf 774706006386376734))) (node (node (node (lf 1384583) (lf 1080962875541815348) (lf 1384583) (lf 1384583)) (node (lf 1400971) (lf 8855301941074556616748) (lf 1400971) (lf 1400971)) (node (lf 8043708269824413548682) (lf 1022424878290599968) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800631) (lf 999920076843630662) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027202705) (lf 1026926277083037760) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 9371783759039157452854) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 990874390789013516) (lf 14698569923) (lf 14698569923)) (lf 3522847)) (node (node (lf 14832377997) (lf 125351037157381) (lf 14832377997) (lf 14832377997)) (node (lf 864792845495992488) (lf 9371864829330008408128) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 843875) (lf 990893083023835156) (lf 843875) (lf 843875)) (lf 3318163)) (node (node (lf 11208532131) (lf 864777995511398430) (lf 11208532131) (lf 11208532131)) (node (lf 4362477601) (lf 1022407284762116108) (lf 4362477601) (lf 4362477601)) (node (lf 9224444023323630321834) (lf 8191183119025716002848) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 981871589111578654)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828887084204037) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 1080950779504410654) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 1022439170734014478) (lf 14161600707) (lf 14161600707)) (node (lf 1958119) (lf 7231979450987862016036) (lf 1958119) (lf 1958119))) (node (node (lf 1155085) (lf 1144014369836744758) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 9371927868729675431980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535523106831) (lf 1022421580158320678) (lf 44535523106831) (lf 44535523106831)) (lf 8523800687)) (node (node (lf 98966046916740) (lf 1026932871938015237) (lf 98966046916740) (lf 98966046916740)) (node (lf 99517816152213) (lf 8855473083357955145782) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610379350227) (lf 8191029986742780477454) (lf 122610379350227) (lf 122610379350227)) (lf 3408183)) (node (node (lf 34636696870935) (lf 1144034160575987717) (lf 34636696870935) (lf 34636696870935)) (node (lf 483373) (lf 8486529200181396406336) (lf 483373) (lf 483373)) (node (lf 57731273252903) (lf 8560009908611962896406) (lf 57731273252903) (lf 57731273252903)) (lf 3359091))) (node (node (node (lf 106501) (lf 1080958477495304236) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 9371756731943835041836) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 1022405086409916438) (lf 56630687948871) (lf 56630687948871)) (node (lf 8892402629997261095088) (lf 8191246178216592326704) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9961593089371192508422) (lf 981886982408585274) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071961176731336846) (lf 7527136372163099492404) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8191291231262545068174) (lf 1022424879901212728) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3260675)) (node (node (lf 2214797333) (lf 981897977524863054) (lf 2214797333) (lf 2214797333)) (node (lf 34638307581975) (lf 8855355991966666555450) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909938767) (lf 8191075022739054264334) (lf 52232909938767) (lf 52232909938767)) (lf 3260743)) (node (node (lf 105014032031887) (lf 1144040758250029158) (lf 105014032031887) (lf 105014032031887)) (node (lf 11732417495893935570974) (lf 1080977167783460942) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15638257893) (lf 999920073622405142) (lf 15638257893) (lf 15638257893)) (lf 3178881))) (node (node (node (lf 1630343) (lf 927840488345157684) (lf 1630343) (lf 1630343)) (node (lf 15637749925) (lf 8043618180232095678508) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 1022418280818081818) (lf 5302231115) (lf 5302231115)) (node (lf 2056403) (lf 999920076306759742) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 927847085280706624) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 8855419039062914973748) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 1044959921408114758) (lf 14027448465) (lf 14027448465)) (lf 3260687)) (node (node (lf 14698373275) (lf 119855693643860) (lf 14698373275) (lf 14698373275)) (node (lf 11511025036863824265240) (lf 8855464078357723643962) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202699612367) (lf 8191246159524894654478) (lf 140202699612367) (lf 140202699612367)) (lf 3359063)) (node (node (lf 10625612834976808763408) (lf 9371756724247253647390) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12819292319) (lf 1080983764853276758) (lf 12819292319) (lf 12819292319)) (node (lf 2056429) (lf 1044956070164627482) (lf 2056429) (lf 2056429)) (lf 864777998799732766))) (node (node (node (lf 92368641507460) (lf 1144013270459334708) (lf 92368641507460) (lf 92368641507460)) (node (lf 3020251173) (lf 918828887755554860) (lf 3020251173) (lf 3020251173)) (node (lf 12248998395249496195084) (lf 124809335013408) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2089207) (lf 1044956073788506192) (lf 2089207) (lf 2089207))) (node (node (lf 1812111379) (lf 1035933476472012864) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 8412580088802280210486) (lf 12148170899) (lf 12148170899)) (node (lf 186922681647124) (lf 7674584201973245181964) (lf 186922681647124) (lf 186922681647124)) (lf 3277089)) (node (node (lf 120957017735316) (lf 126452897726550) (lf 120957017735316) (lf 120957017735316)) (node (lf 3959840811) (lf 8486430120989594075200) (lf 3959840811) (lf 3959840811)) (node (lf 1892579) (lf 5903651740395191353366) (lf 1892579) (lf 1892579)) (lf 3424613)) (node (node (lf 8338730055520019054755) (lf 8486367051903113101342) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362543153) (lf 1130511268005314572) (lf 4362543153) (lf 4362543153)) (node (lf 15906676941) (lf 990896382364074016) (lf 15906676941) (lf 15906676941)) (lf 1035914784640122910)))) (node (node (node (node (lf 1597573) (lf 927836090298646572) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 9371927861033094037534) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 1022407285298987028) (lf 55531042054213) (lf 55531042054213)) (node (lf 1974385) (lf 999920074561929252) (lf 1974385) (lf 1974385))) (node (node (lf 9731940491) (lf 864793392096739386) (lf 9731940491) (lf 9731940491)) (node (lf 11879669903) (lf 9372026947921477763116) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465414) (lf 124809335062566) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773386943)) (node (node (lf 84022336846697872777953286) (lf 1080976069815566412) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296319140) (lf 864793388674187322) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245066907) (lf 7010456380421731205134) (lf 122610245066907) (lf 122610245066907)) (lf 3227961)) (node (node (lf 52231030431771) (lf 1035953267547095140) (lf 52231030431771) (lf 52231030431771)) (node (lf 434221) (lf 9371981922920320254016) (lf 434221) (lf 434221)) (node (lf 128108608413863) (lf 990893083158052886) (lf 128108608413863) (lf 128108608413863)) (lf 3252619))) (node (node (node (lf 1155205) (lf 1144008872412823596) (lf 1155205) (lf 1155205)) (node (lf 3288670245) (lf 7600878308063751618604) (lf 3288670245) (lf 3288670245)) (node (lf 127007486173379) (lf 1022418280549646358) (lf 127007486173379) (lf 127007486173379)) (node (lf 974931) (lf 1044956071641022512) (lf 974931) (lf 974931))) (node (node (lf 13892722831) (lf 1035930177802911802) (lf 13892722831) (lf 13892722831)) (node (lf 11216124826914660876304) (lf 8043645206227906461748) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781650092016033906830) (lf 1022424880303865918) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3383707)) (node (node (lf 50031738740763) (lf 1035941172919189582) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091735) (lf 9371873833230728282170) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909873183) (lf 990883187016384526) (lf 52232909873183) (lf 52232909873183)) (lf 3440973)) (node (node (lf 122606218043535) (lf 6641602572536254922782) (lf 122606218043535) (lf 122606218043535)) (node (lf 140200686117051) (lf 1080977167783477326) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638241449) (lf 7231844337501482516506) (lf 15638241449) (lf 15638241449)) (lf 113258757996549))) (node (node (node (lf 335877) (lf 98965106901044) (lf 335877) (lf 335877)) (node (lf 1400875) (lf 9371783753541599313964) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 120956614631450) (lf 13758980291) (lf 13758980291)) (node (lf 1728691) (lf 8560181070686570725444) (lf 1728691) (lf 1728691))) (node (node (lf 10805715087) (lf 105562176651328) (lf 10805715087) (lf 10805715087)) (node (lf 132504104607917) (lf 9371981916323250487348) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579089) (lf 122060555444318) (lf 132505178579089) (lf 132505178579089)) (lf 3293461)) (node (node (lf 10805797013) (lf 131948912214021) (lf 10805797013) (lf 10805797013)) (node (lf 101717107974313) (lf 9372026955618059157562) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827025) (lf 6789077440436839301140) (lf 1827025) (lf 1827025)) (lf 3490135)) (node (node (lf 12953329823) (lf 9371765731446508404766) (lf 12953329823) (lf 12953329823)) (node (lf 9371810785588751548574) (lf 8486529214475047567450) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2056431) (lf 7674593220167616217120) (lf 2056431) (lf 2056431)) (lf 927828389891653637))) (node (node (node (lf 2885787659) (lf 864791193073483830) (lf 2885787659) (lf 2885787659)) (node (lf 26941055082509) (lf 927836086876094508) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 1022408385884373028) (lf 114912724082885) (lf 114912724082885)) (lf 17114783927)) (node (node (lf 10403094675) (lf 1144019867394883648) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 8855355989767643299894) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 990896381021896716) (lf 52232641372183) (lf 52232641372183)) (lf 3195173)) (node (node (lf 1302559) (lf 139646433148933) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 981890277923520576) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731139018789) (lf 7305604289999667413014) (lf 57731139018789) (lf 57731139018789)) (lf 3408231)) (node (node (lf 88253503491431971867082756) (lf 918821191039942686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115288670369) (lf 1022439170599796748) (lf 106115288670369) (lf 106115288670369)) (node (lf 1957999) (lf 990899680899006496) (lf 1957999) (lf 1957999)) (lf 1080950781048127518)))) (node (node (node (node (lf 1597575) (lf 94567060389932) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 9371981904228622581790) (lf 100616656707747) (lf 100616656707747)) (node (lf 112163408068740) (lf 1022424877485293588) (lf 112163408068740) (lf 112163408068740)) (node (lf 62129454063665) (lf 990906278371524646) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13758505101) (lf 927843786880041018) (lf 13758505101) (lf 13758505101)) (node (lf 16040583345) (lf 7084387492795500675124) (lf 16040583345) (lf 16040583345)) (node (lf 114912858300559) (lf 1130504673351368752) (lf 114912858300559) (lf 114912858300559)) (lf 1148555359906676926)) (node (node (lf 819742003734659206) (lf 113255335444485) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098979476296204436) (lf 8486367067296275890234) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956933029609626) (lf 990876589946519566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440955)) (node (node (lf 52231030431759) (lf 1080989263955099748) (lf 52231030431759) (lf 52231030431759)) (node (lf 69823350956091) (lf 112155958083660) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076843046387410583718) (lf 990896381692985366) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3416479))) (node (node (node (lf 1105927) (lf 837768495797583924) (lf 1105927) (lf 1105927)) (node (lf 7046832169) (lf 8412535047308448284716) (lf 7046832169) (lf 7046832169)) (node (lf 126457663250566) (lf 120956346195990) (lf 126457663250566) (lf 126457663250566)) (node (lf 2007267) (lf 8191246182614638837816) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 1080966174210916410) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 9371810779537410097204) (lf 11879686313) (lf 11879686313)) (node (lf 44535523155985) (lf 1022425980218163268) (lf 44535523155985) (lf 44535523155985)) (lf 3293449)) (node (node (lf 10671579283) (lf 1080977169327194190) (lf 10671579283) (lf 10671579283)) (node (lf 7010591510958326464662) (lf 1144016568389894202) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364418591) (lf 7674674275065304383502) (lf 69825364418591) (lf 69825364418591)) (lf 3457359)) (node (node (lf 8191210140627843104918) (lf 7527046288075924013086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 8486529207877977800782) (lf 12953575583) (lf 12953575583)) (node (lf 909387) (lf 8191075029336124031002) (lf 909387) (lf 909387)) (lf 126452897726469))) (node (node (node (lf 598033) (lf 1026919680147488820) (lf 598033) (lf 598033)) (node (lf 12550774955) (lf 864785692227010604) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 1022408385615937568) (lf 14698537163) (lf 14698537163)) (node (lf 16443547829) (lf 1044956072983199812) (lf 16443547829) (lf 16443547829))) (node (node (lf 11879456909) (lf 981890277923356677) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827363070096) (lf 8043618185729653817398) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5839167571) (lf 1044959923018727518) (lf 5839167571) (lf 5839167571)) (lf 3277079)) (node (node (lf 14832328853) (lf 139646903238740) (lf 14832328853) (lf 14832328853)) (node (lf 106115288703145) (lf 8043699256020504772672) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810593) (lf 7674566191972782178324) (lf 1810593) (lf 1810593)) (lf 3440987)) (node (node (lf 12953329809) (lf 8855274911780210950174) (lf 12953329809) (lf 12953329809)) (node (lf 4362592289) (lf 1022398488668962828) (lf 4362592289) (lf 4362592289)) (node (lf 1859755) (lf 990888685782564896) (lf 1859755) (lf 1859755)) (lf 86870344761374))) (node (node (node (lf 10403029131) (lf 100061195714565) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 981879282807242796) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1130511269615927332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007273)) (node (node (lf 12013723795) (lf 927853682350473292) (lf 12013723795) (lf 12013723795)) (node (lf 3557187621) (lf 1144014369366638646) (lf 3557187621) (lf 3557187621)) (node (lf 12618104422856248573974) (lf 5682272792713718054926) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162407)) (node (node (lf 52229017165851) (lf 1026940570734198874) (lf 52229017165851) (lf 52229017165851)) (node (lf 1126004372998013082) (lf 981890277923536960) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 130307766132933) (lf 6493974572352735019030) (lf 130307766132933) (lf 130307766132933)) (lf 3211625)) (node (node (lf 125905424130211) (lf 8855364983772758523934) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115624206496) (lf 1022405085873045518) (lf 106115624206496) (lf 106115624206496)) (node (lf 7449927759) (lf 8191246169420499304480) (lf 7449927759) (lf 7449927759)) (lf 810742499986800684))))) (node (node (node (node (node (lf 155659) (lf 864785695381127212) (lf 155659) (lf 155659)) (node (lf 125906229469349) (lf 1144001175227105310) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624713411) (lf 1022425976594284558) (lf 13624713411) (lf 13624713411)) (node (lf 1974511) (lf 1044956070567280672) (lf 1974511) (lf 1974511))) (node (node (lf 11476885643) (lf 1080963973643681799) (lf 11476885643) (lf 11476885643)) (node (lf 792728653582860428) (lf 1144008871808516140) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898083468) (lf 1044959919126413348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056411)) (node (node (lf 1220629) (lf 112159246434380) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 8486529194683838267446) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224209946) (lf 7305586271203111387150) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244337)) (node (node (lf 52229017165839) (lf 1080983764853276677) (lf 52229017165839) (lf 52229017165839)) (node (lf 532539) (lf 8486484164185122619456) (lf 532539) (lf 532539)) (node (lf 9003056068993060733092) (lf 7674566193072293806102) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457387))) (node (node (node (lf 1597587) (lf 1035922479140667397) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 7600869300864496861228) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 1022439171136667668) (lf 1630279) (lf 1630279)) (node (lf 132506789224625) (lf 8191183127821809025072) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 43432789811215) (lf 102263641784378) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176731369638) (lf 8486340042399976734772) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122609439695047) (lf 1022439173015715888) (lf 122609439695047) (lf 122609439695047)) (lf 925761)) (node (node (lf 1677910037) (lf 113258758062158) (lf 1677910037) (lf 1677910037)) (node (lf 34638307680295) (lf 918836584336949306) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853197) (lf 7305631307199385174030) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 87421577519247) (lf 1080990363466727526) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705591) (lf 1144026463994560588) (lf 69823216705591) (lf 69823216705591)) (node (lf 13282160193960348811304) (lf 990900779739562006) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3473791))) (node (node (node (lf 1171591) (lf 918833288956182580) (lf 1171591) (lf 1171591)) (node (lf 15637749927) (lf 7527109346167288709164) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 1022405086678351898) (lf 7047028805) (lf 7047028805)) (node (lf 2023635) (lf 8191246185913173721150) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 918839886025949248) (lf 2214731789) (lf 2214731789)) (node (lf 16174686377) (lf 1144013269855010868) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 1022431477910601798) (lf 14027448525) (lf 14027448525)) (lf 3162383)) (node (node (lf 14698111123) (lf 8926183508) (lf 14698111123) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 8855419042361449857082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587343) (lf 7305793436785970806798) (lf 17114587343) (lf 17114587343)) (lf 3424597)) (node (node (lf 1297054836638023696) (lf 6862999530218191224862) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 140200551866551) (lf 1144034160575987796) (lf 140200551866551) (lf 140200551866551)) (node (lf 1630363544824922154) (lf 8191210137324945391642) (lf 1630363544824922154) (lf 1630363544824922154)) (lf 810734803271188510))) (node (node (node (lf 1187973) (lf 1080962875676033076) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 9371810775139363586092) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1022425977802244128) (lf 1679437) (lf 1679437)) (node (lf 7986798679) (lf 1044956073117417542) (lf 7986798679) (lf 7986798679))) (node (node (lf 7674638256168252850316) (lf 1026926277217255488) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12282405043) (lf 7527136373262611120182) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 7674566187574735667212) (lf 14698569875) (lf 14698569875)) (lf 3178785)) (node (node (lf 14832279693) (lf 125353251864662) (lf 14832279693) (lf 14832279693)) (node (lf 1531963) (lf 927847082126590016) (lf 1531963) (lf 1531963)) (node (lf 811075) (lf 8191183112428646236180) (lf 811075) (lf 811075)) (lf 3514795)) (node (node (lf 11476967587) (lf 864777995645616158) (lf 11476967587) (lf 11476967587)) (node (lf 532529) (lf 1022408384273760268) (lf 532529) (lf 532529)) (node (lf 16175177957) (lf 8560118000500578123808) (lf 16175177957) (lf 16175177957)) (lf 981871589245796382)))) (node (node (node (node (lf 1138821) (lf 918828890909671468) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1144001175227121694) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161633475) (lf 1044959917650018318) (lf 14161633475) (lf 14161633475)) (node (lf 17114718415) (lf 990899681167441956) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887652990688889487364) (lf 1144014369970962486) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062944631225090188) (lf 8855464070661142249516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61029271347279) (lf 1022424878693253158) (lf 61029271347279) (lf 61029271347279)) (lf 8523604031)) (node (node (lf 1237015) (lf 1035940071326973957) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 9372026953419035902006) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350219) (lf 8559964868217642598414) (lf 122610379350219) (lf 122610379350219)) (lf 3424567)) (node (node (lf 52228882915351) (lf 1144034161046044762) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362510381) (lf 8855464081656258527296) (lf 4362510381) (lf 4362510381)) (node (lf 108203214782563847118798918) (lf 990882088041611286) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391859))) (node (node (node (lf 172037) (lf 1080958477629521964) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 6863008545114027376684) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 1022407285433204758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1085498367919390896) (lf 990906279042613296) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9961593097067841052678) (lf 1026922976333217797) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1071961176328683662) (lf 7600923348458071916596) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781587041621250719886) (lf 1022425979412856888) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3293443)) (node (node (lf 3825410069) (lf 1026933973664432206) (lf 3825410069) (lf 3825410069)) (node (lf 65424633159703) (lf 9371864826031473524794) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825364451415) (lf 8560009904213916385294) (lf 69825364451415) (lf 69825364451415)) (lf 3293511)) (node (node (lf 122606218076303) (lf 1144046255204073477) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115691405495) (lf 1144027563506171982) (lf 106115691405495) (lf 106115691405495)) (node (lf 16175145191) (lf 1044956069896192022) (lf 16175145191) (lf 16175145191)) (lf 94567060045829))) (node (node (node (lf 139271) (lf 98961684070405) (lf 139271) (lf 139271)) (node (lf 12416589993) (lf 8412553061706957799468) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 1022424877887946778) (lf 6107537483) (lf 6107537483)) (node (lf 2056371) (lf 7674737355146901635140) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 927847085414924352) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766697) (lf 9371927873127721943092) (lf 106114751766697) (lf 106114751766697)) (node (lf 132505178595473) (lf 124809335406672) (lf 132505178595473) (lf 132505178595473)) (lf 3178773)) (node (node (lf 102815008776339) (lf 119855827861588) (lf 102815008776339) (lf 102815008776339)) (node (lf 11511056563710617518104) (lf 9371972912422530613306) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 122610245034143) (lf 990906276760911886) (lf 122610245034143) (lf 122610245034143)) (lf 3408215)) (node (node (lf 1297071879269580816) (lf 6863008537417445982238) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 17114325175) (lf 1144034160575987798) (lf 17114325175) (lf 17114325175)) (node (lf 1941707) (lf 6789140497428692369440) (lf 1941707) (lf 1941707)) (lf 864777998933950494))) (node (node (node (lf 1138699) (lf 837769595309211702) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 8043699245025388494892) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104460) (lf 999887084851019808) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023655) (lf 8560289163674697580624) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 1080969472611582016) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 8855301946572114755638) (lf 12550856883) (lf 12550856883)) (node (lf 1531270608053633044) (lf 990888684440387596) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293473)) (node (node (lf 120957017735308) (lf 131948912230405) (lf 120957017735308) (lf 120957017735308)) (node (lf 3959775259) (lf 8855365002464456196160) (lf 3959775259) (lf 3959775259)) (node (lf 1859779) (lf 6493947550754970746902) (lf 1859779) (lf 1859779)) (lf 3457381)) (node (node (lf 1351717) (lf 8855301933377975222302) (lf 1351717) (lf 1351717)) (node (lf 4362543137) (lf 1022425976460066828) (lf 4362543137) (lf 4362543137)) (node (lf 15906676909) (lf 8191210140623480274976) (lf 15906676909) (lf 15906676909)) (lf 1035914784774340638)))) (node (node (node (node (lf 1138823) (lf 94563637493765) (lf 1138823) (lf 1138823)) (node (lf 10846928731713944436742) (lf 8486529181489698734110) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 55531042086981) (lf 1022408384810631188) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856913489) (lf 1044956070835716132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11610988683) (lf 918836587491065914) (lf 11610988683) (lf 11610988683)) (node (lf 12819243175) (lf 7084369478396991160372) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465358) (lf 1022439172344627238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1148555360443678942)) (node (node (lf 84023517438318590189256710) (lf 1144026463994478597) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098979476296319124) (lf 864793388808405050) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245001371) (lf 7231817309306648477710) (lf 122610245001371) (lf 122610245001371)) (lf 3277113)) (node (node (lf 34636696838159) (lf 1035953267681312868) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 9372026958916594040896) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 8560117995003019984918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3449251))) (node (node (node (lf 1220741) (lf 819754097153851444) (lf 1220741) (lf 1220741)) (node (lf 3825541157) (lf 819749695819005996) (lf 3825541157) (lf 3825541157)) (node (lf 113263053914246) (lf 1022424877619511318) (lf 113263053914246) (lf 113263053914246)) (node (lf 1666396739890462770) (lf 8560289146082511536176) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 13892706443) (lf 1035930177937129530) (lf 13892706443) (lf 13892706443)) (node (lf 11216124835161333661712) (lf 8412580087702768582708) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1712209) (lf 1022431477373730878) (lf 1712209) (lf 1712209)) (lf 3211529)) (node (node (lf 50031738707987) (lf 1035941173053407310) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107859607) (lf 981886979388637242) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451359) (lf 8560036925811680657422) (lf 69825364451359) (lf 69825364451359)) (lf 3457357)) (node (node (lf 122608365592727) (lf 6715389548831227346974) (lf 122608365592727) (lf 122608365592727)) (node (lf 12953575607) (lf 1144027563506188366) (lf 12953575607) (lf 12953575607)) (node (lf 16175145129) (lf 7305631313796454940698) (lf 16175145129) (lf 16175145129)) (lf 9060384773))) (node (node (node (lf 598021) (lf 981883680853491717) (lf 598021) (lf 598021)) (node (lf 3959791659) (lf 7527136367765052981292) (lf 3959791659) (lf 3959791659)) (node (lf 14698520779) (lf 1022439171539320858) (lf 14698520779) (lf 14698520779)) (node (lf 9224480056518695862450) (lf 990906280384790596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456911) (lf 105558888153093) (lf 11879456911) (lf 11879456911)) (node (lf 132503030833297) (lf 9372026952319524274228) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 124809469722718) (lf 16174948497) (lf 16174948497)) (lf 3162391)) (node (node (lf 10805797005) (lf 131950321729620) (lf 10805797005) (lf 10805797005)) (node (lf 12416639157) (lf 7600977398250670227520) (lf 12416639157) (lf 12416639157)) (node (lf 1826977) (lf 990874391325884436) (lf 1826977) (lf 1826977)) (lf 3539287)) (node (node (lf 12953329809) (lf 7084387480700872769566) (lf 12953329809) (lf 12953329809)) (node (lf 1581121) (lf 9372026973210245202010) (lf 1581121) (lf 1581121)) (node (lf 1958091) (lf 8560036935707285307424) (lf 1958091) (lf 1958091)) (lf 927828393583034398))) (node (node (node (lf 1812062219) (lf 918834384642424837) (lf 1812062219) (lf 1812062219)) (node (lf 3288702989) (lf 927836087010312236) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082829) (lf 1022418281489170468) (lf 114912724082829) (lf 114912724082829)) (lf 16577781943)) (node (node (lf 12013707411) (lf 1144019866924613639) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 9371864823832450269238) (lf 12550824083) (lf 12550824083)) (node (lf 65426780905495) (lf 990900779068473356) (lf 65426780905495) (lf 65426780905495)) (lf 3227941)) (node (node (lf 18144022454295) (lf 139646903238742) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911211163) (lf 1035933474257272896) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603338648727339076) (lf 7674539171474529533974) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424615)) (node (node (lf 88255274414891845003001860) (lf 8855355976573503766558) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 869299194036617376) (lf 1044959917515800588) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7584211047) (lf 8560172043696106668064) (lf 7584211047) (lf 7584211047)) (lf 1144001175697211422)))) (node (node (node (node (lf 1204363) (lf 981879282806915077) (lf 1204363) (lf 1204363)) (node (lf 127004935774371) (lf 9372026940224896368670) (lf 127004935774371) (lf 127004935774371)) (node (lf 1026932878448541828) (lf 1130511268542185492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7583965233) (lf 999920074696146982) (lf 7583965233) (lf 7583965233))) (node (node (lf 112711552868493) (lf 102260219002885) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468623) (lf 7527109350565335220276) (lf 16040468623) (lf 16040468623)) (node (lf 122609573945543) (lf 1022424879364341808) (lf 122609573945543) (lf 122609573945543)) (lf 9408965512754617893054)) (node (node (lf 86871553228934) (lf 113258623828046) (lf 86871553228934) (lf 86871553228934)) (node (lf 1499191) (lf 8855301948771138011194) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 8191048001141289992206) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506491)) (node (node (lf 86441664369572614550798358) (lf 1144039658134208517) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738356211743) (lf 1035940071327039564) (lf 35738356211743) (lf 35738356211743)) (node (lf 9076870067985174806694) (lf 8191210135125922136086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359103))) (node (node (node (lf 122887) (lf 864790088797028357) (lf 122887) (lf 122887)) (node (lf 7046897705) (lf 8486322023603420708908) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 124809334931478) (lf 4899528773) (lf 4899528773)) (node (lf 2007251) (lf 990906279579484216) (lf 2007251) (lf 2007251))) (node (node (lf 1140973581) (lf 1144016568389681157) (lf 1140973581) (lf 1140973581)) (node (lf 12953460909) (lf 918833285802065972) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434513) (lf 1022431477776384068) (lf 62127843434513) (lf 62127843434513)) (lf 3195149)) (node (node (lf 10671579275) (lf 1144027563506122757) (lf 10671579275) (lf 10671579275)) (node (lf 9076653869361651925158) (lf 1035930175722405946) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364353055) (lf 7305766415188206534670) (lf 69825364353055) (lf 69825364353055)) (lf 3490127)) (node (node (lf 8191210140627843104910) (lf 8412490003615593103390) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 119852807929940) (lf 17114341567) (lf 17114341567)) (node (lf 909355) (lf 8560009910810986151962) (lf 909355) (lf 909355)) (lf 131950455947269))) (node (node (node (lf 79791760605869320014184452) (lf 1035926877187244037) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 8043645201829859950636) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 1022413883174158368) (lf 13893197963) (lf 13893197963)) (node (lf 2023543) (lf 990906280519008326) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 981890280809250880) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 8412553067204515938358) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 5903597691702104670220) (lf 6107603027) (lf 6107603027)) (lf 3293463)) (node (node (lf 14832328845) (lf 139647037456468) (lf 14832328845) (lf 14832328845)) (node (lf 12953526453) (lf 8412634137495366893632) (lf 12953526453) (lf 12953526453)) (node (lf 1712289) (lf 990879888884105236) (lf 1712289) (lf 1712289)) (lf 3473755)) (node (node (lf 2617548835) (lf 9371783745845017919518) (lf 2617548835) (lf 2617548835)) (node (lf 4362543153) (lf 1022399588180606988) (lf 4362543153) (lf 4362543153)) (node (lf 2056395) (lf 8191147090228696973344) (lf 2056395) (lf 2056395)) (lf 86870478979102))) (node (node (node (lf 11476770955) (lf 1026920777309929477) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 1080958476085788716) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 1022425978070679588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007225)) (node (node (lf 14161207443) (lf 927853682484691020) (lf 14161207443) (lf 14161207443)) (node (lf 3557187605) (lf 1035927976699150390) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038389123694614) (lf 5903633721598635327502) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3211559)) (node (node (lf 18144022421519) (lf 1026940570868416602) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126002723126591642) (lf 1026926274868330560) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130307766132901) (lf 6789122477532624715798) (lf 130307766132901) (lf 130307766132901)) (lf 3228009)) (node (node (lf 99517413499043) (lf 9371873817837565493278) (lf 99517413499043) (lf 99517413499043)) (node (lf 869299194036617376) (lf 1022407284896333838) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8523735119) (lf 990906277968871456) (lf 8523735119) (lf 8523735119)) (lf 819749699107340332))))) (node (node (node (node (node (lf 286731) (lf 864785690750451719) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 981871586225864734) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161584323) (lf 1022431474152505358) (lf 14161584323) (lf 14161584323)) (node (lf 17114718439) (lf 990888686051000356) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624369291) (lf 1080963975187660854) (lf 13624369291) (lf 13624369291)) (node (lf 1062946280693907620) (lf 8412697176895033917484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 1022413883576811558) (lf 1695823) (lf 1695823)) (lf 2056379)) (node (node (lf 10182836929063844724740) (lf 981896874993221637) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 8855464076158700388406) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558295504352788506) (lf 7674521152677973508110) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260721)) (node (node (lf 52231030448159) (lf 1080983766262743130) (lf 52231030448159) (lf 52231030448159)) (node (lf 3959857197) (lf 8855419045659984740416) (lf 3959857197) (lf 3959857197)) (node (lf 9003074083391570215076) (lf 990879889018322966) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3285391))) (node (node (node (lf 1597603) (lf 1035922481355735084) (lf 1597603) (lf 1597603)) (node (lf 8486322021408760414342) (lf 8412526040109193527340) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 1044959918052671508) (lf 47834058006599) (lf 47834058006599)) (node (lf 1085498367919587536) (lf 990896383437815856) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9961376916589078724614) (lf 981886979388424197) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1071953479747289230) (lf 8855274923874838855732) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 113813078204559) (lf 1044959919931719728) (lf 113813078204559) (lf 113813078204559)) (lf 211114689167424)) (node (node (lf 2214797335) (lf 981897974504865797) (lf 2214797335) (lf 2214797335)) (node (lf 34638307680279) (lf 8043699252721969889338) (lf 34638307680279) (lf 34638307680279)) (node (lf 1810637) (lf 7674566188674247294990) (lf 1810637) (lf 1810637)) (lf 3293509)) (node (node (lf 105014032031895) (lf 1144040757645852677) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216705567) (lf 8486529206778466173004) (lf 69823216705567) (lf 69823216705567)) (node (lf 13282160193960214593576) (lf 8191246163922941165590) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3506559))) (node (node (node (lf 1237127) (lf 927840484519739397) (lf 1237127) (lf 1237127)) (node (lf 11879653541) (lf 7600896322462261133356) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 1022407285701640218) (lf 7047094345) (lf 7047094345)) (node (lf 2023603) (lf 990906279982137406) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 918839886160166976) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1080962874132316212) (lf 12953460881) (lf 12953460881)) (node (lf 132505178595533) (lf 124809335324742) (lf 132505178595533) (lf 132505178595533)) (lf 3211535)) (node (node (lf 12550627467) (lf 9060401236) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 9371927876426256826426) (lf 1515577) (lf 1515577)) (node (lf 14966972575) (lf 990899679691046926) (lf 14966972575) (lf 14966972575)) (lf 3473749)) (node (node (lf 1297071879269629976) (lf 7084360459103108497438) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12819325087) (lf 1144039658134208596) (lf 12819325087) (lf 12819325087)) (node (lf 1958125) (lf 990906277566218266) (lf 1958125) (lf 1958125)) (lf 837756401035460638))) (node (node (node (lf 1384581) (lf 1144013269854748677) (lf 1384581) (lf 1384581)) (node (lf 12550758539) (lf 7600977387255553949740) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 1022431475360464928) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 8560289158177139441734) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 1035933474257108997) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 864791189785149494) (lf 12550840499) (lf 12550840499)) (node (lf 119860928987282) (lf 990879888347234316) (lf 119860928987282) (lf 119860928987282)) (lf 3211553)) (node (node (lf 87971266199692) (lf 125353386082390) (lf 87971266199692) (lf 87971266199692)) (node (lf 4228341811) (lf 8043708263219759530048) (lf 4228341811) (lf 4228341811)) (node (lf 811043) (lf 990906277163565076) (lf 811043) (lf 811043)) (lf 3375461)) (node (node (lf 12013838499) (lf 8043645194133278556190) (lf 12013838499) (lf 12013838499)) (node (lf 532513) (lf 1022421578413490188) (lf 532513) (lf 532513)) (node (lf 16175177933) (lf 7305766425083811184672) (lf 16175177933) (lf 16175177933)) (lf 1026907583170199557)))) (node (node (node (node (lf 1204357) (lf 927836086473162757) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 8412697169198452523038) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1022399588717477908) (lf 1613893) (lf 1613893)) (node (lf 2089199) (lf 990900780679086116) (lf 2089199) (lf 2089199))) (node (node (lf 9887797105876965343236) (lf 864793387331960837) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062946280693858444) (lf 9371972904725949218860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232238784527) (lf 1022425978204897318) (lf 52232238784527) (lf 52232238784527)) (lf 14093884494345342271550)) (node (node (lf 47830836387863) (lf 1080976068271767557) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025301) (lf 7527136375461634375738) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610379350171) (lf 5903651735997144842254) (lf 122610379350171) (lf 122610379350171)) (lf 3522871)) (node (node (lf 34636696870927) (lf 1144034161180262490) (lf 34636696870927) (lf 34636696870927)) (node (lf 532533) (lf 9371972915721065496640) (lf 532533) (lf 532533)) (node (lf 108203214782563847118798886) (lf 990888685111476246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424627))) (node (node (node (lf 303109) (lf 1144008871808172037) (lf 303109) (lf 303109)) (node (lf 3825541159) (lf 7084369473998944649260) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 1022408384944848918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1085498367650955440) (lf 8191291214212866113584) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9731956875) (lf 1026922978548154426) (lf 9731956875) (lf 9731956875)) (node (lf 1450033) (lf 864790090139303988) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 124809335210040) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3416479)) (node (node (lf 3825475609) (lf 1026933973798649934) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 8486430117691059191866) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909938719) (lf 8560027918612425900046) (lf 52232909938719) (lf 52232909938719)) (lf 3342663)) (node (node (lf 122608365592731) (lf 1144046255673950320) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575611) (lf 981897974504931406) (lf 12953575611) (lf 12953575611)) (node (lf 15638257833) (lf 6493974574551758274586) (lf 15638257833) (lf 15638257833)) (lf 98965106622469))) (node (node (node (lf 139269) (lf 98964972666932) (lf 139269) (lf 139269)) (node (lf 15637815465) (lf 8486340038001930223660) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 1022425977399590938) (lf 6107553867) (lf 6107553867)) (node (lf 1859795) (lf 990900782826569796) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 105558753935365) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 8855464075059188760628) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948557) (lf 1022439175163199568) (lf 16174948557) (lf 16174948557)) (lf 3195157)) (node (node (lf 120409073901723) (lf 125351037140997) (lf 120409073901723) (lf 120409073901723)) (node (lf 11511056563710483300376) (lf 8855473085556978401338) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1144036915530023070) (lf 999920073085534222) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3424599)) (node (node (lf 12953329823) (lf 7084369466302363254814) (lf 12953329823) (lf 12953329823)) (node (lf 140200551833759) (lf 1080990361923141718) (lf 140200551833759) (lf 140200551833759)) (node (lf 1941675) (lf 7674584212968361459744) (lf 1941675) (lf 1941675)) (lf 918821190502694917))) (node (node (node (lf 1006739467) (lf 864791188308672517) (lf 1006739467) (lf 1006739467)) (node (lf 3020251149) (lf 8486421102795223040044) (lf 3020251149) (lf 3020251149)) (node (lf 1495237412451287052) (lf 1022439171941974048) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023607) (lf 1044957174105440350) (lf 2023607) (lf 2023607))) (node (node (lf 3422740499) (lf 1080969472745799744) (lf 3422740499) (lf 3422740499)) (node (lf 12282388643) (lf 9371810780636921724982) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 8191147079233580695564) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326241)) (node (node (lf 120956615032972) (lf 131950321729622) (lf 120956615032972) (lf 120956615032972)) (node (lf 34638576115739) (lf 9371873836529263165504) (lf 34638576115739) (lf 34638576115739)) (node (lf 1859747) (lf 7010456384819777716246) (lf 1859747) (lf 1859747)) (lf 3506533)) (node (node (lf 55528894308389) (lf 9371810767442782191646) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362477601) (lf 1022431474018287628) (lf 4362477601) (lf 4362477601)) (node (lf 15906480301) (lf 7305793446681575456800) (lf 15906480301) (lf 15906480301)) (lf 1080950779503951877)))) (node (node (node (node (lf 1204359) (lf 94566926155820) (lf 1204359) (lf 1204359)) (node (lf 10847144904496058220550) (lf 9371972897029367824414) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681079912863791333380) (lf 1022413882368851988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161873) (lf 990899681301659686) (lf 7584161873) (lf 7584161873))) (node (node (lf 13758472331) (lf 918836587625283642) (lf 13758472331) (lf 13758472331)) (node (lf 11879637135) (lf 8855256909476329340980) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644899552838074382) (lf 1044959919260631078) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1148555360443678910)) (node (node (lf 84023517546404981246148614) (lf 1144026464464650316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 8043645209526441345082) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675210) (lf 7305604285601620901902) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309881)) (node (node (lf 52228882882575) (lf 1080989262411497477) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738356244535) (lf 927853679062138956) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870068535266394278) (lf 7305766419586253045782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3187075))) (node (node (node (lf 1351813) (lf 837768490630152197) (lf 1351813) (lf 1351813)) (node (lf 7046766629) (lf 819749695953223724) (lf 7046766629) (lf 7046766629)) (node (lf 1035941177349128326) (lf 1022425977131155478) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023669) (lf 990899682509619256) (lf 2023669) (lf 2023669))) (node (node (lf 13892837519) (lf 1080966172666970117) (lf 13892837519) (lf 13892837519)) (node (lf 11216124835161333628944) (lf 8486367063997741006900) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 44535523156041) (lf 1022439173955239998) (lf 44535523156041) (lf 44535523156041)) (lf 3227913)) (node (node (lf 50031738707979) (lf 1080977167783411717) (lf 50031738707979) (lf 50031738707979)) (node (lf 135802102669463) (lf 1035930175722389562) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364418639) (lf 7674638246268285353998) (lf 69825364418639) (lf 69825364418639)) (lf 3490125)) (node (node (lf 7010483411371519295630) (lf 6862963501421172195358) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115691372703) (lf 8855419053356566134862) (lf 106115691372703) (lf 106115691372703)) (node (lf 1080992019110461608) (lf 7674566195271317061658) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 119855827861509))) (node (node (node (lf 204817) (lf 981883683739484212) (lf 204817) (lf 204817)) (node (lf 1417387) (lf 7600923344060025405484) (lf 1417387) (lf 1417387)) (node (lf 13758980235) (lf 1044959918455324698) (lf 13758980235) (lf 13758980235)) (node (lf 2007269) (lf 8560226106682844512324) (lf 2007269) (lf 2007269))) (node (node (lf 14026940559) (lf 105562042449984) (lf 14026940559) (lf 14026940559)) (node (lf 132504104607913) (lf 7084387493895012302902) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080978823360118928) (lf 138003609256030) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3211543)) (node (node (lf 14832378011) (lf 131950455947348) (lf 14832378011) (lf 14832378011)) (node (lf 12953526455) (lf 918839882737614912) (lf 12953526455) (lf 12953526455)) (node (lf 14966988961) (lf 6051252713483388846100) (lf 14966988961) (lf 14966988961)) (lf 3359067)) (node (node (lf 1319057) (lf 7527109338470707314718) (lf 1319057) (lf 1319057)) (node (lf 4362592289) (lf 9372026978707803340900) (lf 4362592289) (lf 4362592289)) (node (lf 1958059) (lf 6789194540624220913696) (lf 1958059) (lf 1958059)) (lf 927828393717252126))) (node (node (node (lf 2885804043) (lf 927841584031383557) (lf 2885804043) (lf 2885804043)) (node (lf 3020201997) (lf 8043708252224643252268) (lf 3020201997) (lf 3020201997)) (node (lf 112713566560397) (lf 1022421580024102948) (lf 112713566560397) (lf 112713566560397)) (lf 2023657)) (node (node (lf 14161191059) (lf 1144019867529101376) (lf 14161191059) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 8855364996966898057270) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248672326) (lf 8191246158425383026700) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260709)) (node (node (lf 18144022454287) (lf 139647037456470) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126004372998078634) (lf 1080969471202066496) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1603338648727339044) (lf 990876590483390486) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457383)) (node (node (lf 95119098552483) (lf 927828390428917790) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115624272048) (lf 1022399588314824718) (lf 106115624272048) (lf 106115624272048)) (node (lf 7584211023) (lf 7674737335355692335136) (lf 7584211023) (lf 7584211023)) (lf 1144001175831429150)))) (node (node (node (node (lf 1335435) (lf 981879285692973100) (lf 1335435) (lf 1335435)) (node (lf 15503532199) (lf 6862999537914772619308) (lf 15503532199) (lf 15503532199)) (node (lf 125357547602052) (lf 1022425976996937748) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507191877809) (lf 1044956070969933862) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13758734477) (lf 102263507550266) (lf 13758734477) (lf 13758734477)) (node (lf 12819193999) (lf 7600896326860307644468) (lf 12819193999) (lf 12819193999)) (node (lf 114912858267791) (lf 1022425978875985968) (lf 114912858267791) (lf 114912858267791)) (lf 1040497)) (node (node (lf 100065692762246) (lf 113258758045774) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638441930791) (lf 9371810782835944980538) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956382669815962) (lf 6493974567954688507918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522875)) (node (node (lf 86441664369572064459407374) (lf 1144039658604183652) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956087) (lf 1080976068271833164) (lf 69823350956087) (lf 69823350956087)) (node (lf 1908841) (lf 7305793441184017317910) (lf 1908841) (lf 1908841)) (lf 3383707))) (node (node (node (lf 188423) (lf 864790093427638324) (lf 188423) (lf 188423)) (node (lf 11342766245) (lf 8855256905078282829868) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 999881587292880918) (lf 5436416071) (lf 5436416071)) (node (lf 2007219) (lf 999920075904106552) (lf 2007219) (lf 2007219))) (node (node (lf 2214731791) (lf 1144016568860000314) (lf 2214731791) (lf 2214731791)) (node (lf 11879686289) (lf 9371864822732938641460) (lf 11879686289) (lf 11879686289)) (node (lf 62127843418129) (lf 124809335308356) (lf 62127843418129) (lf 62127843418129)) (lf 3244301)) (node (node (lf 12550660251) (lf 1144027563976278094) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651925142) (lf 1080966172667199546) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967070927) (lf 7674701296663068655630) (lf 14967070927) (lf 14967070927)) (lf 3211601)) (node (node (lf 8191210140627843072142) (lf 8855211861385427648542) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200686117023) (lf 131948912230484) (lf 140200686117023) (lf 140200686117023)) (node (lf 811083) (lf 990888685379911706) (lf 811083) (lf 811083)) (lf 139647037456389))) (node (node (node (lf 1106053) (lf 1035926879402246196) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 8412580083304722071596) (lf 1400995) (lf 1400995)) (node (lf 14698504387) (lf 1022418281220735008) (lf 14698504387) (lf 14698504387)) (node (lf 8523800679) (lf 8191291226307494019142) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879587985) (lf 981890280943468608) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 8486340043499488362550) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 7674485122781442850828) (lf 6107619411) (lf 6107619411)) (lf 3326231)) (node (node (lf 10805747853) (lf 119855693643862) (lf 10805747853) (lf 10805747853)) (node (lf 12416622761) (lf 8486421113790339317824) (lf 12416622761) (lf 12416622761)) (node (lf 122060556337312) (lf 8560009907512451268628) (lf 122060556337312) (lf 122060556337312)) (lf 3490139)) (node (node (lf 2885984291) (lf 7527136360068471586846) (lf 2885984291) (lf 2885984291)) (node (lf 4362543137) (lf 1022401787203895308) (lf 4362543137) (lf 4362543137)) (node (lf 2056363) (lf 7674674284960909033504) (lf 2056363) (lf 2056363)) (lf 86870344777758))) (node (node (node (lf 13624254603) (lf 1035927978913873974) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 1144008871808499756) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 1022431475628900388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1908921)) (node (node (lf 12013756563) (lf 112155823800325) (lf 12013756563) (lf 12013756563)) (node (lf 3825639461) (lf 1080963973643943990) (lf 3825639461) (lf 3825639461)) (node (lf 1794139) (lf 6493929531958414721038) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 34636831121431) (lf 1035947767908483077) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227823600260169882) (lf 1080969471202082880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229124) (lf 7010483406417541988374) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309929)) (node (node (lf 125906229436579) (lf 86867190644766) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115221553312) (lf 1022408384407977998) (lf 106115221553312) (lf 106115221553312)) (node (lf 16175194343) (lf 8191291205416773091360) (lf 16175194343) (lf 16175194343)) (lf 837764097616855084))))))
set_option maxRecDepth 524288 in
private def p24260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd401980370072193431c841517d6307463d8277060a0c643fc436d8ac21a14341868711ba23cc44888e9118a17e422688d1082a13742ba87670f3e1d5c3c1850706da1712521c3a915ad02ae01e80aa8c93075420e8a430ba618b43248f329e97153c2af46b78f261adc02e4f338b6a3cca79fc05d1e7e07ca36ac7970da919262e986490c591e363cd878d0c693d264bb8f3d8d4223623fdc6a1119919262da85710cfe006432686870c721924169820b06261fea324c6490d061a1c46086a1112519261c2864894873cf420e47fb8ff620041c9883a8ff70e241c587fa9443238c52183891441238e1c5839315351b660e288e30db13d1e06581cc8d9f1e643674eaf93561a8447546bd8d7a3abc15c4f4394560e245294f418dd2073279ec6250b6a177c2e98f311da7011402482a68827104c7634c9b81d20452630c43909651c363ca870c8f1f1e543c786348d8b1e5c36248e38f261ba2465c66509ee3b4c2c648af8e7e216e3cc86bc90b3037c035441d83aa174c31486270d0a1a0c20e82c910b200e447988dd099e154c2648559118a232c46884150a62396242cc0390d42263426785530992156448b893f12ea216c4ad464187160e243fc441d81c618e43208681049a01ac20e82c910b110763428683003615c4350898f099e154c2648559083a24644a0897712ba216e20a852b1cb12166126806b0d0e224c324c2c1071620220eac6490c82174c343863903aa16c431486270afe1a042c0824d01c600e4035801910b2216c449838b07122024103884090b71a1c1c8838f070a2004103883a90b309341ae82d3041107562e981d510b209342da862890b3216442d82c91e79216e0ea85d30cfe18a242cc5d310b218b41ea868311c521663418f4083ab18e432086810b6a216c42c838903a9216e34183e507ce0f8464d8c6101be1a8479b48598ba61a1c58c88b1115e3d0c42d806a83ab19342ef863910b2075418a485b8c5a03841ff41d5806a177c1c581d511ca297c03582d51e8d075601a885b104601ac79681d507fd216e2ef82d307fe057c145485990b6216455a838b00d63cb45138f4781320a2a551c38f070a2a8a7a2c4d50c592ec6296853117613d0e45888af1e593d0635082cb1e6d3cf63418f3c8ddb1c240e687630dd93cfe37986b49e77035c15448e39e7e1a8447184d51e753cfe26a8f369e7b238c1658f3b9e6e01ac35088e49e730b5403546f58f261bd279bc99f134201aa79ac0d700d53cce165806a9e6313540354f2f85920ff22dec5bd0d1d3cb616c82d700d53cae1608f298c0a0aa2793c40b08693c76342851b0a32175478e4e81827e3a02792c2f505e63b8a775c6830c1e3baa791c6830ce2181c34b474f8f2a1d3a39ec7650e793c861268f1f81c601aa38fc7250e3d1dde3c487769cff152473f4f1d8c8a1a7278dc14b0ebd3b562b18ed49e33035405c4f178bb2193c28e4f1588561632773c4c7095939e62cf86269cef1a1c73b837d1cf20bcc17a8ee68dc31e5c3704f138dd61ae635c805c9cef1a1c2f0826504ce39da788c6e90e271e4c38947178ec61c5a787c4df09f13c36302862c8f0b1e142e24f0b8c021a52779c5e908b63bca784c60505493b96343865305e60bd4772851e9e0f1a1c291814b0a3614642f0865306fd1d7e34382610ebd3c1613085e29e0702dc2574ef5827e3bd2778cef10e9d3c0634382610792183c1bb86470d393bf62f78efc9dff096c77ec09f05153bee3cf87569df3180434d4ef78c063ad2091c0f902453bd634382ed07860de2779c6030bc53bc63ca87a29ddf117422c80288b23158c2c84eed88a23b72775c3c90d2d1ace35987830b891d7e1d7837a8d631ac43af4ee9813e0a323acc79b0eb13b9e2308ee588be00a2771c45708a600a2357c6af0eb13b862d0858e9daf3b5c3d14edf8ada15bc01447358f121cd276ec5ef1d693b6e13082a89db315a42f68eb49daf1e543ba4ed588561642769c7770f121d42768c5c50eba1e243c24ecf89b613da398c50108da1d5c3cf87309c6b187430b8e349d9b182c1134ecb81e2042a764c60b1d493b1e1a6805d0e2a1ae63c386b89d8b00dc11f81e304190c6e199836286230c4431f831a9d8704ac0758107038e1b3c3cc86e681eb03dc07a86549d830b9c1bb4ebf85ca0cfa739c6751ce53aee079840b1d753af60808ebb8a26139a756c03500d5164e2c98eac9d73078c1054eb78cb20c526fac241047e0a1a6f7ceb71bea110c70044a5894a10fc21e8df0894b37dc2218dee8813129420484349d6f111c2228df09d6b1a1c12d85e29d5b01247564eb38092090c0354eb18c1e0f4a757c7990e053ab6113802708713aae025806a9d530d8c753c65906311bce3cc86f29d4b08fc02481e3044d3a8e341866b1d43183c1de86969d3f096c146815d06f93a761b0806a9d370d5c1da83f89d33198c1d4868e9d2f1e3c3ca871a9d2b0ec47484e858d0a14fc7424e938c2212ca357c6af0f4139d673a851e9d231a1c7404e838ac23a0a747c2e706313a362b4857e9d170d7418a4e8982660dc2743c20100d53a1622d85168e331e6c38c4e8383e215e2740c25b06f539fe34183bf0d3539f617682f3044d39ee26e85008f3b1e7c3ce4e798a3a194c1be4e778a3a39d627184e5005139ce2b5860b044a1672738c6730d39) (q (ReplayFast.packedGroup 6 0x1e8c3d0875909be1e3c16e8f53026204cc5708e7506f93e8e441888705860e542aa83fc9f3f2c2c57f888711062bdc2fd842b1f3e150458686a115da0b0c332852915f2136c46582c70d1d232e33288cb0f450b1e1ca83f685870b1c161806a9f4319947ce4f9f95fe2bdc21586650a522744580854f09be113c7b18ae1026614247cec8cb0eb53e6e1de8f998c1e1a6a73ac25704c239d451f4f978aea13a47cac7490edd3e4e2268ed11f193dde2278f771cf53e4639d875c9f1f195c2d986810c8a156428b4f8d89be3e2622685009f0f148428b4f7b8c1a3e1a7bbc75d0e761252763c2391d8d3dae12785b685a3113c28042cd85a20b340354f1589d23ba63a2875a9d3f10542ba4e7587162b8264dc53b0a722c3457b8c618cd623a6306869491c718347c447398e72232e3a784f68957175425548bf880610e242cc5510d291e7e2268e7a8f371a1c74f47998ad23dda3cbc01518c11e562b188ca8f271a1473a47918cca3c523c5c5631ef51e261c888e2878b1a0c1e247878d0e23a23c2c03f19351e062f48f6a8eff093442c477d85da22fa3b8c5ef1dd115d62b08574820f00b4083458d8ac616320fac02f03e907ce01781f2882f00c420b409180560242046c02b0119023e015808e822f00fc08b4115807e0452089c03f0225029e01e80a6815300f405440ad807a02b210bc041042d085602082148433010410c442f808610ba218c043086110b6021842c8b1f158c2c747438f361d0a3b4c79b0ed11ad63cf86b48ecb1e7c3b8474b8f3e1d2a005c78700151bde3c386f68e0f1e1c38346cb8f0e1b2a395c7870e551c963c9877c8e1f1c9438746e38e4a1b8a3a9c7650ea51d263b287488e6f1d9439b476b8f121e123a2c7950e891d8e3ca876a8e471c8c3c0472f8e461cba390c7630efd1c263b187208dff1d8c38446fb8ec61bfa37cc7630df11aa63cc86a88d771e5c37d46358f2218d235ac78b0c69017635d805c8d571ad402e400b8d56002a356c6ad00151aa6354800a9f171054237808b051a07b42bc4ee18bea158c77045778ac215da2bcc5610af1020e0228082862317a41884f698d063da23bac6830ee93c660228f189ee3131c7b847ff8bce1ffa77fc5ef1dfd3d862f38f609e4f012c7934e818d0e3a02795c2571e553be63418ef89e171a0c7854ecd80923b32765c0351d95048e02381229d831a1c76044098096102275cc23f1d71164e12285929d431a0c75042278092089a21cc04b087110de0258436886b012c21a443b809610ea34cc6830d311a5e34186968d371a0c34d46958d061a5234ec6830d3939c63418e70841700dc105451b8d0a146a28cc6850a310dfe343837e8a3f1a1428f45178d0a145a28ec6850a3907ae2b781ea8b3b15ac2ce411d808e047208fc047023d048602381208173011405c40a180660282085c0350215046e023811a8b0315a42c045858ad216122cdc56b0b3516662b585988b2f15ac2cb45958ad61652104c0370411084601b8210841b00dc106420f806e083a20dc0390835108601c8420883f00e420f44238072108a1bbc68706ed0de6343837886f71a1c1bd437d8d0e0df22c1c5690b05161e2b485868937011424d4de7806e379a1b6c5e506d93d362f48f4c9e2f1a1478b4f878d063e1a7c4c6830cd63e1e2a286949f0b10e42b6840b0ca93e0e2ed85d901123b7a7c0c025003a118a7bfc40d08c600742734f7d82e205ac03d80a09ef717e42c7449b81ae126c041c083017118e62b582250c713de632b85690b021a041248f7286eb0dd42f14f778ade176c10682889eeb0fb46ed431185aa0c426f1c3eb07de378a737ce6f1c2615cc72c4c61804211746304f7386c61a027b8c60308a212ba7adc35900d5392633785b506b21a026f3c063003208326d9cd431c92122c7224d819bce34842458de89a47348c6c081891b6539f66dc8d87031234a23ffc603098e18b2188c603099a18b202fc1d500ce00dc02f80351eb617142d68e7d06221ffa7b7c2c906ae0ed40ec83fc9cfb0b243028261075e0a9473e83768eaf19bc3ab4f6d83a60ff23ffc033006e3dac320883907261ffa7b5c2d3051d3d962b586389eb73d347b28f5b107e20147aecf5d071622427b4c66b0ee93d6e7a68f5b1ecf0e441c287fe9eb73d947b186a11eb53d967a6838f072620127b1c66b1dd51c063c487009ec300cc01c84cf09093d7e2278e7a9ebb00d401b8e8e9eb700d401b88691d1f19647474f598c06132425846398b5a19b431c4f578c0613243164f558b5a17fc31443c5878a1dd27a9c4df0a5a140a39dc7890e753d4617b865498f7196463d4f4f806a00dc1884f4d806600dc160825705110c461ae83109e67175c3164e979d2e18d263dc035006e0b941aa831697d70a646594ad78456325a474c29305320dfa462c60504c20f0415648bf86ae0eb419e4783899e189a3bac6010d2d1d5e1ab83b7067919261ab83b707f918e62ff85968bbf180c26486268b8b181416486288aff0d5c337868086db15a41b6441d8eea1e5439c436d8cae16c42bf41d583aa192434186870d420e1445f41d58c9200cc01b841d03aa177c1b686250512133c34387570d0e171431c476d8f121db23abc895071620321b6c649006600e420e85ad0b3e07542ee85d30c5a11fc164836c8c73227c1c588168b8b) (ReplayFast.packedGroup 6 0x13a2111c25b06ed08761738654821f09841be40a5814a08745858b0d13a2232c10e810f0c7a274405282c716020bf4579863716162c3432b8b0715f210541118aff0be61a2c76c42fd88aa3e1a111c657160e158432c8a9715f218f4052821d16162c344e88aff0cc2136c6d38ae104462bcc21184150a463962163cb0b161a15ac3508aed058e2bdc3048e44858f2be432b8b070ac2196454b863f0bfa113c7af8f930eb9043e052821d16162c344e888cb014a08745858b0d0d422bb408780a50c12220c443821d05fa2c0457c8aff13a20484163888515e6136c5858b0d0cc219b42138fa10f462c1c2c284250a2216e461f8c6d02fe1a3a442c4c50a42157a163c66d03b63f0403585af0d01043e57c80a5043a2c2c5868af70bfa2bb417e8b0115fe198444388830242043c57984270f461a3c1ca82c3058e3f041fd442789b61d143a784e91d9a1054583410f95ee02943368aed043a221c44088851106274422a85210a2e36ac793810f1cc6109c30582c30b2a38c42d7867f00d638fc05d8ec68b0b19b474842fd814a087417e8af715fe2be45858b0d0cc2182433684dd0b0a2c1c2b08edd1f422bca76ec4c508a212a4212851189ee1d343a1851085fb2be45858b0d09ba3d7c3ad874515fe19842c28b070ac20bf273dc40708352c2e33886070d29087605289d1043a2c2c30485290ad6151429f8b0d1602391657f84df0cc218fc3508aed0cb2195c57c8a97160e158473d8da715c23b747228af29dbb198426f8da715c2114476e8393147d39ee2dd8e7b0eb61e3c1708ae11f5f0ebc71d4fa38bde027c2404ef19de213e2585c0a5161608727d0c4151db3136c27487470e821db43a5857509ee167c21285949d2316ac2874b0b8a8a2c343508aed0a8a2c3457f86610a7e2c0426f852915f216145838e9116150bf617e878e9d23149c26285290a7e2c0457f8545161a198457c8585110e220c2aa8e9106ba3ebc54b4e9188a219b4304868107fe16bc03580d501b612b423e8433083d161633684df0b56143c76684250e9a3edc3a185bf0a230bf43c6450f8c161652286c1e70411087657b8fc9161a17f47d08529110e220c4e88aff0cc2087432c865715f22a5c58384db0ac2369c570850b8a4610260a58e7684471154290814b0a3908767e48b0d0d422bb40528fc9161a3e8457f866115ee17f4294856b13a22be410e868f072a0e9c57082610c16088c583840915e6108c20a850b0aaa04846f9817f1b41142e342850f0a1a3a442f885e288131154290860b074e2b8413083950cda221c441855305863e8c154867f1d3a03442ca8fc708f9088e305866d0b561a042ca859706ba0d8421a84090446100c76c82090b0908767d08aff15f2136c052866d1f922c3433086850a5215ac44388830f461d143a78ecd160e15843c782dd0caa142c27184e50a223c9c20f821d19ee2bca10ec66d0aa611f423d80970136171c014806b043a167217ec2dd09d6041417e8e8b152d3b3633685ab0d020d8427b84250b2a166c2e38ecd03c616027e4c5411f413f1e20184349f8b05d427c4fc389d211a47d8c7350e8d3eb63a986349f43153c7518f6315da0e145704f938ed6094c1c48ae1075e0dda76dc15d01c939167c68f930d62094c3d38377072a1a3a6d3c3a705c21a3c3c687a099371ac431a4b0b95e61d4620a8faa814b02943a889d119362bfa052c751014a2c2c4e88aff1f862c346d386650ac6221c44186a115da0d7474e8fc1152e132c76d855f1f623e826d3cb0b1f862c3457f8751014a2bdc21d842b110e220c4e886a115da0d747e08a97024237ec6d3817f1f5a39127e1c7511f493f060ed8e9c9f7f09442db4fbb84b60df23a8cb0b15fe1d445768fbb0d422c327dec24d06c53eee29485410a8a2c0457b86650856113c7db473d889e137c3b987790eb21cf43a98509092e062427e4fb980ba1bec10a4fb789be13dc57c874d1f6b1d6473d4fb38e9e1d6a3a8cb0b13a2029457f86650a52158c443888306ba3a7454b8ea3161a1d4429f8b011db63ec626f8fb115f13b6e2fc8665110e220c3478395074e2b8430882c301663b6a7d8c7a30e8a1e3c17e84ea8ea302947518af70a9e2c2c57f842b06ba2a5c3428883110e3a8c58685f90cca14a42b186790cfa2be426d82c309ee1d443a6874f0eee1e343d1859105ba0b84347821315c20e5413082a506fe174428986549f5f221c44182c307f63eb61d7838915c13eae78a879e9f53081c1894fa18a462c027c7c7a11ceb1d643cf4e3b84c20dda715c0811e31352e04080b8814b39d44e88fa5161a0294465c53b15fd029673a8fa116022bfc0908b0b1f4a2c3432f85f9110e220c3508aed05860294308845b15f2136c163868f0f46232c3a28425096612a406b84c500d62bcc7c78b0719ef105427442c79106221c16182c6814b2bfc58589d115ee10ec2158e2b1c76369c11c810f069a1c5438382b7017602940638d4b19ee01e405c4fa1961639d47d28b0d13a2048457f8fa10c22137c3328fa5161a17e444388830d422bb416182c70d1e1e844658759084a3e345798fa7898a11442544fa195fe137c58586650bf22bdc21d842b089e369c7d088cb0a12062c3474fa58c1e3e7e33586949ceb2c2c57f86650a52158c4e88f9f0a8a14fc5868b010bf21a845768fa30d1e))) (q (ReplayFast.packedGroup 6 0x12ba87ac611095918ae2f4862aa1e7175c2f084b2a1e3006c20f50ef8036106a876c5c70bae0a1a875c7070dd543a61278f1ea1cf021c04285e2a1cb0ba401450e38c0611442f385e2a1c31134234421d8d0e08727b8c60f07a21a5a5dccfbb1d6a2ed60a381431dbd0a4e2f3845105263dc2506c44b08d10aae1558a0d13fa14ac50942ab85562ed42998bcc855714e42978bb885470aac2eb82a2a1bf16ac81349d185ce27421d6c2ed075a088a213c427090143761648f28a1b70d5c19f43338666046a86cc303069640c4388502582024092047c06f017a023a86bc5eb0b0143560ee8214a1a700c422186b8a10719e433e80f4836706cc84150d18d72433e37581c4a06740cc1a7428f86060d3a142c2850b9e0a3a866c4ab08611b6609381750db20452865c24306c543262d885e50c51431e1e39018a18b092c75547f78fee1fd4035469b8c1a1a6a007c00f002e01aa006c00d002a01aa810c85b2041430e01f8175187d4306242811ca17f1014210430f8f1a1dcc2c84307860e0832184c10b06120c3c32a50bd899601aa85dc07d00fe178a832c23f20c942e624580a8a16f10042c5842e812301bc2338090a0ff17a483f429d80660364035429385260a742f141a983523fc223ac0dd08ea01fc05050b581d60c0c08350b3883e009408550b1845607740fa40ef81da03bc64d8506a15f01d405350ad81023b7a852c5db214942ae1aa908ea153011c024901698eb011c07c8edf027a046a60cc39b074e271a609cc1318ea0c1460c50a7817e301a852c28d202a0a2a851c8c7082a2392850c301025a041a84cc12501d2044a668d0951986110c6684ad7a1322b5c6424a21860a288284fc03700660a3284ec0c5213701c404650158ad215bc80a4c1386020bfc6095099846e08c46395097806200bc63c5095888e111465e4f3f83ba3cfa5f7c0c5019a2fba810c6cf2041329e01680311835325e186908e80bb186c02e4c87990e329c1168c96990f08ec1188c86a12718947df5091955e2ad420a8aaaa11f15a42b79070a11b15cc631508b824e0452844c043007e30da843c5c30a0d42162b4856f049608327cbc4151f2d420e2519018a103137c281507f85aa18b283ec5690ada107a3ccc06500d203740718798a0f715a42b58fbf1ed6326283cc56b0ada10e283bc2cf04a218a20a4c035029141d6668861d194d41ce76282a4a0e309241064c999932317c1f58c5c99330fb41f78c98a0df0b04314506d84a20d8a0a4c0f300f63b7a0a2c149028a00a2760c65b1d8141ae2e385cf055141a62f68e8ca0cf090c113506583c60822831c2f304ca0dda830c5eb0832161a82fc5ef051939de06d80e308fd188e0a585251ced187e311861f0bc50706023804503813b960a787931dc9417622a85210a353b960a7826706fd1e4e3298ee484cf178413282670f25416e26f85088423092410850598bfe16b431350578aa618c6796862f8c62171c31747838bce1e0a3c8c5630f21415616f86690d693b9628f84611dc93d0635b8f40a0a717b4145505188b612a2827c76d0eb915d62ba8469209b1cdc3b7504b8a821a52824c24b0421411e39d8492a08b1a0c339904385ca1952820c2070bda0a1a81fc2eb02120c5281ec10d067d3afe33783551d7d3b062f68ec0a07703ec08e40fd8b6a017c03540fb81f603f481cc67b0cee195281bc11f090b03f407d865488fb12142e6847ca06b0bcc132837c8693041c1a490338e2e1b4a10bc58b042d40c635d8214a05f173c2f084808dbf0c3408544b18cb6161a255c72f0dbd0ace25584b080bb017437f82b2a05b183c1e8869aa057171c2ea8480a05319cc34c50278cea182c1128596868717342f0828686770d0c323833aa01f034480744038806106a812c0ff0ca9408e0f3820ca043041c002808ca03f0fac1a746f58dea1afc046501d8df21b4a80dc85b0d8d3ff60838ffd022902ae03780aaa03301e406880b8a02f19443218340a02b091c10650138492082a808c66f0679307601680311839403e03c80a09f47149c7d1500d816e0f4a524cb1507222922805c0c1017e3762804c0cd0186347a6b0c02d006200bc6b0500780ba1c842d3500589be136c5e24a2183ba07ca50fc27f04151e265108789070a0e3c50f50038d422d82800c48b09f93fe61768ff89fff1a845c34ffd8d9e1b5a7fdc1891a413fe61e083789fef11342374ff585ba0df271dc2ed078238ea7f9c22506893fc607c811c9fdf0d547f34fed85da0eb41bb4feb83e215da7f4c5c306e13f9e1728eb69fcb0bb41d68e3a9fc70b941aa83129fc3095c1454fdf84ae0aa27eec0a51fb719cc1e6860f0d2d3f6626e85029faf10542bc4fd5840e0c627e9c2e7021d3f4677785e29f53196c7d44fcf857a0ffa7e6c65b1d193f2e2df85009f931d0c3a64fc180f200a27dbc66d0b393eb62fc8e910f463a62766c6571d993e8615e83fa9f270af47c3c3af07f53c9e1d78da69e2703340e64f0f85be3a4276ec5fd1d313b663338669179d3b0610385809d23158c333878e9d170b9c1bc4e4587462d4a6d3c2611d8131b604f85ef04ae0af41454c3f9e26070a364c6b70d912bde7d684f893a3196474548cb8bc20a2a345c4df09ba2efa31bc1110cd23c3a2f9c2e70629144610385ed0b0d109e2f5841e85fb18442f142c789b6) (q (ReplayFast.packedGroup 6 0x3cc22ccc5ff0b31477629384cf0abd475616490c2a2e30b241ff514d8ac210548b85053877606ea771c09708ae120220cc5eb1dc610640144efd877644ba74bc25b20a5106620c847a9ceb14bc73a874c9d0f005c085471b85c604cc8ea871b1d2d23a61698efd0bae3a1a2a5c54b08b6453447451cd8bd218a2895c5ff239916fe29785be9d0f44ac04f84d31d0e1e02287c24d1d5910460238045036d100e2088f40826b3a34201850e801704d409b800aa0ef09dc7fb41c9849243b483b400b80161bac0e3c1c700ae07228edc5e50b890c3e2fd830ea3b3121408d51d79d4a0a1a8e6c5e52399421e12b90409d2f421c1b84e8988961daa2dfc3a305c6137409991d50a12170c2df8e971d1147561d182e3026617028e9ceb906813c361648f0c9f8b14ec7e251d18f1e1d6c2804ee989d63ba428051cf85ca0d4419e51cd8b5218a27cac4151d3e3e5416351cb85920a8a8e4c5d70515471e2f28e8ca38b088419e51c38bd20a2a359c5630d6547060de829707e946fe0b5817100f605428dec0d3017146ee33983b90ee90bc617782f0a247052c88c475584ae448a28dc45b0a9a146a387c32f0e1e1d52258c5ed096146e62988f5e9f971d647e551b78d5e0b42782c6051e094446302911085270a4c3ff51b58d06183c78248e98a9623a28d9cd411b3605f46f551b1898e114423f51af84ae3bf2792c2e704b62ee43b881fd1e4946b60999148a357043427c45958c0e16528d4c039006e161a8d3c2570659469630783d10d391d4626e8750a347018401451a188aa12028cfc14b1fa53e8e22a8fa29d9706f4765900f02cd46762648f02a2d316a481344b1840e12c48b4865aa33704fc7455199883e120a8cbc5d90ca946560a085230a8607440dd8ecb02d5385e2a38e16a00314ac7af44178ae6105a0cfc1110cd240040cf519385ce0df21e1c14f0785385e2628e1686f70f1c1bd51918cda16528c7c3c7225d45ee20a917aa31b45e40b5518b8bd643ea8c4c1891a9d4586024804b0b3922be26e916088db113423644c1915e13028c3d14902f61e7a2c1c5ed0b054616018802b08e1460e016803109dd417e2b1905ea303116c29f851a9ea300940138f50a2ff12e4506517d88b63c0a8bdc4ef1fee041404581668c2b10542b0844d0eda1cd43b58e9f0c2a11a27f1c6591fc53ec67d884ee9fe70f2c7f95179820a13aa8bbc7770f2145d605880e4a05f027c8178efca2e706f4058806aa09b41347fb517189d218d63a48634a2df118c2f1516d8282150c28c46b38bf61aca178c2f100514476308845b0a7e118412f911ca2d719d41128340a2d3103c8b3c10509dd45962a1814120b91c6e38d85070b7e1e3a82fc6650f1d3c760a08f1c8df3149c04f905e8d5b1be4356511f85d2447a2cbc6070ce2165a8b1c0f3021517063ad87610f1e1c7c2e083708e7b10ac39e8790a2c3113c283505f8bde175c815905f213e0804268511f84b2447a78ec5410a463c728adc40722b50cb62b485ed0a220cb48ad515fa03205b2899d13302a1457601b8033050939c60a880f302e10f3630783cd1ce1456e20d8510a2b300940a84fd5a04a054232dc65b1fa933c671e846719e1455e225846ea2ab036c050515383fa0a32186c159061a0a12202c40508c545466948d87032e380a8a7c527013e05c23c9c26106f5099e133879306f94536322851ea28f10548a3914989ba45228a5c76d0e6a3e2a8a4c44d0a0d451e82785789c2f1144781432989ba158420a8328865b10142f14329889a368470b8507065a0ca464d51458e6a11ba8a1c5ab228319b42cb513f82e2036c7be513d880a106a89dc3c71b4d3fce33a8ff2a23b447428b513989ba141a89bc047008a06fa206c40d09cd44d623e848100723b8a2c8c5fb08561cf42c851338042139a898c14f0a86099c3c9837e861f19a42b1842b061e18d4195875309f944be2a380b703790f0e17683c306fd3c0e3088f02a25b09841e3837ea2570b4c894c5e90c59449e078811ca24b07440b651238c0a0b042f48629050e167c0f68576a243150c271c52308c3117c0a285190a361394230802888bf138c22f8516a23f07f40f5511d8c9e178a88dc13f22330b9c7dd44d189a201aa88bc5e9222b096c14351138cd61a5a888c2570bd2178a887c4351ce5443626284511f453bde2f4845b1ded442e2ae862ea187074c1dd83fa861f158c18744e1824e430a077c4e101dd0d2609683488e7b14cc39e4f8580963e12398c44d0e611b6607686d89f5713747d54ec3805a3b0a85ac12d216942e606190b8a16f111485b409181860242510c22b144141de2f49076842f08c410b48858a7e221213fc0db04fd0c1e12483068f3317243cc50a58b9242923c8c5fb0f2102ae05e80aa943f091c50f500b8186402a804c0cf20113b7629e8edc8f17197c3c54785824a1e123bec66f0ef93af62038ebc878b19cc1e245118cb614420eac5cb03a93ae601b8eb8a213184405b82aca1cb0bac8724f259dc63c940a1837c9fc30b047f050618cd63c2a12ec65b040e1dc4830825d04b200a417581090631441e2d8836d0bfe100c2ca51058d5e1a3a881c6750b3944060a9815901c943fe126806a84ff091c13f82daa1af106c86b841ea1fb184480c4fcd84123f3410550fb8cae160287cc0d7094606b46a550f78b9a) (ReplayFast.packedGroup 6 0xb448db875b0e9e13dc21588b307b6122c70d832b1ce621b21edc395009201140238d33247e0cac1ed886d11260d5c19d50c58aa615447e285550096005c00a804502e643146a4923f02ea346c0a888a5085622cc2cd88a0a18b05f46fc848b1bf93f160258045008e36946d4848b1a11166e452804b0092006c26d866d0b3616742cf85ab0b8e22c420f92251f2e225a552c6650a52005c00a8045008e151c29f85450f92054445588c11cfa17e4862868f154a1e8c3a78fc4a18b05fc0bc8d768933180c2e684990c4d3e4621c91fe91a316b48c8469b806e431228dc5230a35152e49d89390051053e0a7854b0d36052c4688f912303148c8c04f919f2214ec29b89fa9f23282c29e8bb29e3b1a844f648d182962342772c521098a11f2468c529135e26c4133414f8d36152c2948173029e0f1c468414f8d36053c29486a11e0e0ec4291918116fe14dc5b6469b8a46152c5a9869b166214dc59f469b8a962d4c8c08b3f0a7605044ed460d8d422c722a5c69b07a23b944ed854b166214e459f454b8c1a152c9288e849dcb0f2434dc69b0a523c1a34dcf1d13b62cfc29485390d362cc2468cb53143a26c44d78ee48e3b2344469806a8e3303c408d45bd8a82138a24bc44f242a3e4424b43718a5a137c38e871906e21e842de523da47a1e9292ac6651da9465e34291970a3d494e32f868ea4a319142898694a49f13743c745058a661412926c24b0415140e77d879d0a0a140c2dd86330d1d3b562fd8ed4a49704fc3af524987623a02923c07b00510c5e32c8037006a0c5a8e0c351239e05040e791c0a40b11449024f3f80823cfa922c6a51671490e1c58a649fc317a47f0522588aa4892920c5e108f548fe2aa8d289c8711542f384cf24492ef63468e4294030e841d48ae893ff2ef4500852d13fd2ef629a853b177948f63b68e9ea477057423d52398c0a0b0490345c3859218ba136c5c304d9129e2f084a705590d6e2f482d306b516fe33485bea46f198c347523389ba105427752258a4a11ea911c4c9060d413620a904d1fad487e25a91e38a4607642af517b8cc646da8bbc5a10f212bde17181110cd22bda39ec6650e7944162d08e56a09714bc7c64e858a463a12814c1331f8745243ae876d0e6a2d3a792d1770eb92d4626e917a969f105474f861721c12d0e31e916c967b116c28f4b378bde1be479244f1805a00c42784b1b8a4e027c2f7848095bf18048254aa58a5a44147a943cf8a920f3a527cca50c3a333a459c8b3169e1a9434f9225163522ce56f8b510d422c6c59b8a4f05a622cc56f8b510d422c6c2ad83ff06ba2a948f18393149d2cde5a886a116360e4c5528b2f83b22ca61ae917095bf22cc2a89060941b18044ecc66b209522d632b9232916722cc58d86a116a2488c58d86a5169e1a845a886010cd6412c5a18b3d166e3dec59790010eb61d3c8308529205218dc4ec48b3967a2cdc45988b51f8614a45068b2f0a8a14fc5a88b430d3e2d3c26486311e5a16c43ff8b490ea22ca2506cfc30a522cdc26d81d920522764506921f169e1a7c5a8854116860b443ad874f0c6e2b7c1ab83b907f1487e0ec88b3116a18c479690578cfe0ffa506cb37116622d490f8b4f099e2ca482b8a0d0b3e16c43998b490ec63a7a7e1cb3709b63f0c5a7921f8d3e48927e1c1d90abe2cdc8ee84c916522cbc90f844b1f85283659b84b50992133c5978b29243e283291ac5b10c5d09b6136846ea46718043358f20a4631e7c8278fd6a45f133c7d1522d887212a2915c2d323853c862f285b12192189c79086809fab439c7ea522981be0b6a913c08102a148967518b50a4473f6c56f522188b647fa90fc40f082a0db45a44fc38abe12d47e1521b877e3da2814d21b16a2152490f8b4f0d4a2c6c1df8f98879f0f3c814521fa4362d4490ec54920c1486e3508b1b0d3e47545a74f3f84563cfa053c06f014d364e0c68d92898f131c23d52198216059a1bdc261027e0dea90bc14b23010bf613082fca42b137c29582d0a40f179c90351ef889a1daa8d8c389070a2aea0e4c2cf03913c163438f04882f111420b516d8a4645b28bec66123dd15362f391b0860f15348be41e783ce0c1a909c5e70c51484620a82c6a41f14ac7d5520d8a923c2a1adc3ff0c5a0d6c798502d8a8240b2905c4dd0e35165633885948903133c229c48108fa114c20f52098c0a1e0a903c4cf0c59481626384a8a40715248164eb18a823e6a34cc6951d621a62900c4dd09b62f328ffc0b71d251c6e1d1871aa3bf05040dc518d8bd2444412b8f4d05823b4c314862d23be0d0a7fec0e91ff9421e098918c9fd30b0484347198e321d647f4506f8bd2181483751fd8c0612b2744c5fd1d113f463018fd08d5b00bc35690b09fd33fa428451fb8992151c2af51f1835e05aa7c7cf8f0d1d46de8f88531236d44ae80c82a71d8a44ac7524f6da01e455422e84ae9dfb02dc1dd82bd0c223f7a3d4c1d31df91c7e1dd8f6c8e3b1c7c3d4871d0d62137c296868f0b761422140c4cf050147e630282a6a3ef0eec15251f58bc20a9a8f5c52323d547ce29b8b7aa3e317f4298868ea3df17f429b868ea3db479c1fe51eb8a7e157a8f4c257054d479e33f862ea3cb07641ff42818bce3c3213dc27b0502178a8f1c25722ba17a43028f0d0b8a0a1c76991dea3c30af486151df8496)))) (q (q (ReplayFast.packedGroup 6 0xa242b5863b015e19441898ea50ba2176c2b4856f15a6018c022820b054e0b048c84ad3815e194431d83150bb62b4c1be8385234649847f086a516a52b4e0578651062e18ec18a80f31dbe0f54144856b06263a9404082890ba2176c5da8eac9523176c2b589ab13522a445c98385202e0e3c459925d176a464a548c56b0ca23ebc45989a9135602bc2ed85c90c760e2c1c48a9115a60af47cd50178ad626a44d583831ca222ca7f6cfaf1e852ee656a838916a502be2e480af0bb615a42b7836106ba08347f68bb9050e3d0a7f6c6511f5d3dce6328c5b0b1631c27a2c56b0ade419a21bc43719751e0e65d857318f902be057867f0ba2176432785690b9215bc2b686270c521e0c2ef84d50aa615641268517001e003479b805f005225744bb89191282263c20a920e815f19fc057856919b2156c2938c7107ce496a057c0af006e3d144d88b95070a39445a94f458d4a4312699cd3318e102be33f82890c86176c32885c90c7602bc18c8f7300c6019c12682871ca21e22622c3e507ce3172057c5c90bb602bc126828700c600d4728835f0f1102be144856b0ade089c1b18c45021200d40308e510bb6423404982890ba202bc7c18ead827a0f4c1564c4585120d8c62288f71d5931162ed85c907220e1462288c1234649841464c458bb619442e4837d02b2311272fc6a5175139462ed865124bd2ee615e8f42891315a42b590928667003c199433d8ad215bc72f428985122ee447988f709120cf42e885c907b60b2c7a24bb986ae405a244d0170bb62ee424483511fda3d0a244cbb90512405c7288569171e2994932908f091149961aa901697730a2480b833d0ba2176432885c924ce23dc4798bb924c9499e2ed85c906a20b4c8478286a4cb405c1aa828923622c7a7a1cf4307260e2c554409591ee00d42ed86510ade15b40a4837d163e0e2c5328109012a00a2930c0330bb619440a4837d234602540848edea4bb17442ec86510b922aa44358bb914550a2671d833d05120b048d14289a02e0a24019833d0ba2176c2e4862d01ba3b4c7ad51a3870a0e445294289867a405c71d90ab07aa176c2e48289202e0d543c450a99e9a20c2846c56f0ada01948d14c45851a20cc4188bb497f330a45fc817d1889405e92e908d202e42a4328863b06264984931cabb11e617442ec86510b9246c41c98b1f17722992930c3e707c2317a92ec33d211a497485482c501be0b0471d806b1ece23ca92fcbb506f94976854925d067942360ec908ca4bb17442e4862d0c5203f607080fca11b0cf41da8f2e8a0b113c2825017a02e0cf4321863b0d0200dc85485d10ad215bc2da924d20fe01aa80bc33d006e42a431d8e491e610ae611c80cb05713946321863b0b3e39443404f398726299278bc5690ade00dc1238f39041531ce6398573191939462cf833d0ba21724314859f067a17241aa8f1700be394278bc63b0afe23dc1c7886a9ca30cf42cf85d10b92189c0718f5a867f190c328833f052a405a699d08d18b1293e0af81531f050a261608288867b0cf41ab833d1ca20cf4321865118c234ca1a4c30306911e6601782351e810e362b7856d1e2d0cf619e86a507190cf619e8355067a0e345278359218a23dc47985d90ad2172492e806b0f3241f492d8e7720e9497619e85690ad63efa527cabb211e43142b48b8f0ad629940f88fbf1909122655d81f11909104e0b1847a867b0e3418e86430ca22c2c9288c61067a0d042b5856d0ad210e420f859f0ba217642448413149e156c2a8907b09522e4c5c0925b16de14842158b890a563322527c5d10bb2193c2b485c908f6496c64c85550346145c25482ab149d496e5c78b7917023e545b144138ad215ac2db824b0ada107c84b82290aba156483d8b8f11ea2de46578c6b197e032c09784128913122492cc559194512262448ca2993f1a945b14489994215ac2b68439193e17442ec855b0aa241ec52784a909122dba92bc56b0ada10da928c56b0ad246467b58b0a9e2f051478b50c58ad215ac5c785a1172542b6321865105320a5c19e4e5f848e082a1c6d191218a26bc8568b531cbe26c42e885d90ca217245dc8b95071a2a4a8c8d0ad16a6190c3288b0b18c20f0419e50f7849616da862c35515a942b672f8fc5870a2e527cdc28b1dcf40fc04a8ede9cbf0ed472883570c861944630833c9ca318ec2bf4d4981f242b2699c3b5067931862b4856b048a16da585c6430c761a02552c3b507f922ae5bc86a51791175e2e785d70c5122862e390f68c0f1a8434f88ec8b3717b42d590fa87b716d403543bf808a012c1ed83bf18c2226c2cd88ab114a14ac02488a1085622cc5858f650c0e2302450c3db0096149c731459b914a2a94022804b07b60efc630889b0a4222842cd88b30856398c6a4848f1cb92a961df84cf11760f6c34f86a5154a2302630c4c505650efe69988bb112e0f6c030804b0d3e1a94460889309ee3e6463088b3077e229444d84d70f9210ac25c85391cbd34ce44b83db0096012400d80451eb2226c83088c11eca228420d88a511660db429b842b116210547284aa59f36224a436c603009601142288ee68c0f1a7c45d44f78c0e19c48b043db8aaa15441ed889b0a7e229445584df154a22cc304866d22c10f6e2a885530a52012c0248fc5218a1f242a4854311822294455866109be) (q (ReplayFast.packedGroup 6 0x45e05586f3015a32340d186cf008a0aa463c811718c604ac117803300f23b7c0738333860a041a117c0ad191a02ac37981a3055208bc63c42a9808a0934055885b0ad215bc01b908f0416287c17c826917d2408484d8125189a352461a411781561bcc0568c8d18f2045c117cbe9034f09dc5104117822e104a0d1ccbd0ad215bc06780c30192033464e8c0317d2318c50f841318f2045e1348a20815b329c65e80ad019e030c64e8297180502b60568f45066a30d4092833119660d2c01686b70d721c1436d834d07b23272056cf45066232cc19a8c35022e1b6c36581a3193a0a5c6018195015a121c24592571975068e7a28233215631e208bcf45066232cc19a8c35063a17442ed834d21323274154817f0466318c63c80d3006e3aca055c02d0ba2176c36b80ab1e8a0cd4198834d063a0d2c61a81a71966327484c82a9024a06640c58cc1189a43e465e80cf0d5608ec52740ab991a02ac61a812518ea00b402081a70d561c5408281a317d208bc08b8cbc845f19442b4856f019e033464e8c63049a287c1f98ea8822f32340558c35024a31d401680410dae069c35581170e22154c660411781d204943c28117065632cc34d8c9d0196157463141a78ad615b433f8cc308821b220d1cc8d18ea068c64e80c70e0609d41f282b0834702ac61a86c70346300c05e80a7032a1a6c65941a397d632340558c35024a31d402086fd0dae00b41958215213207740c5819918f231346608037045e43e40d386aa81571b1c3bd8cb31bce3274055824d008e0ccc0358173034606c40198c6318062fa486c80a6815715ac2b680d501c6036c6018cbd17d202ac243848b086d379e3bd8cb30e2a17442ed82af054e06c40904ca78cfe33421ecc0cf07b2187415b477b8ef617442ed839505491dee38a8c8d0ef6329c65e90790cfe32ec6618cd10b1608c430b85a4994f0934071800f023d1c56646871518eb08c4527c67f19851c5618e86fd2156435463c47118ad615b427986c9887232ea34dcc7502fa065c631855519810d36126856b0ade089c14a8335052e0c746598c351806065484c434b808200fc6468335186908be2b785690492082c2e8856b045e330c2448fbf20fe32f434d904c845f425422080e31d59069e0648cbc800308bc02085690ade329c01a9093034e1b241a68c6301be405c7cd834b0e221c5435d82150002077435c8c79048e287c5f480bd1806011479a434d994e069c3649093045e01042b4856f07da0d3438887150d76085400081dd0d7231e40628a1f17d11b26097812918c630d407880470c8617442aa8cc10d2a02543468cb30532293a18fc04118f2425c0ee8fb8834f424c6538035045e01042ec85db0ad215bc18e8323063e30d4659804701e21c6476f8de702e606c40d3808918c6300c6268a1f025e436485790970d913e6e65e83470ca215a42b7863b1fda0be47cd80c917d2287c1895093868e190c31d86810ad215ac84950c5887e427a653c5690ad6329c8528cc321273dac3129079197a413621f8cba994f0d1c846904d063e32cc8498c6321b2431460d8c79060604b4653822f00821ae438a834ea1b302fc63a50c5a1260fb463150a58882427e83c8cbaa1270d1c846904d183631e4181812d045e379c07381070da61c5c1f0834ea11b194431d83152029413660d812d045e31e40ee90d89fdb08bc80a8c7903ba085435d8711202e3fb460d812d06953fb680a904d1fda318a826c12f18f2077411782150d761c441f6834ca02f0be480a82ff18f13fb60b08cbe9f3732f4117804106961c4438a86bb042a00040ee86b918f210fc01b82471d5b3aac65d4de7863a0c8c18f8c351966068c08d4c758532300a209c5d90b92104c8074c61992e423c60d82f9189704ac0834bb5872a2ed209ec13d1dbd2ed634e8b0b8d1a0252527c035149d2b4e1ab8f449117190c31d8c610d011086210817502ee2fda144c04500920ab207ec38f155102be1ce839713b902561448095015e2bbc445888d070a394457140af812a2b4c321863b015e1a04144888d0ad2176c32885c90ad60ffc07e8b0b0b6d03f62e885c901fa18b2585c24b050e0c4c520839315312b4e04a8289111622340578f2d24a12a462b5856f0482089a210cc2b03122fea194c0350ade15b404080f300510c5e2b5856f0387091411341458d8a1b940e14095815e15a404a8145002e379c435810b1825051604a8a910cce0a242e885db0ca217242b5856f0ada0c5c569909f214a3ebc15e828703da3a941538ead00f200a41948aa9139610840a28acd24162b12210c9cb015e0a242ec864f176a059438c851d189604cc56643298b92176c84f82890c9e19442b4856d013e10841948389165a2c2c2b48b4d0116176432781650a3a2cec8268b46976b0a243278651161704840814329851215a42b7856d0262057463a814507122d345968b4706522cea569c6511fd90c5e931838f07220e14434925c812b02bc2ed86510ad217242b5856f0c760c4c18a8ad3176a0c5c585924d012a0a2c7f08f6a9dcf30bc621858b186d3ab62e885db23ed0c5e057863b0ca20c4c2b78569062e4934585c0af16150c5e05785db0b920af418b828a98973124614832318950c5e32883170c763b9a5dac2890ad63a942e885db0ad215bc031804511ee082c15e82a695a7) (ReplayFast.packedGroup 6 0x1e40d883191e3200cc14b86430c9e19442b4856b0c7601740d99197234a41e404a8007184a305409c8c1e800f01e478c8643234a0254000857302e601140198edf01ce0a5c182800682732ec42c58bd2800f015c02c8569020e1b3436886e10dee42c40fa8c49192a001c5d8813884330c6403c81b105323c6418d822d0c86310c65c81b3234a2c2c66d41b18636011401980791dbe039c18c822d0ade15a450f86430ba2121c251849f0362086414c869d161632e210cc56f063215a450f822d00f201140198edf01ce0c6c24384a3093e06c418f817b04310c7e14b80011892311c62790b703ba1cb437d8216843315bc18c8569143e08b403c804500663b7c073831b090e128c24f81b10ca218ec321864f232e0a5c02c8001081e17442ed856b05321a741bf80b7012a0c7c63985730f0642dc63b858b0e5a22cc37d83a504310c7e2b48a0f0a5a282209bc001006215a42b581dd0ae61aa409b8bd28363194431d86430c9e465c18c8297009a000401885db0ad215ac64a8c8318aa31046648cdb03ba0c7c20085730b1642dc50a8bd30e5206c4354837f026e2d2218fc179053232da18dc31b02e605d40c090190946315218dc56f063215a450f8079008a00cc76f829700b20a6419086dd06361bec6248c47063e4352190c0e706320a5c02280570176044c190832b064632a41268f348643322c1908c89049a003a18dc3190532011414b856f0ad2287c02c86dd0daa1b9418d831f19160ca61eb81c6863f00cc05d832b064643fc654431b8e121bec18d8c7721aa322a18dc3d706d20eaa08ac10d00ae016c00084870946127c0b08cc7022a100436d872b08590c6606580cd24b23282000d07d00010c5621f86b885530a6465a41a58552069484442b7847608cc11c8c85192e32c2158c5d10bb615ac2b78243044e3acc19880e31e750176023805c8553010c0208c8e851f0334853423d80f202040b7422f8c2e41d209ec13b027908b62b4856b0c4a3daa0d2c3351e89068e26d84ee83432a7c1c58a2482c3335466384f3187902b60568ccf0916332208bc04701f2045a056c48f09223312001d01b0119000665f80011836056c0b08165189a318c5f48003213a216c373855119820f9c0bd81c6815701147e0405d81e23b7a004c5d90b92131a002c0450651000e134827704ea31e419e8c9c800300040028cab020a08e411a8c9d211a31e2000c0ab197a0014655812d000230d407481a1020e1b4400186f7019e068c64e8c8d067e2a42001c03f197a0014655812d005a15ac2b686d10d7210fc3644001815632f40028cab025a00b402390c5015a1b440008003180600f435586f300ba31e418190b5020e3134073800903e6045c13b8be8822f15bc2b68033248d01760558cbd00024314002800318060414328863b062a0014082908d193a00f4655812d005a15a42b79085041e330c134805c800702b43688047000a32ac096800318f200dc6a48c4d01d60c040834003815a1b4408b8c9d015632f400090c5008e0014655812d005a0c0c85a8107189a000c0048d490d5600cc3798be904e607ca08bc005195604b4082908d18f20c0c85a8107189a039c0d290ad023500060028cab019e030c64e8c030002045a056c0ab197a1bdc05680cf0186068c64e8c03022f0a5c64640ad805a02ac65e90c5000a32ac09686b90086427a055c11718c6001465583ed000a02ac62680eb195604b40d081070da61c5c056834e822f0014655822d0002323414a8117196508b664e80ab189a03ac0028cab025a068408386d30e2e02b40028cab025a407a0d3c071018e02320d0c005060232aa055c0ab045e318a055c005195604b408280ab0196031405f8c9d17d2300c8468033008a43e46a48c13198230d438881811ff902ae0028cab07da02aa056c5690ad608a411e82391986327431285b681570014655812d039a0014655812d020a1ba437587130e0e02ac63c908d193a08e405682f9069d02b60028cab020a423464e82390ad215bc1078269056102ae3748713025a08d41474005815a327415b8c63019604ac00283ef0dd90016055885b015a0adc11686cf18c632741f7800517d2057465f40058196069c046800518c231e411982b0822f190c2e88557176a3302056c22d01561b3c2b4856f015a2fa4019807b143e31e4182815518c604ac08380e701d23b7c0238c34815b02ac42d81a1015a300c037808d04d20cf413b8c78815b068408b80ad0912330c11680ab0d9e0aa463c82370aba318c095810701ce03a461a81a5214a046c14b831d063e32320d0c117045a02ac3678057018a02f40838c631806039c07481a1023a30d2116c22d18c60ade2ae80ac845b313409580eb01561b3c083811785f2423c1828c78815b02ac379802d015a323402081a3022e3274116831918c604ac65e861d194e1adc38283ef056d0c6608b8c9d01561bcc0568c8d0346216c18c8be902c632fa18cc1a721363134117c157197d069e2b4856f04d209cc8098c78822f02ac37980ad191a068c42d8117180608bc5f4806f011a09a419e81a718f108be2b78569143e31e408b824d015a323405586f30d9e04142e885db0ca218ec18c8305144209a4117807b189a03ac083812b024a318c61a83f306360ab2117c5d90b92455423d815d02c6313463180eb1895))) (q (ReplayFast.packedGroup 6 0x524721895e80af0044055806b022a015c4814115815601ac008808f0a52045429b90df002600dc01c86570b0e17342f58f9111f5045629483cd122e015e2f581148023023c055806b002614a4006800f00ae04e4008845b21be3e42008c0390a520f3400889750d3e0db44b74011802610d488784650a520f34008893f135210ac0a684d7135e12e42918e5c829b17945a191a88023004400980390a6e1a7c1b6854a827314a41e68139029226344af8537125105260a4852d0a5624fa0a4c14d12e904e629490df00263e442e681158cae46a202bc08f079602ac0358013007214a41e681150872015c0a48139016e47fc22481690a5a25ec4c08f59082a16dc4c385a1177905a629482b3096a25944b484150aea16847ac896e8273052429483cd015601ac047811500ae04e44af814d8a62248a0a4c529015601ac0478115002610e49108139124625944b4844b082a05247a68819029a1acc3b38e8318f621420a6c25304aa0f0c451414992d2259449184650072135c2db896f0972441209cc529079a02ac035808f022a015c1e5853709b624cc4968139127216847cb41398a6e24b420a8f4d102200dc01c8c7b109207c43468e0a80af004c21c8035006625d44d4899f00ae26340e88523028205a202bc4150a521134295893f016e0acc26484b500ae26ba08ac3cb002614a4813860b1ce6089488784a7016e442478182a304ae189416d80c183a63a6a047c0ab00d614a41e6800f011e04e43fb814d0c22116c3ed811d0fbe198426d81490fa204543f48415036606c406041b38fd21f7c00980390a5210e43f584a909921fc42db81b28363158433a9027044a167c74f87670d6a0b74170834507821f1a08ac611022a437c3f541158026162421c84a9099204520a6c7d50a6e1f7a09cc0ab00d614a41e68139029a14f429c8974829b24fc29d89228273023c00780ab00d6047409c85230a520f3422d85170ca619140a684c9036106ce2d08e5309e6368a0d8c9af0d4a23cc1da90da829b184400984a90872409c33f916a829300cc01c8ee4827314ec2919217114604e41c5881882733d3434f896e826f0d5c1fe4117857a457208ac69f0fe1030663d87c4811f02ac0358529079a030404787e30a76257a047c0ab00d614a41e68535011d03063fa898d0a5e25d2055c529079a011402580c101562504749845b0226263c1e587f70a5e25da055c529079a0304022804701561fdc1e581d1037d044e02480450bc2175415640c1809201140238529079a030408183cb05460cec0df81c107e6044c492852d028224aa089c5371e91040e08187e10a6e1f5a081c53b0a7a2492060c04b0092011429486111d26116c87982ad0796030429d853512c103063f0852d0fc902ae29c8976811f1fdc3f1852d0fbd01e6047848b0981016e0a682f5225901663398f7a80af16842ba4007800a001c02b8c2b02c630f202bc00700ae00140af816518d5015e003800500ae05540ae8c6a80af001c019800500ae02ec000840f0c9e19442b4856f0206016402d8c1117f603a406180c118ce317450f822d022e31646998c5b060a041c80e90b080b7193c3288103000e058c02d80c30aba333202dc05902c6302202cc0330ade15b40554007800e001402c855d0ab231aa02cc0c7017a032400286430ba2319c6038ca10aaa333c34a80950d1a0aa2003c00517c2156c5f8400580b6000406280bf0632001c5f78bd9045a0a5c5fa8be5022a2fb4200858b00b22f740028bdf01da05d403c84310956422a03cc11517da13cc2a98bf2800b000408a8bed0802001487c8bdb17e6060427990cd0f090166062800706322fbc1168bf5017e2f6414b8be5022a2fb42c58059008a352403c4059800215a42b5803700b2264a03cc007018a0c6405f8bd9052e2f945f7822d17ea04545f6858b0bb619442b58bdf06fa22cc1b4829917cd01662b98be2800f0c6406680bb0ad215bc0198a1f000e0a3c63f804500f20a5c6488059026e3144089805d0532308465a830507ae05e476141378ade15a450f8c7f0002103c2ec85c902923084510826924760282089c0cd000e30e418c828f18a205d408986d50dca0a641948cb4822703340038319051e011401980791dbe039c14b8c9100ae044c19582a880b30334003856f063215a450f8c7f051e0a5c64881dd008a00cc03c8edf01ce015c37886f70da204dc61c8059055104de019805d0666308202cc059065640c2003c0bf000e41e46028001063208b4606856f0ad2287c5fe8573006602ec2b5813717ee045c5ff858b132a43fc19f8c0106462c1209bc137000202fc0039079180a100418c822d181a15bc2b48a1f17fa15cc019805b0176190c2b5804700d609045ff858b177604e4393841708ca135c2a98f0b0e5a302c04a8537086104e602d80590e42168a09bc00720f217442ec85530965045e0248a9121fe0cfa08ac49f24ad001e003815d008a43e408b803300f23b7c0738137187a33540c08114826f0c64022803300f23b7c09d8f18809b198c1718370800f011401980791dbe0c6414b822d0ade15a450f804d0c86194418d81b11e320a643c3821924ae04dc0d98007234a320c5858c76826f039c00085d90c9e19442b58c29020630b46178c371dce05940ee8401042e22cc28e81370df9001e00082190ae6) (q (ReplayFast.packedGroup 6 0x1a6e3b186cb132217943dd869b0b62269c35085c511cd18962f285b10bbd09e636389a30c061eec01880010d9225fc4a88279104a1b344868eed11660e141c488e70c4a2172366c4dd23061d1c39a82af805600c47fb427992a21b244bf84dd23061d1c38087350d8e268c0188001005600bc1c58ff71166243434387ff21c60abc12982788d9700bc01885788d931b2c36488248d971b1c4d1803100023bdc2f488b3070a239c16986c71eae268a364c7bb0716142c45946c78d3e238c4d346b38d660e3c1c28a9c8d672c3c1c48aaa8667288418286f70da20cca356c665085617ec295844f09be1ce424942b19cba119c67a403380660ac209ec03302790176019805c8d5700cc79a469d806639421c6c03307190f6e01983da8b7b00cc2de469b806622d2346c0331e4118c601986308c8300cc59b435b80660d6a31bc0331fa1189601988e8883300cc20c42678066099a178c03305e1138e01984e28c4700cc8984607806644fa2f9c03322e5134601984d08b4700cc88e4461806611822c4c0332241142e019850a84bb00cc12e4587806643922a6c03321fd13ce01990bc881300cc20444c78066188a161c033058513060198f7c895700cc7c142cd80660b32253c0331eb5128e019877e893f00cc798449780663cb2247c0331ddd12260198eb2890300cc7554029806600a2035c03300d511760198e9c886f33b471684671c5110c61eb8a6c885b119c671441d8aaa4182138c27504e233aa20bd2551dae45f2209c64f0c8a192c31e91d887e700cc78f431580860c521ecc52b092d0dc6330837083bb00bc79f40418082077217ec68705f90ae61f482b8845f12d411740af873e02ba1ebc5fb0e790f0e2978636866704941994319830e0c6205ac45d01690eae291921686d319642f9421d8cb208721a6c65921650d2e32c903e868b196482243138cb20c4a19fc2d3222d067e29c819e83bb077435643358bce1202199c0e9020d0c56066831486630cc41c28391136d0cc64ea838b13710cae0bb8d088653171c2e684ac8643181478682c90b9e3b4a18fc183032a361218dcce71bfa119c6f94319808a011c154c18302fe342a14bc04b008a37fc695848b1bf50a3e2628fa7056643f481542558f3e413c74f40098002103c2938008843300cc3028ea50cda16b483790651d72196479041a784ea069a10bc10b0cb21b7c33f867921ae101c18441f586b240420f8c58d083a124a0e0c5370a7a281a0d9c443088e394a0d8c2bd1fbe0a8c76490ec816b098c05a8088829b09841524137806601ac87f824f0d01045e01980e321d243fc34041158bca16c487d406f8066011c03540679c8e33cc2338e4080cb008422b919880bf151421a405789be141a01cc603099214fc82840378bfe2342019c0651e9e00cc02b806f006e019c34f882a806f0e4c019805700de1a7c431403380de1a7c0d880330726053443140338072017c01981370362019408b879f0eb601bc08a86630d3e137401b87f902d30b7c0b4414d8362019408b82c90c820e4c41c81d91f0d04de037869f00ca24447a6880d07162254793839310890456037869f0362045444188351e9a0e4c3fe411580ca0d5c1da81171c760fdc32082c9117100ce019806f026e1a7c4c3405f80de1a7c019806500de017c4c385350a621fc449c8efd0f5220ac1c5813f1171017e294806500de0b2402f81370a6a14c4296811500be17347a687c1233a204208ac38b0726228c019806500de0ebc793906b022a02dc3e241379e9a00cc032881f071622a41c98f2710ad00d616483b5026d00ce0328035006607642918170806f00dc32b814c83633d3c0324067822e0196032806f0c0e3d3440283931eba20fa032c6a100dd00e6037806500ce00e44aa8f4d102e1a8438e82c903b23e1c1c5889e80731a7c0374037806e00e40a6836d0b0e17b4415414d829a20820b4c5610f1d05367a68998829306440c48d88827334ac0c68cfc81570c146e6408f9b623fec6bf406f80ca019c0378ea3011e1c747b1889f015625547a68383102d02ae0478ea300ce0194352871c814f183c4ec408f8c1e276404780a71ec60e1445c8f4d1ecd029e0478f631d4623b44488f4d07162012047cf631fb6480c75186a50f96237443888910b7e235a037c06f10d20e4c85489af1062045c35288f280df3d3c47986a5135e0e44854401388563b3a001c06f017a000c05340118a520f34055806b0022256c09c8011011e02ac0358013129614b44a24013816e0f2c0098529060e488421c8675204e089488482a304ae098431282db239e227c4278387102d04e609c8011015601ac48e8537128904e600880ab00d614a41e6895a822b2124298885680af149c7b04011811e02ac0358033007214a41e68011022a015c09c854d02920534721898c829b00cc01c854d0a6e390c4944139922e14b429b8909244623ea02bc0ab00d6023c00881150796004c29483cd00ae245c2968537121223ec9108439044a442463d825704c2211440683871129015e055806b0022015c08a80130a520f3409c910f086a05242db814d02d206c429b89330b4224e20d8c9af0b4226a20b4c169127e26a44c6842b0a4239920b4c5370d3e24e20a6cf370a6e24b209cce17011d045629483cd120604544b7869f12e9045601980390a9a) (ReplayFast.packedGroup 6 0x1e2a112c5a9238d00a61128028880f101c20f40f78a3a03dc0854349849a092414240eb81d60d22074c0e9214114861be90350ca20bd431b44f98b7616e48e844338092078c23042f18ad2195c32a42638bda43ea12fc2e5062504660dd900d037100a63049103086602dc1e582ad04c6097c178802902323fca278c247062513b633685ab0cae1a021d9c5f924a50abe85d80a084f3446412d82e70cb617b410381590519013e1d98f68805f16c4313402d84f2158c027802d005e0abc46188cf09ba1a6c3a08efb0f3a235433290010d6a232416e88e3221a23c440185f90a5a3d4c1c5868f0262223c1ca8378855f00bc36688ce805f09e435284ed09e2167c29086a1055e15e458d802f0b1e238c27c402f889e16344a1802f09ba1a6c3a387410eda3bec2bb8501133a14a4830458f8722203a2c6c02f0f221dcc3ac8769200215dc4a74579922a238c335920d11f224041eb87ce8a431a94276852089e31a9427684f10a43265c365876f0e921a6c4a944f18d4a13b490484f089f30e4441744f1855e242c365876f0e921a6c47f44ed855e0e441c784ed0b6248244058ec1108513b63de890f105209744304471813601aa157c6a5055e1ccc3b186cb0d9a0e441c78953129e21347f4881488d7037426b43b984920d8a016c04f04f213b41dc8279009e13b41c78391070a00b423586a108e2142c89187ac805b1edc4538855103a1904483802d0d42262a016c031000200b4471866b124e087436484d91f6113b63d888cf11b613b441e83890a16223a276c7b10a16223c46a8563005e00c4016866509b6068c3a387410eda1ad416e82e3071621bc40183551f5215e44704471917a19ac56f86a5116d11ae3d7850b106d0ee64a486a50d42254c506895886df167c1eb432789aa0b5431743118bd20c441ed85de861f3eec75a830785ea123a029c53b02223bc4369404f860e013c13c80531d4626744b986570afe222419386670ac60dbc4ac405380a60c3c751899c861f167c13c8ea3061e24f44ac8031005a0ee43b9874309da136c4b943b98f2225ca187cea3061e09e2193c2df05c61b1a187c7bf0b66167c2fa8031005a01ac279895912e6136c27686650e8e1ddc2c7858d0426109430882c3016647d487a41cb81ea042a029cea3133a0fdc4d6404f860e09e40278053061e14a4193862503960ee42d9869f0f7a261427991e28773072c13c8307009e014c18783270c4a195c32f85630afe1a7c4c2888112da053c4a982e306df136c35a87410c65072e13c8307009e014c18783270c4a14b40e54327864e249c2968920864f1ecc29482790cbe158c018891b1242136c29d82c70fa61d041dc86b511320b8c1708877108e19bc1db91c0861f09e4183804f00a60c3c34f83f7126d0c3e13c830700a6189418783270d3e243c36689850a7e0dbc3a2863312d90dbe399921f23090c9e31282790bf2197c2b185eb0d3e0c9c4c284dd0d361d0477d879d0d6a3f6434782dd02620dbc1ca8379116d0c3e13c830700a618941874327898a14fc442852120ba05548d0430f8d3e254a0e5c69f12d9014e4a785630cbe17e402981cb10fa00c4016896309b613b43a0879d0e961ad4347832709f1072e018802d06ae19bc4a7896309b613b43a0879d0e961ad434784f905ba0e5481e405380a621f43dc89630a761f9c0e982c30c91014e3dc865f0ac600c4016894f12c6136c296853b09da25e43f3874107721ad417188ac809f0c1c13c804f00a5015626e8c9b1ebd014e02a80530856258a02ac53712c5014e4a7865f006200b44b184db1d9e3f24276404f8d3e013c1fb87bc809f1a7c13c846b0a6e10ac32f804f0b3e16c43c887790ea63b3c4a9404f8d3e09e423585370856195c32f83070afe476c4408055105217b47608e8d10c222fc16f804f130a137c1878050809f14dc029804f22fa1fbc3d181110e9e13ea02ac69f0d9d014e1d483a50fde0ee445b405189be197c8db404f87aa013c028805500a605cc0e985431cce37ec2d381cb0e461bba235c69f12da0fde2d891da87730ec4311430787ee09e41dc83070d961dbc3a484f0860f1b2c3b787490e6e1d9c3b28279005600c43198307089645dc3c8846b0b3e12d43da863112a50c1e365876f0e9218cc43d86cb0ede1d2431982791d46246c365876f0e9218cc39b82af0ece1e740158031129225642fc8471096a0c1c3ec86d38a763a62319c031005a068a1dcc6cb0ede1cdc3b387651df618cc47191bb07721b4c7cc85290a823e344939177130918ce365876f0e6e1d2431987670eca1194018802d09e2068c2b887b512b217e421186d504263b842c78ed512a6167c48d84c90c611b563378357006200043be889d0712213432c82e50afe0d043ab903b224e3072278c4f1128518ce319865f0cca1b4c8c189588da700c447191bb124245fc4b643f784f21b4c75189150bf2197c36587670f3a1a7c48782c923aa1f3c1fb853b12010fde74c868f10ea0e541ab83f68da73a8c3698c6d105e0e4c1c586c68da70a0434f86cf18da20a2367c393071622dc79388608d8f219c79388bc8d3713748c1427984f2268c352869f11ce3a8c4d3427984f224c43dd869b0d922434363869b04f224c4364828112191b26015803122ad1a6e34d87328d8f239c1c78391070a217441286411165))))) (q (q (q (ReplayFast.packedGroup 6 0x5aa157c42117f10a0e2f7828a80eb3a8c03a427f8c6609fc0bb86ec84ff34640ba8d068153341c69d83231a6101d629486130a9215042a285550aa615440b5816d224e022c80c807501b609041ee8597087602a4195827d9bfa39ac70d8e5d07ce162c4f540a98c2615042a285550aa205b429485490aa605ac893808b203201d41ee827f01b6090433586830c2e0a0c04787990d2602a4031879d0cb2195c08582af1f0209f2141c617097e0a0a1eec6830cfe093c928860f01510a0e2cb8e051b9636b470f8e15005a10ec1f3822b1cca10fc27040a981b601ac388800d0036095c141916e80eb1da431b867f0e2e1b3403a8dc71b520f7436c89e313ce277c26d873080eb18746c78dbf1a72049c1f38075015212e44ef47b39a5a36f40c48d8a8f631a0407a83088f5f0f9c1f08dd68f5b0ef416d479d81b604da3ccc42118ad1c5e38b8dfc8f1f183c889478b9946186466c47698f321e3a38bc61d1bb51bbe691871702ee05d468146378c6e1e743b4878b0ddd129605e8ce7247e37e46f984a508ce01e23ccc61d0f311e7630e86368f33185c719478f9c5a1864735472f9c221cbc6b3478b82ee05d430e8d068ed3187431946378c6e1da40bb817519fd1da668f81891af5035606a81368c67361469381891b6d0cae3b48633065639f23c3c5af00d508be83a822f0c3232823c2cdc902ea36aa3c1ca5507162c3a3bfcd87032a34a2042c2a7010a176c812445780f60282213d07d0ee5008623e802108ae109a3bec0f50616082c32a877b804e139a3bcc2450542039201fc03f1b491dce2e485d908f5120e2e485d909051dbe2c38eb681e303c408f4713887e1c4c869817d1a89051601f814488830c5422090d08ed318cc6bb4765888239aa245cd871bd6062c6dc43dfa0f2122a1eec3df07b91d5e15f8240851b17242ed828c84fb09f414185e28ea73a941a1474b8b92176c14547498b9a232a381c5c723911b3e38186ce812300047b98bfb18ce31940488be08e8702bc4e6839b13a51cf61d38a428e73003c00681508e6f0e244db46ad97162df45b486ad1705110622284411c9915ce2b98e548e5f0c0c71e4727803e1c9a396ce61087a395a395c17f02fa34fa394c127025e36520a2c04302891c4e21f84431b3d1b3e3898d5102523562200c02122b10bfe6f283231ba906ce21f81b281db270c4e68387136901066f88d271b0a377c6db8e011b9e37dc6e9807501da0bfc2b984010081023e367808e8e4f008c0a847238b9e4902390c127025e364238fc56d1ea102ae0ac80aa8e37033401f812721a6433a38bcd1502fa35c2374c18519f50f7e1ef83e31c410f766ec83dd1bbd0c7e683831f1b311166159845908711ade06684471e810c5606681c50dd21bac35b831503651c0601880cd0e351b360658700811f023c3668d0f032a35aa055c0ab0e2d1c0e09587028e37110c7a042418092090403540ab860202aa38bcd5905fe355a38ac4df0e3502160428150835702040d581508e2704b409581251af91c4600680a08e133dc43078fd48d9f1b34367818302fe33ea1a7cf11069d030e3238680817b1c2406180bc8e0f1c1c69340c38192030c66e40bd99ca02f46934709818a033405f8cde897f12fc25e89f08a6719bc2994707863e37a2382cd5b0c2e357a381c12f024e354a068c04501a201aa380d00b201234da37ec9d5074a27ba37dc69f0d4a23da37bc1d700d51bc630591608af715ec2f842af8be20aba377cd190ddb05f46ba41ad835a489a370c5cf0549051601e8d048153051405440f981f2047a042c085054d1b762e485d908fd1b6e36d8e230466382236dc2350472381a36bc12f0f311b560bf817d19e60a6467040538cc2014a183c3af1f5e0bf483183068d9f35bc6d8817d1a251b36366818f02f2062c67e46cd811e05dc0ba8d00829304e40a4817502f6342a09cc6cd029204e2366cd0f1ad6065c6dd46cb88ce351a158c4b50562393a364c5c70b9e0a9a363c2c321851b0e323863f0d0216cc03546ab86ba0fe2346c4df1f3a48521fec6570d190b5e26a849f08ba0b5c1fe404d8266013234dc2570ad217b42f145d3808a1aaa203c6790cfa079c203865483cb079410444ad8ba61774256448b8bb21744256442f93ca27bc29689e6812310f4200848b012210bc39786c28cb7182c8a1414982ee052231bcd111b5e05f46b6463585861c7a00ec01f003907a60f482268c67043473e817502fa346a19dc6630cbe198457e42f7808e012419d401d803a0bda122c049048a01aa0d1c4db0c6a068a311c79d0d1d178613b85730525170630c8e2e8513173c2e382888b4f35e40be8d1c8a1315cc2229006853f0a7c24d85e285b3493418942938b4e142452683af05b1002600482928a1317042848a8f10461a8452f85b907122ca451345c1951a142434f8a8e8b4f142454786a114bd0b662848a8f05b21a7c54642d98b4e297c41182d90b73076c1ed855d0c610b662d38a5f1e5e169c52f83610b4e297c41183fb05b201aa2d3c5090d422a3a284cfa51502169c7d292030a8a14222d3c541150d14ce32c83550d01142653c89bd0c1e137c22785330cd6444c7758fdb072a293451d813305c619a42e085088b1f411c3ae458d8a7e138a2bcc4cd059602cc194862c891f0f2c2f0848f0442442228ec59f0426) (q (ReplayFast.packedGroup 6 0x271a0c5c18f0312062c68542b58d36095c83941a7818e069c13a86c10dfe0ad22cac047094e04820c7c18f031115ee13a86bd034d12fe2bd84be8313350c6e281891b3916466e48dab0316080a252c66f094909c61388e2c8b1707dc0f5457d938e0e244ea457b87261cda2bcc2c91f0d15ce6a18d9d02fa37b21fac687075e0af47d783f5050a1d24381869b03cd05e60bc877f236514261ab80f889a7124426944e18c221a6a269c0a51c8a2872248c0a5074a124225eca5107262a9a252c659208512461d489da88af037422b448b84c20ebc86e447f83f20c4a072c09901c9119e1c4838b1445118e1e9844585ca0d547f1866f23a5110e52c838b1625110611b8508887f1a1477944359a5606546c44431876206ea213c001081e027c241440d8c0244a20c1cdab231237220bac175091505e60bc817f02fa35020bccd9b030634220bac17902fe05d46e141799aee05e46cd40cb887e110c72740c581960314677440b8002111421e8cca87db2ddc5c6841516c10f761f38dec8743054404b4397808a012c159438189ba3ba2162c2c5059601aa1bac2cf05aa01aa1a6c3a515d90c566f18e2507da3772186c5cd0baa18b2185c6a116e50bfe2d88f7885b3179c2d883db09a6026c22942bb872e2c0a14dc35f00d50a463508b7684ff2e545a9838115a907762d890f107b5035602280d4803b0074231417785220a6c2f14149a2a207746d5817d1a9d04e609c8d251b0606246da41398272345c0be8d72827305dc0ba8d04812f052409c85a703021ba2032c09700c901e621f8078841f148c107427d87421cf20a4c131029101361d2804c84c718142bc4219809208620e0c531038108ae3328590844f180c90241078b66041a10ec6052319085e1e585f283e317ec0f84079819201e2107c6850b45080e6cd8dc3031a392a0eec181030a342201fc043007d073632b85b30d0106ce8ba8245054906be71a85c11cd906b67348cf908ce39620d4c56d0ad617642e8922c8343171c370417b857e0aec03541458256358a083c20304c503fe07f878502f606046bb40ff9b72361c0c68e0281eb0d741ff40eda01e1e5c05040418082380a073c15d037103361f287ae817b035c26b40ab81ae157a03dc55908fd01d62ad855d205500860108fa480db148c39c40419bf212446944021808201d40ac806d008201d40ad80f3021619ac2a085490aa611f401084271d7a08740a8406d808201d40ac804100ea01b40798f630a8206b2036c54500da15bc2b58075008203cc085866b00f615a432880ab06be02141ae867f20f21e3c0d7815302b606a42a980bd180e319c61c817d04f902f630b8cd88157196416c868080db01043c781af00ea03cc335868300da0c247b180a880db01d402081530d0619ac3c781af0aa602f42a0807b0d2603cc085865902b606a430986810b3e02ac189825f0ca60b9c0668151080215ec2f8801500da10d42d586c3028a44040738e3d1c2239746fe8e5507c210f436b40e78a8206bc07680e70972129407a80ff0daa338a07fc27708ce383207aca73148e28cc53a85bf14ed039e75180e681db129419883d5038e1b9436280ed056242e43658ce081db03d41c589d6815706bc32c80f30616092c32a877d081a02a42be837480f701d4309807b051a1d2c64b925080f709a4020878f00ea03cc085865905f2054c341866b02b606a430985410aa602ac33f83090dbe085c186835d20d203b475d829501fe01ec1f386ad1cd615cc70840ff817a06cc30b80ff00f6041c0be8dac820f343469a8d2f024e077207fce051c2a396c6d68e1f04561c6a055c6830cd606bc2a0869301e6042c32c86811ec63f5405484010bda195421a80ab050a1d5c2ce8f6a81cf1a943c140cd8caa0dcc7ea40ab8616092c81140859fb6089a03dce050c2e37f203ac04103521a0c33585410a8a15242aa85530aa209fc03d90191ec610040a884350046039c08080ff05e2107c03a86cf06960214213809b229e40e439c820f04523584055810707aa0332083c07b02a20d2c3c440ab9ac21b3c0a28def0e0a02ac6fe81070da21ae425e81a0810b1a0c335807b02a2021403ac0170cfe19f403a40858d0619ac03d815101fe040480c8613039a19ec81c83dd0ba2222c04241cd8ed2036c30382bb0e7103360e680cd017e35320e6c14505fe07347a086eb0e261d9213fc5550aa205c2120c0011e821c0421e8cc481eb26ec5378a67086229aa054c513226501d6812879d045d010603a85410a8a15242aa85530aa213843c7869122be090421d91270c26010431b80a90c6e09fc0a28683084e184c07a816d013e026c2c587ad0d0208a41a686ef062a11041f38700862b185c3d94241884e13dc07685af00d6026c0b640ed8d06165421a80250816042c32c87b08083184c21d8597008202a6127816d01b6027c3d64041a24e05140168683084e184c07a816d01b6027c120858b0f5a1a0411482470c7e19641a683410e460df4076804108820c5417f80bf0151110639486170e410bfe18a90d108821cb2020c0410c2e0bfc6c545978d06109c3b4867f0cf6072c8f2902f02da026c2cb806b04960c4c17383308b2f1a943e6458b8cfa420c18481cb09ce0d7c00d806a81eb195c2f590fb01ea1b7c34044e18aaa15440b544bf93660e2c4e24421a24e) (ReplayFast.packedGroup 6 0x31ac0028481034a0004018824100de10f2007c04301b63ef47ed867f0ba217243138043049a01ac37d86ea801b010c80a824d0cfe0004018840f0c8617642ed86510b9218ec04c80f11cee12040d2840b00220adc23c8033022e174c007806f001a08ec56b800704660fc41bb852502ce10f430b81508467093411982da856f010c1268001081e17642e48e770cfe190c2e883030c4e057416d8ea1015a0252119cfbd108220244628387077d04f606d871081e3156400880990086405433f80f115a60fc456b813d0476001402183f106ae19fc000840f19a200c4321856b0ada18ec2a8843901aa069412085090dde049c0908c0e827b17442ed900f055903c600880f1008500462ac86430ba2010c00883f10d2e025480a828d01b60574056c043049a120432185d90c9e18ec2a8806b01aa01bc0d4851f0372025c05687d68023010c80a828d00863ef480a85590086036c008409980860f5433f809901e3405412686e10f11026680a85c90002103c32885690f360f9c6998aa28023010c1268481034a19fc2a8801107d5010e32186510c76010c04c80f1027a0c4c34085690ade109a09ec0f11932010c000840f0132120c2e486430bb6194431d868107fe4214143813d02b20df43c4413d98262104095c69d0f1103c60218001081e02643b9848301ba17442ed86e50086000420780990ee603c424180dd0bb6172484782870ca205641be8e8708ba1e22078cc450cfe010c000840f01321dcc0198c870ba21764327856b0ada13142a984390a2e3e7c0d2840b18d602543778704819f190c2e885690b9215ac31d862d21ee1a0204cc52700850216000856919b232042f08bf080870214321863b00861a042e485d10c52000401885d90c9e15ac2b684390816069404c80cf0aa600cc28b8f9f190e31ac04a80050d423d04093812b0afe0d741b080f11d0e13cc6208c430c3230c2095c5c90ba218a400085690f160fb2067c08500860264321863b0d0215ac2b68439034a17242e88629000200c42b480cf045e1bb41f6857f15a603c46438c6b0482049c61e40998b92174431486430bb2193c0ad85510ab221640d4851f019e08bc04a86c102ca32946378c5517e60f8c15b857a8087021433f8c9907fe02646358043194502662ed86510ad217242b7815b06fa0594145924d06261e22042c12b0c8618ec04c86810b92174431480850bb2176c2a9816b02e2115c2358287096609242e9412b8ab2021204cc0010ca215a433f8c9907fe3adc8428712810b04ac2e885c90c5a16dc11781710dd6190c31d86810ad615b42af8439034a021412486e9013201aa042c56b0ba21724316822f0dd605ac09e838d02e200042078cd10bb615bc14384c1201e01a41ef854f010a321c37f412b8b6e08bc321863b0d0217442e4862d000200c42b5856f0ada154442c84390dd6138c0d48095034a1b043828ccf194a336c637812b07ce08cc35b45b78ba2172431680010ca215a433f907b07fe3adc2db87139826424221ec12b024e303a18bc6eb00421bea021c0010ad615b421c8cc7087a010c00280310cfe32bc0978ec704720c7461f831702e6324c090832318791bbe00080310ddd1c162e485d10c52305c6138c250c33186436046ff800200c46358c230dda1bbe002812b1e811bb663583ef19451bae000856912ae244c20a899a8c2f05cc61f45b78ba215a42e4856b211a092c31685b687d700040188c6f199e336c6128c83000a185c1f5423b851a00042b4823a884f109c92646e98002103c2e4856f04923f32067c00518ce033c62e46e59da60a6a25fc0010ad224144a3841512cd01e6000840f18ce2f8418d8c6500f22fea157c2af036e12fa370c6511c763aa236ec8930712210236ccb39071629f236ac24b062508ee62c8be10bc231c2056c0ad0382302a119cc87047608cc7a290ab19091b463688c5f025230aa368c127025e30ca0dac1b5224d1b3e18691fc8d9b068478244778b9e3cca202c603114218b20a2c477080904b6096812f028904b66f0812d1ab91b2e0f3837c86c701a41b140138cca004a362c3bb0b8100be2f2802e8d87137c26e8b708d831b04298852d17651b065db8537179519d633a85310a5a2d9233ad1f316cd1926334816887b31a841ec42d18a5617ec16844b18e8a12c22d7c415163113f68d58ebe837f19b42d58134837b19842968f8e81f306fc07c81bc843f087c2d79140859b0b3407a439f962e0e7c56d40298cea00a21ecc69f16fd00a6378802885a310ac2b184df05a20f642e6875d0146094c3bb84fd05590ede1cd83a515d1074e0e983570c920edc17b84968d7b10542bac6050bd20b04837862d0b3e12d42ba46b98d422c3a357c6a116ad1a4e3508b588c6f1a945c0459b8d4a2c7a103c2070b3518ce34f8ffe8be71abc1d945cd889e3b4490a42739c6233e41398e128b8b1e8c3d08fcb249d0b8617083708b830b2492a87910426167c0d085c489fb084c92a410d821a13f22d3c3b11d15110630282c122510fae095844085e70fac7ba426584ca0bcc0f54509837a14240df445988b23c0a259c5d120f212ca2d1c63d0c8a1a0224cc49923f9069e1f2861d034d0c0e000840f0db904066f08d5d06063742054c10101511676328833d1d4d165e58a8389156115f62be8385071e27120c7c9b90726))) (q (ReplayFast.packedGroup 6 0x19e433e836101a20a1414585cb0bda072c106872702cd06ce36c81b324160e2c54441b391662cac21e8b4482bb14d429d8bca816318d4058845c82b719ac34c4001800216b42ac82c50c5d000616285510ab200040ad862f0b6a11dc3178605042e0f2c0ae81b282b7000424b8559058a056a0f4c659055e3afa0adce3b0c5e48d40ea84410cde19ec15780e7088a072a073cfef0f11003e007834080030b1407385510ab20754317867b0cee0ddc0008137827e0f1c0dd40018ab218bc0ea85230b6a07a429383db01ce125c2a8800101661012006c5350a5e2e02000d235061a418400080eb072a00340ad8136800f10ac00341c186ee06e2073c2c501cd03ae07582aa81cf148c24b855120c215640ea862f08ee16d433d867707b60ddc07381e91e1103ae0e080ea83d3070c0f480270046139c11740e787a645d405880e6892f156424b90570c61070615581c10a5a14d44fb45098f1217a43598aa31cf2095225fc389070a2aca259c1770c590a7e14a862e844b1e242f482c105ae0a7c3a991e8806711043c4400d84b617a434382c105ae3f8488b815d1fa63eec006863f1fc20b0430285e9203200cc8f48ec51bea08940f444ab827e463a252c39114950ede2f482d31eae475430282571fc20d6c895828681fb46c407e8b1e873f0edc1cf449995160e2c5a3433b96760e2c53f415b82b61264350833b09ba46dc5b58b65081612ca24cc9ff09321aba0adc4a505561244255413782b60c2c35089e716b62e1452e8b8314020ecc1c987a515661db409b8fd282b72e241c88a8a826f056c09b8fd689672b948bd8b54895729c41c88b62892312441c88751052512463cf875d0e6a29942488b8e894b29fc1c88b7889331a843618b750be63e22248c41520ee48c20fec1fd0625121673d82f0826b195c2d585ed026910c609f843107623a542d38eca8907400c3508663163a0b8c1d284270a5a0f62001c4dd0e623ddc1c5800289031a94577447987122b1a239c69f165911ae3528b72887f0e141c78aa6840f2c742df8b7e837f06fc7e28b52837f166c8d6875d0e6a1db40df86a5169e2bbc58f8b8f24160e2c3338a65040e2e4a0dfc75d0e6a1db43ad84dd0d4a2d3c55d8aef171e0e4c787865714ca2e4c2f681be887b17e47c7442789ba13e47c7440b8bf206f2203c6a316ad0fc60988ff487d738ec05243e3875215ca1efc5ad20dd03ae0e080ea81af035c6a5400180021b321c6c00109490e1e000843e82ef00040bb4377800240da183c001060d0d160008708853f000414f433d8002101a187c001061d072e00081ca85fb000417e427b800209ea18bc0011fa90876000821c8613000478243038002439a16dc00123690b5e0009110856f000485d42af80024302146c0012049093e000830884830004841423b8002187a11ac001090908ce000834481f7000407d422f800240e2116c0010bc5087e000865483531a7c5e141a58d3e28420cfc5e720b1062e1d68afa82c31a9455d41458d4a2e2204ac5c51d310246048869f012904de0f68e8e82572f542978bd0822f3c9490a40f18bd2096c00640eb975e14ec4fc40d5867e0b4c12d86cb07fd033e088819f1ae902b65c890df171902664f78b811712412c5b1409593da1a8450e4091943a1a944f7408996f20216350869f16ed01e603c807b8d421a7c5b040799cbe2d8a037c49905650176098818a808716e416b403380fe0512018c60b043d0046239913c801f0a543bc400d8d0e1482003c52b0d19001611a80ea800300142ae80070002103c3b9800d0096011c002855502c212fa006c0050aba172434e80050c86176c328863b03ae076409b800d019e0c4c1438788801b17442e4800503ae190c31d81370c5a15547cf8095035207640e88007071a1a7433f84a7045e0f4c24886c1196d001e2ad8005808615a42b780050ca200341898a1f0bb6494419e922b0c8618ec340822d06063adc0038061009601141278001001e01e41f390a30e39003e02280470c8617442a8885902b606e404b80950d421f32006c007002e042c0219015000a304c00380430c8618ec0028681045a01141ef884b0ad6217c80a80470da2012c01d800110a610ac6568cc518fa319411a83e10e01001e021800524a2194478b8375092e0c4c09540058cfe001464b800f0c76190c0218117049a001c2e98001081e17442ec864f0ad2154c00685171f3e12cc1ae80950d42239433a8e6e801f19fc2e885c90c4e001c000840f0ee6001464b863b0086190c006835d001e0c5c3ce400f851a0212006c007000a010c321863b02163a1c079879d02d9001e2ac85db0ca200140ad837d192e18ec02186430ba2176442c80d5012a02b40b28061051a0224255805d02120abc1f88788800b010c32885690ade00147538a1f02e2010c2b4856f0ca200147538a1f000e000420785d90b9201ea003c5590cfe17442e48627008615a42b78651000a3a9c50f856b06aa419c2ce826906ba18ec00086430ada216421c80d501220f9c1f686fb02f500162e48043049a19fc000840f0bb2405400680051cee1dcc2408033034a102c0034005801a010c303800d00864054126867f051a036c24081a508160014019800780de2b5c635843d000e000401883e71e810016021824d202a0a3406d800d0cfe003c1ea8ad315ae) (q (ReplayFast.packedGroup 6 0x81c0ce8abf1592272c568844d0a5e412c248875d0bd203f412d914a833b19bc10384dd0136180483088e3078a14a43598f890eba1cd40ce84b521c2424420a8aa2833b15f43c485e90a12189c82c8ab1156e0dbc55640f1813200940ee809b01e219ac3ba8601079207543c4803307be0892078cabf15922aec4e58a990a5e412c1ce83850cd204443ad876115520e441f083e70e1a1b8c515819d065e096c1f84099804a48744358abb03a2000407e83e107ca0f9c77a813f1bc2376c0b583630a1d00960ee809b013203c41b690ef03ba0264078809b06da045416c841b004a009c0e8810b0412000403484c085b303c42d8906e840f179408a85b106da195c04d81d505fe106c1038e49003601ac193850c81e3487404d82d9243a03f41c7839311ee2e045c78a65061604fc078852b16dd02660ee8389013219ac3ba90610a520bdc17d838f06160f2458c430b8f3e1d6c3a29231060a48ca17dc66b0eea026c1e486b285ef41843008553005d026604d809905b30e3c5b1409983ba026416f82dd013607541c782fb01122bbc9188207171d02660ee844d09ba026c07e838f07262e0404c8a650eba1d6c2f4825b0eda1cd482f8f8b17262e3c336910683bb077413f82d9097e2c5a16cc38f070a2a8213fc66b07921dd20eecacd033f0e3c5c440e792fa260c4a6923d0765034648c895d131e09544d0409b899e067c904859f04fe036c06885e70a4e026c0e8916505b247ec0ee91dd08f614a41408113078e0bdc7a48eaf0bf610ac3ca84df200a136c18540d1a41219dc13f9209099e179c068922501360772068c27f241216d4073867b03aa083423880db04fe48242da80d101ce133c0cf81d50036005c43684e70a9e03ac11782dd066a156c1a2815506750d16075894110f224ac48f892500a61f5a19dc1830fda1f743f287e10ac6199402a433590da153c8ee40db84fe48242da85e703aa19ac300920d0eea2b7c47192072032036c1de841d00d6011c04f85270cf63bac1a2832b06610bde46683851135039e073827fa41216c4293833481cf19bc90485b1099e179c0ea80e70676011c00d80170092149c8ee867f0cf6107c17b834108f60bb417281cb23e209fa19dd2090b6a11c2073d239050205540af8ff901cd0c1e2dc9170859b1bf41d483a3163d0aae3348714852313242a2855e80bf1504200805e84ff46fc28a816a846b14cc87b8fe2841b08d408d41fd840a045204ac4f9012906f648281bd174a0834592827f070a0e2c5ac8a6b03b207f45d1860106b509fe55e820d07122c92106c1bd1ec62e920fec6a516b206f47518ba4837b06f434981d9006a07f2103c66f090a0db20fec1fd164a241434f8ba30d422d642dc83b7071629aa0fec6930d3e2e8c164869f174624141d785b9008647b20e0c48b1e1a06fe24d830883630ebc1fa81b1060e40620dec69f1745059e05e81c082cb050428d415d85d207f2072c0e50256287205bc0eb035902b658b838b14b90226006842e80b7490c58f402988ee0a9a007c603095d000e00085510ab2016c058800f0a4e148c77a83cf02e602b4352869f193e022458f8b811712000c01480b708b102b605686a1070a2d4a056cb1d16fe2d845bb8b87172a136c29687511f1a02b43ad85f920be0d9c0de400f80b638ec007400d801a2e2429d8b7a82570574095400f8002156402d80b11fb6003c0b2869f01f9059613f86a1163a04de1c48ab8801f14cc7f7835505ca19bc0b29127001e3afa07cc67b1f0903960ae80f9141502c602d835705862a9202dc0b100b6148c00081370042154409080e502ce149c34f80910c6e04440a2852f078636243a68c9f11561d648c341678d3e120209bc00101ca148c058816700b7154409b805b023d059e2a880a50a4e3e940df81671796081c5e841bf810a2f220b3c1671422081c50e416782ce06fc319420787b206fe07c80530121039607280b082cf2f545d48e750785014e26d83c300a61d342dd8fb481f314ec2968a1081cb0b0c7c340b181ca480c07285230a4e00042a880f902ce02c434f88ab0d3e48040df859a80072dbc2fb852b0972000a0dfc63705c60e2c334838516c629948d8914d02f6095c8208b8e8163154405880e482cf1a7c24080b1877602c207cc16716a606fc7e240b1816203e20dfc38b07122a4c1668ad482cf059c363829109063ffa0d9c1310f51059e5868ae115f22bfc5798b010a5a1d447d5838907162c1c2078a970a2228fa072c5511f4a000429185270aa203940b3869f012222ac24081b3037e0aac2df8ba483672d1c1c28b8882cf0f4c2698167179228745ea81bf1751059e05282911e3a05741ee8207170d039629185270ab203940b3869f093206cc4e0838b13b906ce0d982ab041a0cea155cb2d168214bc7c6828b9f660f0a106c5bf07162a120d9cae3071629020b3c0010ab2148c07280a502ce2d4c5e48bd1143a16fc24c41678002156429180e502ce276c1c589be82cf000426980a50242148c2a8815d02ce1aac6ce811108f22cfa0b3c0010a4e148c2ac80e502ce04842a882c3006201ac0d982a11db6025a0d9c60b20ae45020b3c4d3014a3b640b38b5317922874905849882cf06cc10640e585863f3c12b845d02ce0392106ca1913ea2844501840b141506ce76c815d0365059e16182cd1f9e) (ReplayFast.packedGroup 6 0x17ec2c7850080db16a42cc401980de033c00c806c81a3150c0f1406d8df623bc35089b08033033c037806d1362034400c83bb0fe500661ca8017002a006400d81130a9614f42fe8957038e1a3c3d1874f12e2004c0ee89a4838f19844b8411392ae0e5c4b8853f131214a40258045095a005c00d84e7022621941c68053110d044e04a80db876a221a068c06d00de076406786ab10ca044c068893b048e0e5a068c045008e1fcc04789b1090e14f406d80d10296153a089c1cf01a30e2445d406d819e085434f81d912ba07744d5856301a20ebc1da806d11822234294897709b62bda068c1d90032006c022804700c6071c3558113051203447d08941041212e448c852708f6107c1fc86570cfe160210ac0cf03b208940e782150d561a7c43583891181089603080630d3e1fda10ac69f01cf018403183bb0fed03460258045022643d2067c06f056a005c00a80190036033c010854a819f1e3c067802107a21fca067c4f702e6033c10a896a819f05cc0be8fa50a8214a4068821502e6005400b815109ee011c45989830266113c26f905b0eb61d843a786e3019e039a036c17300c2011402380630abe01b404b4215842a00844b8421582fa005c00a842b0c1e3e944ec81510aaa04e20bec3c902260a2416d40e789ee3f6c43f40d1872a1e3a037c0d102fa01bc7b4804b008a08544a08113051208f418488cd0736226a037c0d11ed205f4068806f008a012c10a894080df05f40258045044a0ca430183970a5200bc350804b006e0afc02291fd08b601bc2cf80e6844b250413582b6842b044c8fe417d81a205f47b480610096018c11e8f49006e3abc2b185fb044a1fdc0e88411028208544c742259ed208f402580371d5e17ec2b18f490d421f340e884110282237c10ac5cd04a608920bec0d11ed205f411e8f4882fb03447b4804b008a011c29c8037047a3abc21582151b66365c69e817d0aaa360210ac049008a085447b839d0732223446288c0842b012402286a1074e0ea444988c510e5036e02280470ae60c6414b40d181b6034419084f70c0200bc1588a0d243a1a2430982d911d61a9c46c87cd11be17ec1eb822b0f56173411881e10d760954155821485b30e141c883c908822002159c8a50716206a158c5610ac6265206dc0d1072a036c3508321013617f4025803700c2006c03188eb118e2364225853722fa10ac3d287a10e761d642498f8d11be148c220841b0e220ac206dc32111ee11041c8883281a303441ca82b3056e250406d88fd0c0200bc497891f141a1d4449542b7809600dc49a801b07661e8c3a2809b11fa249448f841b06da484449740d185660114025806f0b3e16c48fe845b056a21b406882b3008a012c194806f0b3e16c48fe845b056a00dc1ca86a1057e039e15b80e6857f0114025886d06523c3446342b7856e3c347a442b79f1a1ac43d383b31e1a3aba15ac545072d0ace02580450a520acc135c52920c2250449281030a5a078c49542559ec6224a123c045008e1fcc2a88178839f011402381cf076204fc0db423d809201148e542258092011430282ac840f012c0248941135618247db41e3808a011c0e891de83bb19b4378413980960114023813883b705b48b18170833b037405040a3a2b61442041c01f0b0e0a6c23f403380660164019838f070a020c41d81dd0145020e019838f0106028e35281da810700cc1c2838f1076028a019c7890dba00041c4819d163a00cc04180fd00020e240ce8b1d0dba07763c481e303ba16f20cec083004203f2041c00107120674041869f1639020e3c4852303c6020c58886890d0a0b5c7f082c10c0a0d0c80c91e91fbe084c76283d322d2165c20b88b281070e540418f2a833b00041c486dd0d3e028c58e40f78d0a11542f78177235d020e3429019033a0afc78c8e2b010603dc11e41dd84b23f84302901903b9078e29181d122da05040b584e5021507762f482c123d2078c14340598d4203f2028c385107500063c4884100b22acc02880330001028e3c48033870e09642c6400180a20164559868501462aec300854115be000477c86730ce2089401940a3955a014402c8ab315361e24000857d183248bc35981dd01461e9410340a3896a112c29e85230bfa1a1439d849501460b5c1608605068647a42a9843283bb1e24220805180a2076a02cca9b000215f402c81db03ba2ac202cc4ff155e009402c8aad000215f454d81330a0a1ac43d383a7040f45f4558405995361e24000910d0afa1acc55791ad0d621e9c558852f05562a5402c91b10d3e0e9c1d98ab90c722ada0eec69f15760aac7ed8a9483b710fc55c41c78e0e1cac18f40b5856e02d204ac4dd0cc60b7c04a40e9860240cc074419d850a1c0c3a482b4828719d45c4852b170103c602a80f10216453a078c25b0ee23bfc12386f680ab0bd40a18fba8003014455c809b0001014634f80211575000655781d11082487455d80f10002081c312811506da2ac4322865d0cde19b455682191f8e45b454a8ab70a6e2acc0288563085601541928e1881e3424455a8aab03a2210400091fb15622ab42fe853701e2108c2b08aaf03a205cc72d8e591be6150c0e38ab30dce173491886f303be08dc13581f281e3424455a8aaf1556167c21182551cb2150c559409983b601aa012c09b03ba009404c80f10cde)))) (q (q (ReplayFast.packedGroup 6 0x7632b8f7f05e21c7c00e4231962e1a945a241c38c1e3e7c2aa860f1d4619ac7b88f9f0a8a276429480210aa6070c104862f0cfe033458a89d5162e08c458841c396962d143a88b38805316b40e1802884a746fc146816a848f04e426680b304c6164c01441d383a6150c8b6814109ca047c82942318b3e16b41eb88b28437086c2c5413584b2454a058ce7102d9020e1728659224e0abc19b8eb6809f0d4c100825e808719b409a4035806a013c5d08043080d013e01080348087094c34f8035848e2d5c5cf8231173a2e6c01a8b23009e3f945d08af10bf202c44f986d30f4a1ddc1d78043010502c61238b57006a492c5914035848e2d5c5cf81c501622e6c1188b9d006a27cc90d81d323f62e845788b97074a45f43d287770d8900d61238b57006a094e7518ba0806b2e7c1238b57038a094c01a8af084a708c45ce8b9f173614ec1d383b30f461c34332824716ae0714171811107160cbc53483471f9d091e5cf82470d4209fc5d04247870a2c8a118cb9f0b5a3d941188ba120c23da42a9829e84631a845ab822b8b5a00c410bc2c9008a18ba102c32700da473209dc3cb03a213242a3912f1e0604ec10b41a98b66081487d40c783522dcc0638a7b04620e0c59a40c78456031c2f481a916e61a845e288e30c02480c7f082c104ae40647aa91d723d108ae0d48b730d4208aa063c1a9018d08ae7ed8bc4835306a47518bc4835308c4115835d035108f62ad8002835308940d4423184622dcc11e869f178607142bc423d9ec62f12118c6a1178a1a941e48f691785044e08980f084572b041c48b34818f11ac5e140c5818a37740638ce881070b24786862f0a3a068200ac0150105089600a83068133005404c40f1802a03c20d8c015036102c600a80b0842f00542474003802a000a10ac0150f0d083e00a829a841300541624207802a0dd20bdc01502f5078e00a913483c300543b741dd802a1e720e7c0150ded071e00a83fc8087005402141c5802a16e20dbc015061d060600a858c82fb00541884151802a0fca09cc01507b5049e00a85bc822700543204103802a1062077c01504cd039e00a84e281b7005410b40d1802a1342067c015041d02fe00a86f8812f0054230408f802a162203bc0150a1501be00a825c80db00542a6406b802a13ca031c0150539018600a840880a30054263404b802a0b0a024c015094d011e00a84a2808b005424f403b802a01aa00dc01508b900660ca8d78802f06046904015802a01dc00d8045039e122c03087f2802b01dc00d8049008a011c00a80770076018c3308051003607641ca83b5002e22ec443811105c607744d283b30f461c34197838b068e3f3c416401780360e54031803b0032012402284c9099e01bc1648605054e094c2eb859f002e1e943bb804b0f22023c1c5889711663a2403685611161023e0ee88268097226c1c58812802f00ec0318051076645f40ee8934802b006c00a80170479005603b80150fe603444c4401780ee006c1dd87f30f9201bc1c587c2802b01dc00a801b008a005c0e7848b0fe5005e00d8049008a005c1dd8047847a0a8c45d82bd071620b200bc01500c6137c01d866100321fcc264804b236e1f5a00ac4ff00c6006c0ec803b002e0054022804702e601dc04b806102a222ec047804d01b501860b980510036076401d8045008e38ec1d7806107c6221a04bc1730036076401d86890032005c00a8045008e1324245854f074101de34f803a80c7006c01d80450d3e25c4245806f0565018600d803b0d12006402480451e360ebc130854f09420ab2028c03b00320184296805109921a7c4b840618076006403085370a76018c49584c90d3e2622031c529007600640f1807709921a7c3f940618a52006c0ec8045008e258429181e302921f82025c01b072a08f200dc01b1e7a00ea00dc01b0076006406780630aae025c09c842b00c223ac0258037017d025e030801900c6155c01d80cf0cc2006c022804711a61f3426d8543036e237c1ca91b680c7006c0228047038e06e404b8062819f00ec3fd8019099200ec05fc0610d3e23ba03bc03b0a52078c081406f84ae0b043028ed280a314b429889248037006c2a980188037006c0e38047008a01440a4401b8032157400d80638f9a0186350803a803704fc1df813f028204c400d80518ab2006200dd137072a006c01d86a111bd006e01d80170036014479e852d06e2335c70182e307ce21cc273838c807700ec0be80611d46018c03086a5070a22ea031c02111dd014636e838f00a1018600c80418aa6418201dc0190aa625dc0e3821500c201140238063041225740e3806f00320184031803b090e131410380410a5e039a020c919089a26c42fa856312ba136c0e38019096a1e7c06787310eba1dac1b5826f11823e4c419403b80de26c43df8019096a0184025804900760114023894109ae17dc227852b1ebe149c7bb875d0082044c70e8dab1cc6334c3b58127017e071427a842900ee078437380ef0d5101be00c822500de263a112c06100c6148c0f181130fed085600c8061008a011c03186fb136225dc0378209931e148c0f181490fed071e2ae801881cf1fdc073913682270114023814880db012c024806c819f137c030891909ae3e34243875b20be081a037c4df096a012c2648037128226ac295844f0856) (q (ReplayFast.packedGroup 6 0xcc42be8fe9012100464f7806513be11344f1801100de44e48dc813113c240d47e98611031e17b40db406f93d6278c0328e3b139e137427f875b1e1e271c6d38395022900464f7860b0d3e27b400884ec80cb03644f780e50aa2150406a840f01de27541c589b90bde15f404f806f00ca11f42ab80b081df03647b189ee81cb03644f780e5079a273a072c31d1e02056a06cc09b0d120242009c09106da18942078fc713c200dc4f189eb058e3f2400940d593c615042a289e713c227943618f152001031617791c481872f5402b8bd6817b03540cc819b032633ea044c19b03323422039cd1b032e35da031ce4b032e350202ac60d16a500f653186a1152500ae15190fd054900160e8825b00c60df401591190c8e057c17a82ed01de076408d8eff02c6015488a91170bda0014865906d21da157434a8423007a1da4072403d84d239bc0e08e131ad20ccc70e400580aa43b488b806304b60df417a802b02c60bb408d815f01de076406c86470d2a030c122807307c202247098dc91ad200f4002407380e6022471f4073818a0f94712405584b6018c1be82ed2232076401583b900aa030a031c155005501561258062807b36ac70e83231c7d00ae01580f5007a01542ad8e97050a02f40d9821f03ce01ca10fc25b0d0e0df410f828d09ce01cc0139070836719f41ff40bd8cf20ffa02ac02b01ea07640ed402b805600f60a580ee805700ac01e855b00aa04fc88d9218807b04fc892402b9e02096c8e182831d2e06cc015855d0ab600f2015c25b050a3a5c14191c31e0200ac05e855f00d608040ed41b384b6470c78081af8112031635280e4805703ac01580bd8ab2156c04c402b835e00ac01ec079084606b2015c55d017a031418a82550846380c71f8e3119f2353c72c812f044601ec11c802b007a100a0d7c6870cfe0cf40d7855d036605c20d7c1af035a2d843508ba884c71a9434f8aba84bb1a7c5b740f581ea27440a99118829f053c072423b815e1d0c4e741158476045435089e7081627aa11dc6a113c9085e165803a807314fc01c845f0871081e2b08563174d07961b0867f042d045635089de81c716d40e74011822a09241b681d5219200bc07180110476083c13d81e48083081c020840c84ab2e3c5c48b790ea22d8a041c083024109065e682410d3e0392120c0eb0a52132404c8241038a2dea120c6a1179908de4f38ae902222dea118cb1d069a2e52061c63f0185005601380148447021445540b5860602d210dc1d10955083612c821a83e7076491441ef89ba17120efc057142d070e1c489dc8383011c2c18d8d1b5236b46c7828521da186c3158acf060a057c6aa41b384821b7a0c4c67516dd050e243814282f7132406b40af815e0b320b0c18901ab03540c8818d1a01035668981971add02760bd82570bde0a0c143809d040200ea064c2b921d63d1a04cc0030abd02562f5809480e71a0412580991f9d015e039809b00ad01ce064807300ae03540b0839314a505865a98c6d0b35035602b80f101920e4c54983930d4a023453240c980e62aa4038808d875e076402583fa80e701cc1b28f4280e70e1402b838918da2aea038c16115a9015e02b80d503be2cec039818b03e5015e06a81c100e606cc26e841500ae13a412d8415089a137413485610e8e1d043b6873522963bec7eb8ff708d217a48a481ef00e20324098808d1f761afc16e82ed0e4a1ad40e185a10cce2c320e1c44d082a11a42238b4f0b49070606a81b3082a077c039838f163e07043a3876d0e6a3f5c7fb81ed01162d3c3c08b52838306cc03984dd03be07048a48131071e2c7c20a84ef03861ccc3b183051fad070e0ec8b50838310543ae875b0eda1d147eb830509dd06ce0ef80d500e62cb41c78b63031707647c940d59e86062c06a807303b206cc53f830b0a5210c44e0852f150906ce1c98072831701cc1c98a7081ab01cc79c838f00e5015e02b80d500e6062c3b38feb14e2327c1c481d91f262cb20c5c05700e603541c48b2d0316113c5cc8449174213742b081b315ea41545d241b38c2615c417683c105fa088c2f8418b97420e245968efb227204c43af8c9e80af070c06a8073072629fc3098bc103162eb445584df089a07048258057036628120e0c75b0c922bec7f283891675062e26f921507121d6c4558b3b0c92062a06ac07301aa2f240e081f3871e2de20e0c39314fe17a41c48b3b2492070206ac1c3175201cc1c98a7109fe077c59680250bd215c40ec82d3067e03547ab81ed02622e642bb904f115d077e1c48072838713747cb4073957e2b1426e8f97157e2b1426e841500e61d1c2744073958a1054226876d0e6a3f5c2348ff7046e032422381df00e609b437a81c283bf2b1420a87351fee113423480c90eda3f5c0ef856123de185424684c30e7e216c0f987411df644e413b909a83e7137467b41df8ea22b120e1c1df04da07ca04ac45105f9017e29a8094803b3a8c0e182f7003a4914589401d9d46183c4ec81c305ee08c47cf85290d06119426e879f0eb600748d3866b1ee23f6c3418657041a183c7cf85510a8a3a8c524833100be22cc82f82dd05e202a42aa915f0655017e3358f711fb61a0c32b820d0c1e3e7c2a886970062196c2c282a100be073c195401d9d46183c4ec8fdb0cd6070c7cf85450d06119400e869b0f11) (ReplayFast.packedGroup 6 0x1b2002c02b0aaa011c002406d8406027a01ec1cf0aaa07447b1835902b500ae0158249039d00ae03a802b0aaa074403c807503a204840eb8489041e073c2ae867f008e00ac2aa855b068e0d943438f6304ca025c018803d02aa02dc80780a10d9202d403640b79ec6043c16e8265012e0d941ca918b00da0a3c212862f0446027c0c784dd0ed202940a780c301a63eb45e7406d8c5e431c075806c807b07442ae862f0aaa156c3b4814f04e600f203cc15b07a500ae015807586b2073a015c0470aba479c070878f0cfe19e42aa855b0aba07440eb80af041e1224130814d1e0e068401580750c223de403c8423016d038633f86790ab615740eb820f091206847bc80e102aa1e4c3c440e18f1e114c03c842300cd037e003805a81a70444334870f09f50076070801c819b001c1c58a62813f0044048401d81be034c20240118412004488580e30023082400e809f0022054433f80cc82a318bc11e80450aa604d41ac9061015e0f4c6f583ef1c4d0076104801d0b6a027c008867f039e033200ec09b03aa027c008823d041218bc26a80450aba01bc00e80cd0cf219f40e584c0826b0bcc6f083ef1c45042602591e480e301c44fe869f13f61a84008809f838a0b240f283fe80e33a8c031c00700210166097834f1e2500e60318d9a803b0b3c0e480cc800f001c7b1801d000e0e3c1c883d50d4a1a8401c805900e200945624059822605dc077911904f22ea40988bd704461a2c8a49147082a1d6c0f6874522ce3a3a01cca2b01de2a4a00ec077000f042401c809f003a016432c838507aa01543508127032e2ccc5a080071165042604f801d070a0f540be8054817f0e54057854303a2067a01cc09f003a01641c280bf02121a847f48b4d026a48bc29181a700722ccc22586bc826b1964093c5ff0cda16b41028680821300741c286a1167502fe00e838507aa015204fc01d07220e143508a52803b0e1404f801d034d027e0a880590bde027c05f81350306049c29386830cb219ac7cf831702da05bc2ab810903c5060e05f85491f3d05463528391070a29440a8809b034d05461c2801c80b30164352843e80b30f5402c83d500821e22039c18302a201ca0d7c66d042a1a020d3c1a71656071c56c81af165a3dbc35c41c7835e2cb434f81c71656180c18e8241161e0b2426482470c5d071e11588b3035e2cb459085fd038e2a7434f86a116562c3c0ec81bd0c0a090c369917d13ae0e540e982d1164d090e3d287770f220e4c2cf906f1489071e0d78b2d0d422c3c0d78b2d165e071a115c1af165a069c59586a104562c3a120c1af0d422cb20e3c69f165506be7518b0f034e2cac1c880411489069e0d38ea308e5069e3528b0e82073b8c081419f8d0a45b40a0863d0c8a0ddc0dd4197971205dc1c28b4682ef067c56680ef031d057e3378605038d04e66d4842d1b4100360eb815f0076003431e864b0ca619140e5820f01ca168a006c55b0aaa054c28c81d103b215740cb800d1f4a06bc6e48cf91c62069c734406d83060242006c5550aba156c0a981d903a2065c036800d1f3205dc7cf400da24e024409c83e1001a060c14c8590832f082400940dd81ba006a00bc197002d02b605683850949070e1dc90cb03d506360e189ca80ab063402a423f85ca3f9c893916a841b0bbc10641778baa171c3418176823705b40b880a9023508ee4e58393138106960d28a12844b08ec52082250d3e28fa112c23b14821a84517823f09aa006c112423f847629043508a2f07ee04541408a31146e170c51a859f1f2908ee11d8a2f047e3ac451c423f804228fc11d8a2f0c0239fc4da81d900060a445198f63145a04cc282875d0eee28dc1de8f230b8228f211dcf63070a28b2116c2450b4502be057823b04fa2b8c1cc8aee843f0e7c5a382bb171107a6337868503d1085e02b8b8e8423181425941e780d2135a0e0ccf11c6d06de10890490b4506ce2968426832705cc29d853504810646220900e831f063c0a2c69f0289063e3198bd4831b1a7c2cd40078cca001a0bdc2ab014905861d3805d82660b8200cc05d02c2006468e4151831a064468441399b82364c71f411b81e6093a05ac6110169045608d8b07022a2c247518aeb070a3d8c56e411b8d3e008458441158d422bac16481c51f0e2b740f2838b1f9e0a4a077c06f01de11dc173837d0c5e196434392350c0a44a433b867f045e0a34189924d02961dea07ac2cb027103be1738065042d01be037804481cb094436a406f85ce0354037913b0c0a0984153817b021d0356121823f062501be0a88065849a13c2009c1390c5d004603289df13c600444f484150026271c1c989b901aa095c30285e903aa15d4224822c802701944ef89e3002227a420a801313c2112c06a89e50aea01bc4f78537066203948cf854e81cb01944ef89e3002227a420a823d08463962037c06513be278c00889e9082a01ba06ac06513be278c00889e9082a0244037c0d51f49004e4718091099208244f189e509b600444f4806513be18bc2cf8f968023004c03780d90022279c34280650662095c196860f012103663028209219101be0098011233e279a009c06f0026004401989e6802727bc00889e7075627944f08537002501be00880a713cd004603780110d0601943078257065a3d8c2be406f80223d8c19840118022))) (q (q (ReplayFast.packedGroup 6 0x28c1c489ca814701b4031408586aa0da412f834b224e021422240318c26028a00ec01d006103d607a803082bf057c0184025804a00c20d8c2c9006100460088030824f049c01840ef81de00c20d2c613034906460c880308083010401841a183ca00c2037c06f0061067e8fc80308027004c0184199837e00c206cc0d90061065e7b78030832707f4018418f8b8600c20c5c247006100a60148030827704ec018409b813600c20c1c6cf006105f61088030801f003c018417b888200c20bbc405006105be23b803082d3470c018407b8c2601ea017c02f0061059e186803082cb3ca40184161a39a00c20adc209006105567f4803082a3184c0f9414fa46a00c20a6ca0d0061052e1138030827f1894018413782fa00c2097c219006100de01b8030825741bc0184129a42600c2092d1fb0061048e10e803080130024018410385ae00c207bc755006103c6830803081c318e401840d38bbe00c2066cf69006103267b28030808b011401840c783aa00c2062c5b10061030e2d68030816f188401840b38c0a00c2052c603006102863008030813f17a401840978b6a00c2048c2d5006101d6160803080e31324018406989aa00c202fc6130be1014e3178030809b01dc0194047a37a3d2a01ec13f0296184c7b18a13140a137409880911fca076403689d30006272c0ef82df22c6195c0b8803d00e222bc3ad8e910476286c0788042807b0764025836100d619fc33c81dd0ed100c60238173007a0284018807500a605ea018cf630062013202ac3e900a9005e0cc8016802b01a400a405d8d12064a026c04d1791015609780c880a700c402f804d80aa0134023803d00623f9459c8053074e2b0c02e8bbe809b011c0b980a5007a00c404b8b39009a2efa04bc09700622b0c04f839314f9027e0c58054812f01b402a40858bd607fc081407580622ce2023c0470062021404b404780ea011c01891e114f901d603a80978062280c9018bc880eb1a8403a803116ed01d60188a0324960e2c59c403d807a01d478d80311ec6088a01ec0e10079011e0188a02807b025c0188a03013e025c03a803d063a00c40508111016614fc5e480470a7607640018daa816700f405081110cd2027c18e809709a600f40188b3917922eac1718edd0f461c34197838b068e29f40ec8fce814300c45df409f8062088a04bc09700ea00c45bb86a1205a2f2204bc0a100e900f601e80758062031a01ec03d00622be402a803100bf3f6c5e440558062021201ec03d019a0292029c1d9016500f6018807515f100c604b8173018602dc018812b00aa027c052803d00a618ca01ec097018602dc0b9809f014a0154330803100be0314036803c818b025c0b9809f014a01540618031025602dc0298f271595017e06180b7012e05cc04f80a500be00c41c48b450726062c544409f819a00c406180b70c66030c062831d016e015404b81730d422ae40b0809e818b015404b80c3006204ac05b806d0c66198426d81731fde0414893838109d63afc2dd8741072a188a02ac097018602dc0b986a116fe01540528fe502462cfa02ac097018602dc0188bcb0d422dfc02f80d2806301dc0618031018a033402a40c580620314066c1d91d3503160668097006205cc01980a38d0a07a41c680c5046a03dc051412386ae07647e7838b150500c6061809702e6134c05280b70a4600c41e986a116fe043608881211b3500c6061809702e6134c0868b3f09b6053c0ec80b7014a198c01887a30e9e01b45538f0f02d222cc7668b4a806305cc0528edd07662cc445991eb006201aa086c09702e6029403681d9018602dc086870b08f20b8c3318111065e0d1c025410d812e05cc052806d03b2148c06180b70cc611e408681230e3205aa086c2e309b6044461d878c81c707640e5816a8187030c070c78f014e0ef40038b868187001c7b180c316fe2cfc1c480d380da2b1a061c09702e6030c2df8fdc81873d8c003878f077a2c7205bc007172a01b456a838916a602dc1d68393152502de04b80b715aa0e245a981d9018605cc1c98a930bda06c205bc0b71e36034a05bc0b701a7001c5ca40c586aa08fa05bc06d177102d62a98fa281670d44025409f87d62c72025c04b07fd025e04b806303a2027c0598007172a02d40b28547170e2dfc29680030cde157c03584c506b207345b083ed1f5502d65bf8b6d172a02cc26d86610a6e02dc5c39001016a46dc02a875b072a1d3c27e8136816f02cc0e885230a8605048b2855f03ce036a059c1d101661a14291854302ca05048b2916d0c7a19140b3855e8167063c0038b9515da198c05980b504362db205ac4dd236e0e54740919b14c60e4c55c40b3800e2bb45ca8663031e137458e823105c60e2c8db8a6316da44345b081b316fd027e9018062812f027c9258096814301b41dd9194812f01b48f08096813f027c03b8a1109ba3d8c50e836503b23f9403680a51392198c16f814f09f207bc1c99237137e0e547d0409f93b601b41c489c8812f12f41c4838b145101e6172866f071a0d5426c810d068101d633783b506ae0314047406d86ba042202bc0b309962282024c55f08ae076a012c19700ae00945e340478246104c59e403d95862b2c553920b139100ae09481251ac900160ec8005007a00ac2aa855b03ae07440e7834902aa01242ca83d3015e) (ReplayFast.packedGroup 6 0x1a1c005801d017a04741bf80fb0b9e034a00ec011047a05d2004c37b0052002c0388009003a0262010c0a5201e3db40bb401d801600a400480ef0062026c11e81db0d0e403c00e814706e6455401b818300a619dc07c401d8022108419540098aaa00140068369001600a4052855d005e00c434380f10012007401980c901da034411e8025004206b2014c37b001600a4066823d005602f47f88378805703ac2a780110072164406b8081008d00a61bd80310016026c014823d0a9e03ac01a8dab007a00ac07780488057073c002800d045238fc6b4802b07c203a201ec00b047a004407f807303ae157414c8012806b0f04090403186f6002c03a402180ba0042005c6a500423d8c018800b00a20512010c69f0042016c0058035016a006201ac021028a00c601880350d3e008458f40359ec61a7c005811314ca00d41c98aba806b002c7b1869f0226018c27f8057006a00f2031c69f00163d8c262852700da157c006800506d2018a036c00b0a8e443434f852900da00f67b18b810016004401e8fd315de04c4145908080db3d8c0058063812a085a021c39314ad00c6010869f001600c41b2809d01f900c61b2869f00b5002e010869f16f200c4019869f028a13740318aef00da002c16e807905ce098c10b810700862e4c0e785631e1e199c001875b0d6a45243a0908680f3002c0318031028a1a7c0198b1f01fa0bac03c8b8f0ea240a47e18529002204c40e8811f0232015a03cc69f00620514031806d00160b7407e864d15de137401980430a222e4c207913d1d221ccc270917f04b9002e036869f00c62bbc0188145006601e434f8b1f05c623d44788083026204cc00881d1000605ac5c0800b020a19a40d18389081e10541318511171d020e26e844d1f86141c5c780fd09621d6a03cc06d0d3e018c5778031028a1374019844d1f7604c47e18507171e1d6c021827917263c3c131406d8d3e016c532839304c60b9c087806d02ae000a036c0330062051434f8a6500c6016c26e844d0726098c01a82e7021e04c4283875d0e6a01e43ad87450022048403680cf22f2181a03cc61d04ea11b2036caef1b1e04445c040638d3e38ec58f92430062051426e869f0066018c299835505ca167c7d48f97171d018e34f8e3b01f900c634f801f0022148c0538b81009a018402d803115de02fc1e9810c807b149c3438083088a018c042403582e600f48cd400b8ace1594629800b18d100ce003803500f23a8c019808700da2afa043c389034d01e603c803300422d8a03cc03300522d8a01ac033011a3d8c5b14033806600d4043869f01de01e201ac0350d3e00cc03ac0750d0e040c1a18e3b04b6027c097819e810f023401940798d422aac1c98a54806b0dec019c079006a1a7c0cb86a10a5200640198b5a80f300d40d3808700220e9c03c81330d421a7c047815f0716140c5ae8a550ece03da03cc1a7010e00441d380350d3e1a840478b5b01c2031c00a81bd16be2d54330917d0856105c3d182130e9e01e4020408f8d3e065c01a4087806a007c04386a101822d6a043c035010e1a7c09d4087806a021c35080c116a9021e01a80870d3e0382043c035079603040de869f0d4202cc1688b5e806b1a7c01a81a7010e01ec2334087806a1aca03dc1d903423f3a03bc071014a021c0c7403580da01ec03b806d034e0e9417186630cb200d435081bd0716136c52a812702aa081c5af878d0bf21e8434785290a5a00645ad407b8d422b9203bc06d00f5012e0af8444806714b40de40238cfa19e40ee81da803f150c00c401b8aaa0066044801b03a2039c011811d01ce01dc00d81d900660ba400a81d1003e46f4008852308be00140f0815d0626054c0ff84630031006e073801f0a460054025801b015602e200dc01b0096148c0a4801080d702241e9404b81ce006c342814122da06ec0dc863d0c8a0a8403581cb223e012a035c1410a4605aa00dc6850036023c0a0916d0c7a194c32283770796036c11081f48037039c011811c802b028c26284cb1d0a06042919181014201ac00d80150152194c8b184c104b208340f581c30459006e05184c500e23a14322853f003502a60fb81fb03f206da051d1eb01430eac8c08e8503b2054c32980051d6e00ca044c021005100de0618037093a014a043c0f5031500a69018f6300521554078402981e21544014816b005203c42a2855122be03c43c781b50052154419580108083001c1c48000805300a43c780f10d2215440a680a10d06010404d817104a6181c33d80a2805303c42a9814d0e4e1e3c348855101421a0c0ac80f3016206ac043810b0152046c32c82330d0200a405b817c802f005c04440e3822a105457240c98186032414a805281a322fc254814b217d02f6176812080af050c0c4401780ae005c68081851afd006605e8018819f01940a84089811215ca04fc09f033205ea044c2a9086900e601c80891a9e06546d540a38252014c0b0845680bf0f4c19c819e80af005c0c3819b19f9006e0678057003607648f1806b039a3f3c02f40638bd606a4068404b83a205042a191650372403c291816c807b00f400886a50d3e0eec1e3805a807b480c008c0631d46018c008869f007a0694036852300c2063201ec0110d3e028c0ef865703662774343806303b200f4001804b0cf2038a0d9c0110d3e)) (q (ReplayFast.packedGroup 5 0x62004c559000708f4002800100120ba4024800b000605bc0b48053006619fc04b814f0846073c0e0820b086e0c6c11c805500b209c2004c00b000a05bc0b4805300020394063867f029e073c1a58313041608bc04c823d004e139c289816c800b002c0008005001a013c004400d800200141728049001a019409e400d80160034049801300160004006804900fa403c00282e5008a03540cf400d801601248078005000206740b780ef001a003c023804a801f002c024819d02de403c0b2400d801601240ce816f201e05941e5800580160124002807f001a11d48aa8166801b002c00285dd02450016005800101de001400580c7020600f2002c00d000a00dc00f8034800b002c06380050022007c08180ac800b002c024817300d604840028071002a064400782370aa2366a002c1732032001400d81630055003600580c70116003400b81030885005e005838b009200cc226808b0002005c57382250a5a008c0aa875d01c6451200bc00b09fe012401982e30cc60e9421385290cea01c409b8020801b002c0248033089a2c54589852d00461d7439a80d90b5e11ba004c04502f50006001804d00120002002c1790aa2005a001c0050212002c001812b047a0be400687888007002c04b80450016000c11e81b10cfe0be4062807b20921b6c061802d003a10ec04b8197018e026c0ec83d50076108c33d867703960ddc05d812d0e5e040401f80cb1e81000e17c80030016025c0e780c7013619fc11e803b0cf619dc0e581350122181a011c4df0a01000e00580c5001600a4011801d0b3e0be4824867f0136025c0618003039e00cc21d802f0062197c2258393100e296c215853703e238e46fc8e0f096e12ec36b403180520074021402f87262982014c031003a0be40148041162100a6014800b0b3e0be4061804d07122c5c08b88b280530be42cb402385f200bc01883930051007617c80230016005406380970006073c00e80090cf619dc0e582528047002c0114003839e000a024c00b013500ae044802a808f022402f403d8112037a01cc08900b500de044821e806b0224057402f811203f2014c08914c9002e0058025800a0422011c19700ed00760e88124800b08f400e80050cfe008c02986790cfa031c022806901360d7c0e5812b0981008e0ad801d847a002c002835d003a03740ed401d803a19fc3b4401d80160d740028022801b0184004c37b0022002c00480cd005200c400e80050aba00341b4809b047a04fc2aa802500660084211805d035900761bd8011001200a4005801d1fe2026c11e8071027e00cc0bc8423032204e418d817f00cd00761bd80090052) (ReplayFast.packedGroup 2 0x1280070016056c00580050002000c004828504020112004c00b00120004001806f00e2001402480330072110c00680ad0cea1e7c3ad8745001e15740b8400f80160004034820f00e212d402480330cb20414919803b035e064c356400d8aa6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24260 : (runProg 6 (evenMask 217) (s24260,get4 s24260 0) p24260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h62 h64 h78 h87 h108 h112 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u112 (R u108 Z2274 108) 112) 124)
  have u106 := (R u124 (R u112 (R u108 Z2280 108) 112) 124)
  have u100 := (R u124 (R u112 (R u108 Z2285 108) 112) 124)
  have u76 := (R u124 (R u112 (R u108 Z2287 108) 112) 124)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u58 := (R u64 (R u62 (R u30 Z3171 30) 62) 64)
  have u54 := (R u64 (R u62 (R u30 Z3173 30) 62) 64)
  have u46 := (R u64 (R u62 (R u30 Z3174 30) 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24260 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4136,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z901,(R Z5013 u106 106),Z901,Z901⟩,⟨(R u1 Z1663 1),Z6058,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2834 117),Z7477,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4353,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1115,(R Z5159 u107 107),Z1115,Z1115⟩,⟨Z1974,(R Z6386 u46 46),Z1974,Z1974⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z4477 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1300 30),Z5484,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6908,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3531⟩,⟨⟨Z712,Z4630,Z712,Z712⟩,⟨(R u30 Z1501 30),(R Z5624 u107 107),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2608,Z7194,Z2608,Z2608⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4166,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z954 87),Z5075,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1763 u106 106),Z6146,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2898,Z7637,Z2898,Z2898⟩⟩,⟨⟨Z277,(R Z4384 u106 106),Z277,Z277⟩,⟨(R u87 Z1172 87),Z5332,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2011,Z6470,Z2011,Z2011⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4517 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1347,Z5521,Z1347,Z1347⟩,⟨(R u112 Z2376 112),Z6937,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3611⟩,⟨⟨Z733,Z4692,Z733,Z733⟩,⟨Z1563,(R Z5671 u106 106),Z1563,Z1563⟩,⟨Z2667,(R Z7268 u46 46),Z2667,Z2667⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4264,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),Z5101,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),Z6222,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2935 121),(R Z7772 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4420,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u87 Z1212 87),(R Z5374 u106 106),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2052 u48 48),Z6618,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3378⟩,⟨⟨(R u78 Z629 78),Z4552,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1391,(R Z5558 u107 107),Z1391,Z1391⟩,⟨(R u112 Z2430 112),(R Z7005 u46 46),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3707⟩,⟨⟨Z757,Z4920,Z757,Z757⟩,⟨(R u87 Z1590 87),(R (R Z5760 u106 106) u107 107),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u53 Z2732 53),(R Z7349 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z4050⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4297,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5122,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1917 117),Z6308,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z3011 57),Z7821,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4445,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),Z5427,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),(R Z6727 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3441⟩,⟨⟨(R u78 Z691 78),(R Z4592 u107 107),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u124 Z1438 124),Z5594,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7087,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3741⟩,⟨⟨(R u1 Z823 1),Z4980,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u64 (R u30 Z1619 30) 64),Z5970,(R u64 (R u30 Z1619 30) 64),(R u64 (R u30 Z1619 30) 64)⟩,⟨(R u117 Z2751 117),(R Z7440 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4140,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,(R Z5023 u107 107),Z911,Z911⟩,⟨(R u65 Z1698 65),(R Z6086 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2844 117),(R Z7518 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z225,Z4365,Z225,Z225⟩,⟨Z1125,Z5168,Z1125,Z1125⟩,⟨Z1982,Z6406,Z1982,Z1982⟩,Z3211⟩,⟨⟨(R u78 Z472 78),Z4482,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1317,Z5498,Z1317,Z1317⟩,⟨(R Z2321 u61 61),(R Z6913 u46 46),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3550⟩,⟨⟨Z716,Z4636,Z716,Z716⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5631,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2613,Z7199,Z2613,Z2613⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4173,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,Z5084,Z970,Z970⟩,⟨Z1776,Z6170,Z1776,Z1776⟩,⟨(R Z2907 u128 128),(R Z7663 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z303,Z4390,Z303,Z303⟩,⟨(R u87 Z1179 87),Z5339,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2024,Z6498,Z2024,Z2024⟩,Z3319⟩,⟨⟨(R u4 Z554 4),Z4522,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1355,Z5527,Z1355,Z1355⟩,⟨Z2401,(R Z6942 u46 46),Z2401,Z2401⟩,Z3644⟩,⟨⟨Z744,Z4706,Z744,Z744⟩,⟨Z1572,Z5704,Z1572,Z1572⟩,⟨Z2693,(R Z7279 u46 46),Z2693,Z2693⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4270,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5106 u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z6242,Z1871,Z1871⟩,⟨(R u121 Z2939 121),Z7784,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4425,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1217 87),(R Z5389 u107 107),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u112 Z2064 112),Z6642,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3385⟩,⟨⟨(R u78 Z634 78),(R Z4557 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1415,Z5572,Z1415,Z1415⟩,⟨(R u112 Z2437 112),(R Z7018 u46 46),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3713⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4948,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u87 Z1594 87),(R Z5785 u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u117 Z2738 117),(R Z7392 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z4068⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4310,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1076,(R Z5128 u106 106),Z1076,Z1076⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6333 u46 46),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3015 57),(R Z7837 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4450,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5435,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6790,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3471⟩,⟨⟨(R u78 Z700 78),(R Z4602 u107 107),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u30 Z1450 30),Z5602,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7167 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3776⟩,⟨⟨(R u65 Z851 65),Z4985,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1623,Z5998,Z1623,Z1623⟩,⟨(R u117 Z2783 117),Z7455,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4146,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z5032,Z916,Z916⟩,⟨Z1723,Z6110,Z1723,Z1723⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7553 u46 46),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z251,Z4370,Z251,Z251⟩,⟨(R u87 Z1157 87),Z5186,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1995,Z6426,Z1995,Z1995⟩,Z3256⟩,⟨⟨Z512,Z4498,Z512,Z512⟩,⟨(R Z1335 u94 94),Z5510,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2332,Z6920,Z2332,Z2332⟩,Z3581⟩,⟨⟨Z720,Z4673,Z720,Z720⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5643,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2639,Z7242,Z2639,Z2639⟩,Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4186,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),Z5090,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z6186,Z1789,Z1789⟩,⟨(R Z2911 u128 128),(R Z7682 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u87 Z315 87),Z4400,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R Z1203 u23 23),(R Z5343 u107 107),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2028,Z6526,Z2028,Z2028⟩,Z3337⟩,⟨⟨Z599,Z4533,Z599,Z599⟩,⟨Z1372,Z5538,Z1372,Z1372⟩,⟨Z2415,Z6965,Z2415,Z2415⟩,Z3671⟩,⟨⟨Z748,Z4720,Z748,Z748⟩,⟨Z1582,(R Z5719 u107 107),Z1582,Z1582⟩,⟨(R u124 Z2703 124),Z7298,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3922⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4278 u107 107),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1016 68),Z5111,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),Z6270,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2943 121),Z7800,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4430 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1222,Z5407,Z1222,Z1222⟩,⟨(R u112 Z2071 112),Z6666,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3417⟩,⟨⟨Z651,(R Z4569 u106 106),Z651,Z651⟩,⟨Z1421,Z5580,Z1421,Z1421⟩,⟨(R u112 (R u108 Z2481 108) 112),Z7038,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,Z3721⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z4962,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u87 Z1599 87),(R Z5813 u107 107),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u117 Z2742 117),(R Z7407 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4318,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u30 Z1087 30),Z5137,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6342,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z415 65),Z4465,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5444 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6835 u46 46),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3488⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4608 u107 107),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1473 u61 61),(R (R Z5608 u106 106) u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2560,Z7180,Z2560,Z2560⟩,Z3784⟩,⟨⟨Z882,Z4991,Z882,Z882⟩,⟨Z1637,(R Z6014 u46 46),Z1637,Z1637⟩,⟨(R Z2805 u126 126),Z7462,(R Z2805 u126 126),(R Z2805 u126 126)⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4154 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u23 23),Z5047,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1744,Z6126,Z1744,Z1744⟩,⟨(R u64 Z2877 64),(R Z7614 u46 46),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z268 78),Z4377,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1163 87),Z5326,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2005,Z6450,Z2005,Z2005⟩,(R Z3260 u128 128)⟩,⟨⟨Z531,Z4512,Z531,Z531⟩,⟨(R Z1339 u94 94),Z5515,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2344,Z6926,Z2344,Z2344⟩,Z3591⟩,⟨⟨Z724,Z4678,Z724,Z724⟩,⟨Z1556,Z5662,Z1556,Z1556⟩,⟨Z2662,Z7259,Z2662,Z2662⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4258,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),Z5094,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6210,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2931 121),(R Z7714 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z329,Z4406,Z329,Z329⟩,⟨Z1208,Z5348,Z1208,Z1208⟩,⟨Z2033,Z6594,Z2033,Z2033⟩,Z3355⟩,⟨⟨(R Z621 u14 14),Z4538,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1384,(R Z5547 u106 106),Z1384,Z1384⟩,⟨Z2419,(R Z6978 u46 46),Z2419,Z2419⟩,Z3683⟩,⟨⟨Z753,Z4908,Z753,Z753⟩,⟨Z1586,Z5731,Z1586,Z1586⟩,⟨(R u53 Z2726 53),(R Z7303 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3950⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4290,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R Z5117 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),Z6294,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7812 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4436 u107 107),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1228,Z5419,Z1228,Z1228⟩,⟨Z2083,(R Z6694 u46 46),Z2083,Z2083⟩,Z3425⟩,⟨⟨(R u78 Z683 78),(R Z4585 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u124 Z1429 124),(R Z5589 u107 107),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z7071,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3735⟩,⟨⟨(R u112 (R u78 Z800 78) 112),Z4974,(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨(R u64 Z1615 64),Z5954,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u117 Z2747 117),Z7428,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4081 u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4328,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1099 u54 54),Z5142,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1965,Z6370,Z1965,Z1965⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R u65 Z424 65),Z4469,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R Z5469 u106 106),Z1288,Z1288⟩,⟨(R Z2212 u44 44),(R Z6878 u46 46),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3495⟩,⟨⟨Z708,Z4625,Z708,Z708⟩,⟨(R Z1496 u94 94),(R Z5616 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7185,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3791⟩,⟨⟨Z892,Z5004,Z892,Z892⟩,⟨(R (R Z1655 u94 94) u128 128),Z6038,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u53 Z2817 53),(R Z7470 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4137,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z903,(R Z5017 u106 106),Z903,Z903⟩,⟨(R u65 Z1689 65),Z6070,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2835 117),(R Z7483 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4354,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1118,(R Z5161 u107 107),Z1118,Z1118⟩,⟨Z1975,Z6390,Z1975,Z1975⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z436,(R Z4478 u107 107),Z436,Z436⟩,⟨Z1302,Z5487,Z1302,Z1302⟩,⟨(R (R Z2318 u46 46) u61 61),Z6909,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3546⟩,⟨⟨Z713,Z4632,Z713,Z713⟩,⟨(R u30 Z1502 30),Z5626,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2609,Z7195,Z2609,Z2609⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4168,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z956 87),Z5076,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z6154 u46 46),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2901,(R Z7639 u46 46),Z2901,Z2901⟩⟩,⟨⟨Z281,(R Z4386 u107 107),Z281,Z281⟩,⟨(R u87 Z1176 87),Z5334,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2012,(R Z6478 u46 46),Z2012,Z2012⟩,(R u64 Z3273 64)⟩,⟨⟨(R Z545 u107 107),(R Z4518 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1349,(R Z5522 u106 106),Z1349,Z1349⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6938,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3613⟩,⟨⟨Z737,Z4693,Z737,Z737⟩,⟨Z1565,(R Z5676 u107 107),Z1565,Z1565⟩,⟨(R Z2690 u60 60),Z7270,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4265,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z5102,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),Z6226,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2936 121),Z7774,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4421,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u87 Z1213 87),(R Z5378 u106 106),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨(R Z2055 u48 48),Z6622,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3380⟩,⟨⟨(R u78 Z631 78),(R (R Z4553 u106 106) u107 107),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1392,Z5561,Z1392,Z1392⟩,⟨(R u112 Z2431 112),Z7006,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3708⟩,⟨⟨(R Z779 u14 14),Z4937,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1591,(R Z5764 u106 106),Z1591,Z1591⟩,⟨(R u53 Z2735 53),(R Z7366 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z4052⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4298,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5123,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1919,Z6318,Z1919,Z1919⟩,⟨(R u57 Z3012 57),(R Z7827 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4446,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),Z5430,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z6760 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3467⟩,⟨⟨(R u78 Z693 78),(R Z4597 u107 107),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1441 u76 76),Z5597,(R Z1441 u76 76),(R Z1441 u76 76)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7124 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3756⟩,⟨⟨(R u65 Z840 65),(R Z4981 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u30 Z1620 30),Z5974,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u117 Z2752 117),Z7441,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4141,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z913,(R Z5025 u107 107),Z913,Z913⟩,⟨(R u65 Z1700 65),Z6090,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7531,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z228,Z4366,Z228,Z228⟩,⟨(R Z1126 u94 94),Z5171,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1984,Z6414,Z1984,Z1984⟩,(R u64 Z3216 64)⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4489,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1322,Z5499,Z1322,Z1322⟩,⟨Z2322,Z6914,Z2322,Z2322⟩,Z3574⟩,⟨⟨Z717,Z4645,Z717,Z717⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5638,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2623,Z7200,Z2623,Z2623⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4174,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),Z5087,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z6174,Z1782,Z1782⟩,⟨Z2908,Z7670,Z2908,Z2908⟩⟩,⟨⟨(R Z304 u23 23),Z4392,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u87 Z1180 87),Z5340,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2025,Z6502,Z2025,Z2025⟩,Z3323⟩,⟨⟨(R u4 Z557 4),Z4524,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1358,Z5528,Z1358,Z1358⟩,⟨Z2412,Z6943,Z2412,Z2412⟩,Z3647⟩,⟨⟨Z745,Z4708,Z745,Z745⟩,⟨(R Z1574 u23 23),(R Z5713 u106 106),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u124 Z2694 124),(R Z7287 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3887⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4272,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),Z5107,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),Z6250,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2940 121),(R Z7791 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4426,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1218 87),Z5393,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u112 Z2065 112),Z6646,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3386⟩,⟨⟨(R u78 Z635 78),(R Z4558 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1418 u60 60),Z5573,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2441,Z7019,Z2441,Z2441⟩,Z3716⟩,⟨⟨(R Z783 u48 48),Z4951,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u87 Z1596 87),(R Z5792 u107 107),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u117 Z2739 117),(R Z7393 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z4070⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),Z4312,(R (R (R u68 Z174 68) u76 76) u100 100),(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨(R u30 Z1081 30),(R Z5129 u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z1947 u54 54),(R Z6334 u46 46),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7838 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4452,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5437,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6800,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3472⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4604 u107 107),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u30 Z1452 30),Z5603,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7173,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3778⟩,⟨⟨Z859,Z4986,Z859,Z859⟩,⟨(R u64 Z1624 64),Z6000,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u117 Z2785 117),(R Z7457 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5035,Z917,Z917⟩,⟨Z1726,Z6114,Z1726,Z1726⟩,⟨Z2859,(R Z7561 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z256 78),Z4372,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u87 Z1158 87),Z5189,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1998,(R Z6434 u46 46),Z1998,Z1998⟩,Z3257⟩,⟨⟨Z514,Z4500,Z514,Z514⟩,⟨(R Z1336 u94 94),(R Z5511 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2334,Z6923,Z2334,Z2334⟩,Z3583⟩,⟨⟨Z721,Z4674,Z721,Z721⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5646,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2649,(R Z7244 u46 46),Z2649,Z2649⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4188,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z5091,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1803,Z6190,Z1803,Z1803⟩,⟨(R u57 Z2921 57),(R Z7683 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u87 Z317 87),Z4402,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R Z1205 u23 23),Z5344,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2029,Z6570,Z2029,Z2029⟩,Z3341⟩,⟨⟨Z615,Z4534,Z615,Z615⟩,⟨Z1373,Z5541,Z1373,Z1373⟩,⟨Z2416,(R Z6967 u46 46),Z2416,Z2416⟩,Z3674⟩,⟨⟨Z749,Z4905,Z749,Z749⟩,⟨Z1583,(R Z5721 u107 107),Z1583,Z1583⟩,⟨(R u124 Z2707 124),Z7299,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3930⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4280 u107 107),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1023,Z5114,Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R Z6277 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2944 121),Z7801,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4432 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1223,Z5411,Z1223,Z1223⟩,⟨Z2072,(R Z6689 u46 46),Z2072,Z2072⟩,Z3418⟩,⟨⟨(R u78 Z679 78),(R Z4573 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1422,Z5583,Z1422,Z1422⟩,⟨(R u112 (R u108 Z2485 108) 112),Z7042,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3722⟩,⟨⟨(R u112 Z794 112),Z4965,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1602,Z5823,Z1602,Z1602⟩,⟨(R u117 Z2743 117),Z7417,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z4077⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4320,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1088,(R Z5138 u106 106),Z1088,Z1088⟩,⟨Z1951,Z6350,Z1951,Z1951⟩,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z418 65),Z4466,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5450,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R Z6852 u46 46),Z2207,Z2207⟩,Z3489⟩,⟨⟨Z705,(R Z4617 u107 107),Z705,Z705⟩,⟨Z1485,(R Z5609 u106 106),Z1485,Z1485⟩,⟨Z2576,Z7181,Z2576,Z2576⟩,Z3786⟩,⟨⟨Z885,(R Z4992 u106 106),Z885,Z885⟩,⟨Z1649,Z6018,Z1649,Z1649⟩,⟨Z2806,(R Z7464 u46 46),Z2806,Z2806⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4156 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,Z5050,Z945,Z945⟩,⟨(R (R Z1760 u100 100) u106 106),Z6138,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2878,(R Z7619 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z269 78),Z4380,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u87 Z1164 87),Z5327,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2007,Z6452,Z2007,Z2007⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z540 u76 76),(R Z4513 u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1340 u94 94),Z5516,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2345,(R Z6928 u46 46),Z2345,Z2345⟩,Z3593⟩,⟨⟨Z725,Z4680,Z725,Z725⟩,⟨Z1557,(R (R Z5663 u106 106) u107 107),Z1557,Z1557⟩,⟨Z2663,(R Z7261 u46 46),Z2663,Z2663⟩,Z3875⟩⟩,⟨⟨⟨Z88,Z4260,Z88,Z88⟩,⟨(R u4 Z989 4),Z5096,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6217 u46 46),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2932 121),Z7715,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z334,Z4408,Z334,Z334⟩,⟨(R u87 Z1209 87),Z5351,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2034,Z6602,Z2034,Z2034⟩,Z3357⟩,⟨⟨(R u78 Z626 78),Z4540,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1388,(R Z5550 u106 106),Z1388,Z1388⟩,⟨Z2420,Z6986,Z2420,Z2420⟩,Z3684⟩,⟨⟨Z754,Z4909,Z754,Z754⟩,⟨(R u87 Z1587 87),Z5738,(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨(R u53 Z2728 53),Z7304,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3954⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4292,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),(R Z5118 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),Z6298,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2981 121),(R Z7813 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4437,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1234,Z5423,Z1234,Z1234⟩,⟨(R u57 Z2086 57),Z6702,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3427⟩,⟨⟨(R u78 Z685 78),(R Z4586 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1431,Z5590,Z1431,Z1431⟩,⟨(R u112 (R u108 Z2493 108) 112),Z7076,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3737⟩,⟨⟨(R u112 Z804 112),Z4975,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u64 Z1616 64),Z5958,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u117 Z2748 117),(R Z7430 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4329 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1103,(R Z5149 u106 106),Z1103,Z1103⟩,⟨Z1971,Z6372,Z1971,Z1971⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R u65 Z427 65),Z4470,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1293 30),(R Z5472 u106 106),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2214 u44 44),Z6901,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3498⟩,⟨⟨Z709,Z4626,Z709,Z709⟩,⟨(R Z1497 u94 94),(R Z5617 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2598,Z7190,Z2598,Z2598⟩,Z3794⟩,⟨⟨Z894,Z5008,Z894,Z894⟩,⟨(R (R Z1656 u94 94) u128 128),Z6042,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u53 Z2818 53),Z7471,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4138,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z905,(R Z5020 u106 106),Z905,Z905⟩,⟨(R u65 Z1692 65),Z6074,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7484 u46 46),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4355,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1123 u94 94),(R Z5164 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1976,Z6394,Z1976,Z1976⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z440,(R Z4480 u107 107),Z440,Z440⟩,⟨(R u30 Z1305 30),Z5494,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6910,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3547⟩,⟨⟨Z714,Z4633,Z714,Z714⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5627,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2610,Z7196,Z2610,Z2610⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4169,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z961 87),Z5077,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1765,Z6158,Z1765,Z1765⟩,⟨Z2904,Z7640,Z2904,Z2904⟩⟩,⟨⟨Z290,(R Z4388 u107 107),Z290,Z290⟩,⟨(R u87 Z1177 87),Z5335,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2014,Z6482,Z2014,Z2014⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u4 Z548 4),(R Z4520 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1352,(R Z5523 u107 107),Z1352,Z1352⟩,⟨(R u78 Z2383 78),Z6939,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3620⟩,⟨⟨Z742,Z4696,Z742,Z742⟩,⟨Z1566,(R Z5679 u107 107),Z1566,Z1566⟩,⟨(R Z2691 u60 60),(R Z7274 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4266,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z5103,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z6234,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2937 121),Z7779,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4422,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u87 Z1215 87),(R Z5381 u106 106),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u112 Z2058 112),Z6630,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3382⟩,⟨⟨(R u78 Z632 78),(R (R Z4554 u106 106) u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1393,Z5562,Z1393,Z1393⟩,⟨(R u112 Z2435 112),Z7009,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3710⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4938,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1592,(R Z5767 u106 106),Z1592,Z1592⟩,⟨(R (R (R u53 Z2736 53) u54 54) u61 61),Z7367,(R (R (R u53 Z2736 53) u54 54) u61 61),(R (R (R u53 Z2736 53) u54 54) u61 61)⟩,Z4058⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4300,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),Z5126,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,Z6322,Z1924,Z1924⟩,⟨(R u57 Z3013 57),(R Z7828 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z384,Z4448,Z384,Z384⟩,⟨(R u121 Z1265 121),Z5431,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z6787,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3469⟩,⟨⟨(R u78 Z696 78),(R Z4598 u107 107),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1447,(R Z5599 u107 107),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7125,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3763⟩,⟨⟨(R u65 Z843 65),(R Z4982 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 (R u30 Z1621 30) 64),Z5978,(R u64 (R u30 Z1621 30) 64),(R u64 (R u30 Z1621 30) 64)⟩,⟨(R u117 Z2780 117),Z7442,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4142,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z914,(R Z5028 u107 107),Z914,Z914⟩,⟨(R u65 Z1703 65),Z6094,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2846 117),(R Z7542 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4368,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1127 u94 94),Z5179,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1985,Z6418,Z1985,Z1985⟩,(R u64 Z3221 64)⟩,⟨⟨Z493,Z4493,Z493,Z493⟩,⟨Z1328,Z5505,Z1328,Z1328⟩,⟨Z2323,Z6915,Z2323,Z2323⟩,Z3575⟩,⟨⟨Z718,Z4646,Z718,Z718⟩,⟨(R u30 Z1511 30),Z5639,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2634,(R Z7211 u46 46),Z2634,Z2634⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4176,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),Z5088,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,Z6178,Z1787,Z1787⟩,⟨(R Z2909 u128 128),(R Z7674 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z306 u23 23),Z4397,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u87 Z1181 87),Z5341,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2026,Z6506,Z2026,Z2026⟩,Z3325⟩,⟨⟨(R u4 Z560 4),Z4530,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1361,Z5531,Z1361,Z1361⟩,⟨Z2413,Z6944,Z2413,Z2413⟩,Z3649⟩,⟨⟨Z746,Z4717,Z746,Z746⟩,⟨Z1580,(R Z5716 u106 106),Z1580,Z1580⟩,⟨(R u124 Z2697 124),(R Z7288 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3902⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4273 u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),Z5109,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),Z6262,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2941 121),Z7797,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4428,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1219,Z5396,Z1219,Z1219⟩,⟨Z2066,(R Z6658 u46 46),Z2066,Z2066⟩,Z3412⟩,⟨⟨Z637,(R Z4560 u106 106),Z637,Z637⟩,⟨(R Z1419 u60 60),Z5576,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2442,(R Z7023 u46 46),Z2442,Z2442⟩,Z3718⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z4952,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u87 Z1597 87),(R Z5795 u107 107),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u117 Z2740 117),Z7400,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z4072⟩⟩,⟨⟨⟨Z175,Z4316,Z175,Z175⟩,⟨Z1082,Z5130,Z1082,Z1082⟩,⟨(R (R Z1948 u46 46) u54 54),Z6337,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7840,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4454,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5439,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6825 u46 46),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3473⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4605 u107 107),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u30 Z1455 30),Z5604,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7176,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3780⟩,⟨⟨Z864,Z4987,Z864,Z864⟩,⟨(R u64 Z1625 64),Z6002,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u117 Z2786 117),Z7458,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4149 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u23 23),Z5042,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1729,Z6118,Z1729,Z1729⟩,⟨Z2865,(R Z7562 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u78 Z262 78),Z4374,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1160 87),Z5314,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2001,Z6438,Z2001,Z2001⟩,(R Z3258 u128 128)⟩,⟨⟨Z515,Z4509,Z515,Z515⟩,⟨(R Z1337 u94 94),(R Z5512 u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2336,Z6924,Z2336,Z2336⟩,Z3585⟩,⟨⟨Z722,Z4676,Z722,Z722⟩,⟨Z1553,Z5649,Z1553,Z1553⟩,⟨Z2660,Z7246,Z2660,Z2660⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4254,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z5092 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6202,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7685,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u87 Z323 87),Z4404,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R Z1206 u23 23),Z5346,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2030,Z6578,Z2030,Z2030⟩,Z3352⟩,⟨⟨Z618,Z4536,Z618,Z618⟩,⟨Z1375,(R Z5543 u106 106),Z1375,Z1375⟩,⟨Z2417,Z6969,Z2417,Z2417⟩,Z3675⟩,⟨⟨Z750,Z4906,Z750,Z750⟩,⟨(R u87 Z1584 87),(R Z5724 u107 107),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u124 Z2710 124),Z7300,(R u124 Z2710 124),(R u124 Z2710 124)⟩,(R Z3934 u106 106)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4281,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u53 Z1032 53),Z5115,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1905 117),Z6282,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2945 121),(R Z7804 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4433 u107 107),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1224,Z5414,Z1224,Z1224⟩,⟨(R u112 Z2076 112),(R Z6690 u46 46),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3422⟩,⟨⟨(R u78 Z680 78),(R Z4574 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u124 Z1424 124),Z5587,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z7049 u46 46),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3724⟩,⟨⟨(R u78 Z798 78),Z4966,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1606,Z5834,Z1606,Z1606⟩,⟨(R u117 Z2744 117),Z7421,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4321,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u30 Z1090 30),(R Z5139 u107 107),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1954,Z6358,Z1954,Z1954⟩,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z421 65),Z4467,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z5453,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2209,(R Z6865 u46 46),Z2209,Z2209⟩,Z3491⟩,⟨⟨Z706,(R Z4618 u107 107),Z706,Z706⟩,⟨Z1487,(R Z5612 u106 106),Z1487,Z1487⟩,⟨(R (R Z2581 u54 54) u58 58),Z7182,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3787⟩,⟨⟨Z888,Z4998,Z888,Z888⟩,⟨(R Z1653 u94 94),Z6022,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u53 Z2807 53),Z7466,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4157,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z947,Z5053,Z947,Z947⟩,⟨(R Z1761 u100 100),Z6140,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u64 Z2879 64),(R Z7627 u46 46),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z270,(R Z4381 u106 106),Z270,Z270⟩,⟨(R u87 Z1165 87),Z5328,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2008,Z6462,Z2008,Z2008⟩,Z3263⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4514 u106 106),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1341,Z5517,Z1341,Z1341⟩,⟨Z2346,Z6929,Z2346,Z2346⟩,Z3595⟩,⟨⟨Z728,Z4689,Z728,Z728⟩,⟨Z1559,(R Z5667 u106 106),Z1559,Z1559⟩,⟨Z2665,Z7262,Z2665,Z2665⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4261,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),Z5097,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R Z6218 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2933 121),(R Z7719 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4417,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u87 Z1210 87),(R Z5354 u107 107),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2040,Z6606,Z2040,Z2040⟩,Z3373⟩,⟨⟨(R u78 Z627 78),Z4549,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1389,(R Z5554 u107 107),Z1389,Z1389⟩,⟨Z2421,Z7002,Z2421,Z2421⟩,Z3686⟩,⟨⟨Z755,Z4915,Z755,Z755⟩,⟨(R u87 Z1588 87),(R (R Z5753 u106 106) u107 107),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R u53 Z2729 53),Z7305,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3958⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4293,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),Z5119,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),Z6302,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2999,(R Z7819 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z373 68),Z4438,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,Z5425,Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6716,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3428⟩,⟨⟨(R u78 Z687 78),(R Z4588 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u124 Z1433 124),Z5592,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z7078 u46 46),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3738⟩,⟨⟨(R u1 Z814 1),Z4978,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u30 Z1617 30),Z5962,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R u117 Z2749 117),Z7431,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4345,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1105,(R Z5153 u106 106),Z1105,Z1105⟩,⟨Z1972,Z6374,Z1972,Z1972⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R u65 Z428 65),Z4472,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1294 30),(R Z5476 u107 107),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2215,Z6902,Z2215,Z2215⟩,Z3500⟩,⟨⟨Z710,Z4628,Z710,Z710⟩,⟨(R Z1498 u94 94),(R Z5619 u107 107),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2599,Z7191,Z2599,Z2599⟩,Z3795⟩,⟨⟨Z895,Z5011,Z895,Z895⟩,⟨(R Z1657 u128 128),Z6046,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u53 Z2820 53),(R Z7475 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4139,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,(R Z5021 u107 107),Z908,Z908⟩,⟨(R u65 Z1694 65),Z6078,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2843 117),(R Z7508 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4356,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1124 u94 94),Z5166,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1977,Z6402,Z1977,Z1977⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z461 u14 14),Z4481,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1316,Z5495,Z1316,Z1316⟩,⟨(R (R Z2320 u46 46) u61 61),Z6911,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3548⟩,⟨⟨Z715,Z4634,Z715,Z715⟩,⟨(R u30 Z1505 30),Z5628,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2611,(R Z7198 u46 46),Z2611,Z2611⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4172,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z967,Z5082,Z967,Z967⟩,⟨Z1770,Z6162,Z1770,Z1770⟩,⟨(R Z2906 u128 128),(R Z7656 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z302 u23 23),Z4389,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u87 Z1178 87),Z5336,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2016,Z6486,Z2016,Z2016⟩,(R u64 (R (R Z3289 u48 48) u60 60) 64)⟩,⟨⟨(R u4 Z551 4),Z4521,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1353,Z5524,Z1353,Z1353⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6940,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3639⟩,⟨⟨Z743,Z4705,Z743,Z743⟩,⟨Z1569,Z5693,Z1569,Z1569⟩,⟨(R Z2692 u60 60),Z7275,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4269,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),Z5104,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),Z6238,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2938 121),(R Z7783 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4424,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u87 Z1216 87),(R Z5386 u107 107),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z2059,(R Z6638 u46 46),Z2059,Z2059⟩,Z3384⟩,⟨⟨(R u78 Z633 78),(R (R Z4556 u106 106) u107 107),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1394,Z5565,Z1394,Z1394⟩,⟨(R u112 Z2436 112),(R Z7012 u46 46),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3712⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z4939,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u87 Z1593 87),(R Z5778 u106 106),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u117 Z2737 117),(R Z7384 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z4066⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4309,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),Z5127,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z6326,Z1937,Z1937⟩,⟨(R u57 Z3014 57),Z7830,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z387,Z4449,Z387,Z387⟩,⟨(R u121 Z1268 121),(R Z5434 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6789 u46 46),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3470⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4600 u107 107),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u30 Z1448 30),Z5600,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7159 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3775⟩,⟨⟨(R u65 Z845 65),Z4983,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 (R u30 Z1622 30) 64),Z5994,(R u64 (R u30 Z1622 30) 64),(R u64 (R u30 Z1622 30) 64)⟩,⟨(R u117 Z2782 117),Z7454,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4145,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,Z5030,Z915,Z915⟩,⟨Z1712,Z6102,Z1712,Z1712⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7548 u46 46),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4369,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1128 u94 94),Z5182,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1986,Z6422,Z1986,Z1986⟩,(R Z3237 u61 61)⟩,⟨⟨Z500,Z4497,Z500,Z500⟩,⟨Z1330,Z5509,Z1330,Z1330⟩,⟨Z2325,Z6917,Z2325,Z2325⟩,Z3579⟩,⟨⟨Z719,Z4648,Z719,Z719⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5642,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2635,(R Z7234 u46 46),Z2635,Z2635⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4185,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),Z5089,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,Z6182,Z1788,Z1788⟩,⟨(R Z2910 u128 128),Z7675,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u87 Z310 87),Z4398,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1182,(R Z5342 u106 106),Z1182,Z1182⟩,⟨Z2027,(R Z6518 u46 46),Z2027,Z2027⟩,Z3331⟩,⟨⟨(R u4 Z563 4),Z4532,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1364,Z5537,Z1364,Z1364⟩,⟨Z2414,Z6957,Z2414,Z2414⟩,Z3651⟩,⟨⟨Z747,Z4718,Z747,Z747⟩,⟨(R u87 Z1581 87),(R Z5717 u107 107),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u124 Z2701 124),Z7295,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3910⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4274 u106 106),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u68 Z1015 68),Z5110,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),Z6266,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2942 121),(R Z7799 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4429 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1221,Z5404,Z1221,Z1221⟩,⟨(R u112 Z2070 112),Z6662,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3413⟩,⟨⟨Z641,(R Z4565 u106 106),Z641,Z641⟩,⟨(R Z1420 u60 60),Z5577,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R Z2453 u107 107),(R Z7031 u46 46),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3719⟩,⟨⟨(R u78 Z787 78),Z4953,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1598,(R Z5807 u107 107),Z1598,Z1598⟩,⟨(R u117 Z2741 117),Z7405,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z4073⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4317,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u30 Z1084 30),Z5133,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6338,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7849 u46 46),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u1 Z401 1),Z4456,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),Z5442,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6826,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3475⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4606 u107 107),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1459,Z5607,Z1459,Z1459⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7179,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3782⟩,⟨⟨Z879,Z4990,Z879,Z879⟩,⟨(R u64 Z1626 64),Z6006,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u117 Z2789 117),Z7461,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4150 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u23 23),Z5046,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1735,Z6122,Z1735,Z1735⟩,⟨(R u64 Z2876 64),(R Z7608 u46 46),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u78 Z263 78),Z4376,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1161 87),Z5323,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2003,Z6442,Z2003,Z2003⟩,(R Z3259 u128 128)⟩,⟨⟨Z517,Z4510,Z517,Z517⟩,⟨Z1338,Z5513,Z1338,Z1338⟩,⟨Z2342,Z6925,Z2342,Z2342⟩,Z3586⟩,⟨⟨Z723,Z4677,Z723,Z723⟩,⟨Z1554,(R Z5653 u106 106),Z1554,Z1554⟩,⟨Z2661,Z7258,Z2661,Z2661⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4257,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z5093 u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1814 u100 100),Z6206,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2930 121),(R Z7708 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u87 Z327 87),Z4405,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R Z1207 u23 23),Z5347,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2031,Z6590,Z2031,Z2031⟩,Z3353⟩,⟨⟨Z619,Z4537,Z619,Z619⟩,⟨Z1377,(R Z5546 u106 106),Z1377,Z1377⟩,⟨Z2418,Z6976,Z2418,Z2418⟩,Z3677⟩,⟨⟨Z752,Z4907,Z752,Z752⟩,⟨Z1585,Z5728,Z1585,Z1585⟩,⟨(R Z2715 u100 100),Z7301,(R Z2715 u100 100),(R Z2715 u100 100)⟩,Z3942⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4282,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5116,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1907 117),Z6286,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7806,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4434 u107 107),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1226,Z5418,Z1226,Z1226⟩,⟨(R Z2079 u100 100),(R Z6692 u46 46),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3424⟩,⟨⟨(R u78 Z682 78),(R Z4576 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u124 Z1427 124),(R Z5588 u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u112 Z2489 112),Z7068,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3733⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4967,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u30 Z1609 30),Z5859,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u117 Z2745 117),Z7423,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4325,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u30 Z1093 30),Z5140,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1957,Z6366,Z1957,Z1957⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R u65 Z422 65),Z4468,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1282,Z5460,Z1282,Z1282⟩,⟨(R Z2210 u44 44),Z6866,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3493⟩,⟨⟨Z707,(R Z4620 u107 107),Z707,Z707⟩,⟨(R Z1495 u94 94),(R Z5613 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7184 u46 46),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3789⟩,⟨⟨Z891,(R Z5003 u107 107),Z891,Z891⟩,⟨(R (R Z1654 u94 94) u128 128),Z6034,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u53 Z2809 53),Z7468,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4158,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z950 87),Z5074,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6142,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2895,(R Z7628 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z274 78),(R Z4382 u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1169 87),Z5329,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2010,Z6466,Z2010,Z2010⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4516 u106 106),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1346,Z5520,Z1346,Z1346⟩,⟨Z2347,Z6934,Z2347,Z2347⟩,Z3596⟩,⟨⟨Z731,Z4690,Z731,Z731⟩,⟨Z1560,(R Z5668 u106 106),Z1560,Z1560⟩,⟨Z2666,Z7265,Z2666,Z2666⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4262,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),Z5098,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z6221,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2934 121),(R Z7727 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4418,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u87 Z1211 87),Z5362,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2046,(R Z6614 u46 46),Z2046,Z2046⟩,Z3375⟩,⟨⟨(R u78 Z628 78),Z4550,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1390,(R Z5555 u107 107),Z1390,Z1390⟩,⟨(R u112 Z2429 112),Z7003,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3690⟩,⟨⟨Z756,Z4917,Z756,Z756⟩,⟨Z1589,(R (R Z5757 u106 106) u107 107),Z1589,Z1589⟩,⟨(R u53 Z2731 53),(R Z7339 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3970⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4296,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5121,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1914 117),Z6306,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3010 57),Z7820,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4440,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),Z5426,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z6725,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3430⟩,⟨⟨(R u78 Z689 78),(R Z4590 u107 107),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u124 Z1435 124),Z5593,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R u112 Z2504 112) u128 128),Z7080,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3739⟩,⟨⟨(R u1 Z817 1),Z4979,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u30 Z1618 30),Z5966,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u117 Z2750 117),Z7438,(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4352,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1114,(R Z5156 u106 106),Z1114,Z1114⟩,⟨Z1973,Z6378,Z1973,Z1973⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R u65 Z430 65),(R Z4473 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1299 30),(R Z5477 u107 107),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2295,Z6905,Z2295,Z2295⟩,Z3505⟩,⟨⟨Z711,Z4629,Z711,Z711⟩,⟨Z1499,(R Z5621 u107 107),Z1499,Z1499⟩,⟨Z2607,Z7193,Z2607,Z2607⟩,Z3799⟩,⟨⟨Z899,(R (R Z5012 u106 106) u107 107),Z899,Z899⟩,⟨(R (R Z1658 u94 94) u128 128),Z6050,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u117 Z2833 117),Z7476,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4134⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24260 ok24260)
