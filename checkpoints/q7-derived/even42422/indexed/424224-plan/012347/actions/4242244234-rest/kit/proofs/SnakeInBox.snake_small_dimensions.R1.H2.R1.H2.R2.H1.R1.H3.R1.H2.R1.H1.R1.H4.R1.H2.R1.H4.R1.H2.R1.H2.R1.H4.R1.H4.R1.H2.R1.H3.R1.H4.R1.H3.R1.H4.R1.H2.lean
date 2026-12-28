import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s24899 : Store4 := (node (node (node (node (node (node (lf 9733) (lf 220471) (lf 9733) (lf 9733)) (node (lf 31319216807) (lf 7049676660438040) (lf 31319216807) (lf 31319216807)) (node (lf 25954184879) (lf 7262025213843520) (lf 25954184879) (lf 25954184879)) (node (lf 124647) (lf 14313536387092) (lf 124647) (lf 124647))) (node (node (lf 11278859) (lf 200053) (lf 11278859) (lf 11278859)) (node (lf 31721609898) (lf 7189590321421342) (lf 31721609898) (lf 31721609898)) (node (lf 5912387943877872648) (lf 14524551819312) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62772939) (lf 8317827772620838) (lf 62772939) (lf 62772939))) (node (node (lf 109205) (lf 17343524698152) (lf 109205) (lf 109205)) (node (lf 50684589) (lf 6556822717099048) (lf 50684589) (lf 50684589)) (node (lf 30253883085) (lf 7330599735944200) (lf 30253883085) (lf 30253883085)) (node (lf 8813030826419378) (lf 14318368225336) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 22051) (lf 17345813477460) (lf 22051) (lf 22051)) (node (lf 48590489) (lf 8738254608165934) (lf 48590489) (lf 48590489)) (node (lf 8741146621743256) (lf 13492657610764) (lf 8741146621743256) (lf 8741146621743256)) (lf 13378666925963324))) (node (node (node (lf 99979) (lf 206149) (lf 99979) (lf 99979)) (node (lf 7931189803) (lf 7261744967225368) (lf 7931189803) (lf 7931189803)) (node (lf 8950050334534814) (lf 8950876160432200) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 28625445) (lf 8315216164049956) (lf 28625445) (lf 28625445))) (node (node (lf 27824823947) (lf 219517) (lf 27824823947) (lf 27824823947)) (node (lf 14910510631) (lf 8949633572697118) (lf 14910510631) (lf 14910510631)) (node (lf 61709003) (lf 16236078438408) (lf 61709003) (lf 61709003)) (node (lf 62245581) (lf 7331016616210474) (lf 62245581) (lf 62245581))) (node (node (lf 6564361) (lf 17068648362030) (lf 6564361) (lf 6564361)) (node (lf 64320179) (lf 8950047231737896) (lf 64320179) (lf 64320179)) (node (lf 6128983214411523140) (lf 7331836686534664) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 126583) (lf 14319978842172) (lf 126583) (lf 126583))) (node (node (lf 45435525) (lf 7469964983286808) (lf 45435525) (lf 45435525)) (node (lf 8471737899) (lf 7262022797924398) (lf 8471737899) (lf 8471737899)) (node (lf 108187) (lf 26324531212) (lf 108187) (lf 108187)) (lf 130753))) (node (node (node (lf 51726981) (lf 218453) (lf 51726981) (lf 51726981)) (node (lf 8245123388097674) (lf 8951419473799192) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 50691761) (lf 8952252160589908) (lf 50691761) (lf 50691761)) (node (lf 27577895) (lf 16789594470436) (lf 27577895) (lf 27577895))) (node (node (lf 12852745) (lf 13425302336536) (lf 12852745) (lf 12852745)) (node (lf 25682075279) (lf 8739764289181726) (lf 25682075279) (lf 25682075279)) (node (lf 5984586550283110412) (lf 6485212726839304) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62770863) (lf 8319477576945706) (lf 62770863) (lf 62770863))) (node (node (lf 41760403) (lf 17068651507770) (lf 41760403) (lf 41760403)) (node (lf 8470687271) (lf 6767929488075820) (lf 8470687271) (lf 8470687271)) (node (lf 111315) (lf 16374323223564) (lf 111315) (lf 111315)) (node (lf 13237654830239800) (lf 8177094309748804) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 31048683143) (lf 6133920906631192) (lf 31048683143) (lf 31048683143)) (node (lf 16794286651) (lf 7894517940256822) (lf 16794286651) (lf 16794286651)) (node (lf 58043085) (lf 5851894829828110) (lf 58043085) (lf 58043085)) (lf 207763))) (node (node (node (lf 19157513) (lf 199017) (lf 19157513) (lf 19157513)) (node (lf 14642600485) (lf 8948396622106654) (lf 14642600485) (lf 14642600485)) (node (lf 8036632260609156) (lf 55343116) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61198025) (lf 8174891259944998) (lf 61198025) (lf 61198025))) (node (node (lf 39660179) (lf 13424767036446) (lf 39660179) (lf 39660179)) (node (lf 90673) (lf 6415398032922664) (lf 90673) (lf 90673)) (node (lf 7825252091006094) (lf 8596412506852360) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62247601) (lf 6909217270168624) (lf 62247601) (lf 62247601))) (node (node (lf 15281266963606) (lf 17069324955720) (lf 15281266963606) (lf 15281266963606)) (node (lf 8668436978551958) (lf 7894516598079532) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 25473609) (lf 15965226028044) (lf 25473609) (lf 25473609)) (lf 33355323)) (node (node (lf 14107824679) (lf 7189589516114968) (lf 14107824679) (lf 14107824679)) (node (lf 17062723103) (lf 8950049647657018) (lf 17062723103) (lf 17062723103)) (node (lf 59093713) (lf 6697144399978510) (lf 59093713) (lf 59093713)) (lf 202023)))) (node (node (node (node (lf 34315) (lf 203069) (lf 34315) (lf 34315)) (node (lf 23800924809) (lf 8738526533284888) (lf 23800924809) (lf 23800924809)) (node (lf 25684700847) (lf 8880506341988416) (lf 25684700847) (lf 25684700847)) (node (lf 120483) (lf 6203878945082404) (lf 120483) (lf 120483))) (node (node (lf 53288587) (lf 211321) (lf 53288587) (lf 53288587)) (node (lf 6589011495) (lf 8878440194268190) (lf 6589011495) (lf 6589011495)) (node (lf 31327621829) (lf 31733897276) (lf 31327621829) (lf 31327621829)) (node (lf 8812479994762410) (lf 8601226896791590) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 41759383) (lf 13217267744812) (lf 41759383) (lf 41759383)) (node (lf 10770410849977362) (lf 8738253802859560) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 59089615) (lf 8175436989231112) (lf 59089615) (lf 59089615)) (node (lf 13097123769017444) (lf 16792278825016) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 87715) (lf 17484863044704) (lf 87715) (lf 87715)) (node (lf 33468804777) (lf 7471892081439790) (lf 33468804777) (lf 33468804777)) (node (lf 38427) (lf 16378886643724) (lf 38427) (lf 38427)) (lf 130687))) (node (node (node (lf 5509637) (lf 216393) (lf 5509637) (lf 5509637)) (node (lf 5372024290913567754) (lf 8950594840072216) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 98881) (lf 8952250549977160) (lf 98881) (lf 98881)) (node (lf 62247653) (lf 7330466055086116) (lf 62247653) (lf 62247653))) (node (node (lf 27829026447) (lf 215423) (lf 27829026447) (lf 27829026447)) (node (lf 8468057615) (lf 7472302250819614) (lf 8468057615) (lf 8468057615)) (node (lf 61707915) (lf 6202225919532040) (lf 61707915) (lf 61707915)) (node (lf 62233261) (lf 8597654020845610) (lf 62233261) (lf 62233261))) (node (node (lf 24870465161) (lf 14044993460278) (lf 24870465161) (lf 24870465161)) (node (lf 48581269) (lf 8950871865464872) (lf 48581269) (lf 48581269)) (node (lf 29181184661) (lf 8388192490790920) (lf 29181184661) (lf 29181184661)) (node (lf 65400563) (lf 15970863194172) (lf 65400563) (lf 65400563))) (node (node (lf 85543) (lf 8947708622027800) (lf 85543) (lf 85543)) (node (lf 25684698795) (lf 8739903875619886) (lf 25684698795) (lf 25684698795)) (node (lf 8811378329097370) (lf 31972685836) (lf 8811378329097370) (lf 8811378329097370)) (lf 129761))) (node (node (node (lf 37556871) (lf 212315) (lf 37556871) (lf 37556871)) (node (lf 6588487205) (lf 8883524630278168) (lf 6588487205) (lf 6588487205)) (node (lf 101059) (lf 8954177916565600) (lf 101059) (lf 101059)) (node (lf 62770855) (lf 8317827504185380) (lf 62770855) (lf 62770855))) (node (node (lf 21258767) (lf 14182424550424) (lf 21258767) (lf 21258767)) (node (lf 23533014671) (lf 7895476791712798) (lf 23533014671) (lf 23533014671)) (node (lf 16245767640260) (lf 8174062599686152) (lf 16245767640260) (lf 16245767640260)) (node (lf 34288279215) (lf 8601364872617002) (lf 34288279215) (lf 34288279215))) (node (node (lf 49100427) (lf 14044996081728) (lf 49100427) (lf 49100427)) (node (lf 5588619561984091158) (lf 8738254339730476) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111255) (lf 12116652214284) (lf 111255) (lf 111255)) (lf 65400565)) (node (node (lf 8104385361822854) (lf 7048714587756568) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 11126791401141292) (lf 7895067696074806) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 113357) (lf 11289068849166) (lf 113357) (lf 113357)) (lf 206093))) (node (node (node (lf 22722974341) (lf 199021) (lf 22722974341) (lf 22722974341)) (node (lf 8199096845) (lf 6767240414255134) (lf 8199096845) (lf 8199096845)) (node (lf 54366919) (lf 14521858541582) (lf 54366919) (lf 54366919)) (node (lf 61196969) (lf 7331016079339558) (lf 61196969) (lf 61196969))) (node (node (lf 18969802318852) (lf 14182426123294) (lf 18969802318852) (lf 18969802318852)) (node (lf 12868137) (lf 7189454224644136) (lf 12868137) (lf 12868137)) (node (lf 107089) (lf 7330049980126216) (lf 107089) (lf 107089)) (node (lf 119473) (lf 8598067143015472) (lf 119473) (lf 119473))) (node (node (lf 15897) (lf 15420594372684) (lf 15897) (lf 15897)) (node (lf 8739122713) (lf 7262022529488940) (lf 8739122713) (lf 8739122713)) (node (lf 23368217) (lf 12667215434764) (lf 23368217) (lf 23368217)) (lf 66975467)) (node (node (lf 14105727525) (lf 8737701899557912) (lf 14105727525) (lf 14105727525)) (node (lf 8471207455) (lf 8880642975636538) (lf 8471207455) (lf 8471207455)) (node (lf 58981) (lf 8316175283941390) (lf 58981) (lf 58981)) (lf 199979)))) (node (node (node (node (lf 71301) (lf 211265) (lf 71301) (lf 71301)) (node (lf 24876765833) (lf 7190826466705432) (lf 24876765833) (lf 24876765833)) (node (lf 34275686063) (lf 8880643780942912) (lf 34275686063) (lf 34275686063)) (node (lf 8530729332999330) (lf 8174203796737060) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 20208141) (lf 219513) (lf 20208141) (lf 20208141)) (node (lf 8468586023) (lf 7190140077239326) (lf 8468586023) (lf 8468586023)) (node (lf 7614145052117128) (lf 11700575672328) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 12815647313021004) (lf 7330466860392490) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 48049811) (lf 14594746656812) (lf 48049811) (lf 48049811)) (node (lf 49114803) (lf 7471891276133416) (lf 49114803) (lf 49114803)) (node (lf 15421268400328) (lf 13487288907784) (lf 15421268400328) (lf 15421268400328)) (node (lf 65399539) (lf 8177092699136056) (lf 65399539) (lf 65399539))) (node (node (lf 10276865685341188) (lf 6062590089247768) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 65372857) (lf 8949635720180782) (lf 65372857) (lf 65372857)) (node (lf 113355) (lf 13081412923404) (lf 113355) (lf 113355)) (lf 13449173378055230))) (node (node (node (lf 18094597) (lf 218445) (lf 18094597) (lf 18094597)) (node (lf 31587130027) (lf 8739763483875352) (lf 31587130027) (lf 31587130027)) (node (lf 8740696625) (lf 8881057708419148) (lf 8740696625) (lf 8740696625)) (node (lf 64346853) (lf 6697697108586532) (lf 64346853) (lf 64346853))) (node (node (lf 14179607584394) (lf 13421544225816) (lf 14179607584394) (lf 14179607584394)) (node (lf 5444222897855679502) (lf 8950045889560606) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 14651005509) (lf 8172550771186696) (lf 14651005509) (lf 14651005509)) (node (lf 12886153764588622) (lf 15965762910250) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 7612489329617032) (lf 17343528368182) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 24742807700) (lf 8881877510307880) (lf 24742807700) (lf 24742807700)) (node (lf 8600134121530516) (lf 11289062546444) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64874167) (lf 16798721298492) (lf 64874167) (lf 64874167))) (node (node (lf 5299825134215644166) (lf 6555858496933912) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25145726619) (lf 8881878315614254) (lf 25145726619) (lf 25145726619)) (node (lf 32817757) (lf 14319978842124) (lf 32817757) (lf 32817757)) (lf 127681))) (node (node (node (lf 39657095) (lf 213345) (lf 39657095) (lf 39657095)) (node (lf 8199099941) (lf 6133646834028574) (lf 8199099941) (lf 8199099941)) (node (lf 11428729413) (lf 15349175054344) (lf 11428729413) (lf 11428729413)) (node (lf 119401) (lf 6204154091426854) (lf 119401) (lf 119401))) (node (node (lf 25101) (lf 17068642594840) (lf 25101) (lf 25101)) (node (lf 25681546895) (lf 8740314044999710) (lf 25681546895) (lf 25681546895)) (node (lf 106063) (lf 6203875186985992) (lf 106063) (lf 106063)) (node (lf 62773937) (lf 8316179847344176) (lf 62773937) (lf 62773937))) (node (node (lf 112794) (lf 15419385626688) (lf 112794) (lf 112794)) (node (lf 25684176551) (lf 7190416834196524) (lf 25684176551) (lf 25684176551)) (node (lf 102039) (lf 14315683858444) (lf 102039) (lf 102039)) (lf 65399481)) (node (node (lf 6587436581) (lf 7893139524179992) (lf 6587436581) (lf 6587436581)) (node (lf 8740697647) (lf 7895892329801782) (lf 8740697647) (lf 8740697647)) (node (lf 65119) (lf 8314938333350926) (lf 65119) (lf 65119)) (lf 198949))) (node (node (node (lf 11565309168772) (lf 207213) (lf 11565309168772) (lf 11565309168772)) (node (lf 5408123594653062156) (lf 7470927861274654) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 54365831) (lf 29973575716) (lf 54365831) (lf 54365831)) (node (lf 61182633) (lf 13491315439654) (lf 61182633) (lf 61182633))) (node (node (lf 76435) (lf 17068644167710) (lf 76435) (lf 76435)) (node (lf 23802501801) (lf 8737566608087080) (lf 23802501801) (lf 23802501801)) (node (lf 13040393801) (lf 12112897269768) (lf 13040393801) (lf 13040393801)) (node (lf 124531) (lf 8177091625394224) (lf 124531) (lf 124531))) (node (node (lf 49695) (lf 14596229081166) (lf 49695) (lf 49695)) (node (lf 16255315481) (lf 8950872402335788) (lf 16255315481) (lf 16255315481)) (node (lf 65385173) (lf 14316489167884) (lf 65385173) (lf 65385173)) (lf 8954181570909370)) (node (node (lf 7663276553) (lf 6767926803721240) (lf 7663276553) (lf 7663276553)) (node (lf 17062194735) (lf 8954172816291898) (lf 17062194735) (lf 17062194735)) (node (lf 58947) (lf 16374323247118) (lf 58947) (lf 58947)) (lf 216367)))) (node (node (node (node (lf 75399) (lf 198981) (lf 75399) (lf 75399)) (node (lf 8175441434724488) (lf 8738938850148376) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 34275683999) (lf 8881880731533376) (lf 34275683999) (lf 34275683999)) (node (lf 27576901) (lf 6485628801799204) (lf 27576901) (lf 27576901))) (node (node (lf 20725263) (lf 212349) (lf 20725263) (lf 20725263)) (node (lf 14914708015) (lf 6768202486936606) (lf 14914708015) (lf 14914708015)) (node (lf 8177645701662856) (lf 13074970449928) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 66444011) (lf 8597104265027626) (lf 66444011) (lf 66444011))) (node (node (lf 78361) (lf 14044991363118) (lf 78361) (lf 78361)) (node (lf 63796915) (lf 7190828614189096) (lf 63796915) (lf 63796915)) (node (lf 124627) (lf 6909211901459464) (lf 124627) (lf 124627)) (node (lf 65399509) (lf 13494536666172) (lf 65399509) (lf 65399509))) (node (node (lf 45437605) (lf 6766277536267288) (lf 45437605) (lf 45437605)) (node (lf 33468797593) (lf 8738941802938414) (lf 33468797593) (lf 33468797593)) (node (lf 128735) (lf 16242520911884) (lf 128735) (lf 128735)) (lf 130809))) (node (node (node (lf 43324037) (lf 211285) (lf 43324037) (lf 43324037)) (node (lf 31590276779) (lf 8951007156935704) (lf 31590276779) (lf 31590276779)) (node (lf 17070641) (lf 8953900354302028) (lf 17070641) (lf 17070641)) (node (lf 64342693) (lf 14315683870756) (lf 64342693) (lf 64342693))) (node (node (lf 7693) (lf 11979106311192) (lf 7693) (lf 7693)) (node (lf 32124526251) (lf 8739489411272734) (lf 32124526251) (lf 32124526251)) (node (lf 5984586550283113540) (lf 5851894024521736) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772943) (lf 8175853869497386) (lf 62772943) (lf 62772943))) (node (node (lf 81563) (lf 14182433463354) (lf 81563) (lf 81563)) (node (lf 32797444244) (lf 6556273498151980) (lf 32797444244) (lf 32797444244)) (node (lf 61017) (lf 19074653196) (lf 61017) (lf 61017)) (node (lf 8953906156129462) (lf 8176268870715454) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 23532490375) (lf 7892864646271000) (lf 23532490375) (lf 23532490375)) (node (lf 17205419664538) (lf 7894105623393334) (lf 17205419664538) (lf 17205419664538)) (node (lf 59095765) (lf 16245742149644) (lf 59095765) (lf 59095765)) (lf 199555))) (node (node (node (lf 52252295) (lf 220075) (lf 52252295) (lf 52252295)) (node (lf 14645746219) (lf 7259546749259806) (lf 14645746219) (lf 14645746219)) (node (lf 30789702341) (lf 29973563404) (lf 30789702341) (lf 30789702341)) (node (lf 12674634408839208) (lf 8596691411293222) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 41481) (lf 11841668929566) (lf 41481) (lf 41481)) (node (lf 8386960926004390) (lf 8881876168130590) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 6020685853485732878) (lf 7329775102217224) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 122545) (lf 15966568216624) (lf 122545) (lf 122545))) (node (node (lf 16530967) (lf 14045667956808) (lf 16530967) (lf 16530967)) (node (lf 6697699689188502) (lf 7050091661656108) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 25473621) (lf 12116920650764) (lf 25473621) (lf 25473621)) (lf 8777846451450040)) (node (node (lf 7663276583) (lf 6415533324393496) (lf 7663276583) (lf 7663276583)) (node (lf 8740695583) (lf 8881879389356086) (lf 8740695583) (lf 8740695583)) (node (lf 130783) (lf 8315213211259918) (lf 130783) (lf 130783)) (lf 207141))) (node (node (node (lf 13766483841668) (lf 205711) (lf 13766483841668) (lf 13766483841668)) (node (lf 31856089765) (lf 8948671500015646) (lf 31856089765) (lf 31856089765)) (node (lf 10890807817) (lf 16383598451748) (lf 10890807817) (lf 10890807817)) (node (lf 28628523) (lf 16377544472614) (lf 28628523) (lf 28628523))) (node (node (lf 40184453) (lf 12529536101416) (lf 40184453) (lf 40184453)) (node (lf 46489257) (lf 6556272961281064) (lf 46489257) (lf 46489257)) (node (lf 21273161) (lf 8174887233413128) (lf 21273161) (lf 21273161)) (node (lf 65923827) (lf 12668290232370) (lf 65923827) (lf 65923827))) (node (node (lf 25461273) (lf 17345008171086) (lf 25461273) (lf 25461273)) (node (lf 16255308313) (lf 8952246791880748) (lf 16255308313) (lf 16255308313)) (node (lf 59093657) (lf 16790399767564) (lf 59093657) (lf 59093657)) (lf 13378667733375068)) (node (node (lf 23800925861) (lf 8738251655375896) (lf 23800925861) (lf 23800925861)) (node (lf 25954186935) (lf 7895069038252096) (lf 25954186935) (lf 25954186935)) (node (lf 124645) (lf 12114507882516) (lf 124645) (lf 124645)) (lf 202035))))) (node (node (node (node (node (lf 5639) (lf 201017) (lf 5639) (lf 5639)) (node (lf 31321313959) (lf 7190414149841944) (lf 31321313959) (lf 31321313959)) (node (lf 25954184863) (lf 7473131447949376) (lf 25954184863) (lf 25954184863)) (node (lf 118467) (lf 15962810120212) (lf 118467) (lf 118467))) (node (node (lf 19667467) (lf 205173) (lf 19667467) (lf 19667467)) (node (lf 31720821924) (lf 7471065300229150) (lf 31720821924) (lf 31720821924)) (node (lf 5912387943877871624) (lf 28366108720) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62772907) (lf 8319477040074790) (lf 62772907) (lf 62772907))) (node (node (lf 77335) (lf 17477338463272) (lf 77335) (lf 77335)) (node (lf 50684585) (lf 6767928951204904) (lf 50684585) (lf 50684585)) (node (lf 54894285) (lf 12662653087752) (lf 54894285) (lf 54894285)) (node (lf 125557) (lf 15967641958456) (lf 125557) (lf 125557))) (node (node (lf 26147) (lf 17483252431956) (lf 26147) (lf 26147)) (node (lf 65368759) (lf 8878992097569838) (lf 65368759) (lf 65368759)) (node (lf 47691) (lf 14317294477324) (lf 47691) (lf 47691)) (lf 66451181))) (node (node (node (lf 99987) (lf 211273) (lf 99987) (lf 99987)) (node (lf 5370334616419582986) (lf 7472851201331224) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8950050334530718) (lf 7895894745720904) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 30722629) (lf 8385584908751908) (lf 30722629) (lf 30722629))) (node (node (lf 23529856647) (lf 210303) (lf 23529856647) (lf 23529856647)) (node (lf 8468059663) (lf 7050089782607902) (lf 8468059663) (lf 8468059663)) (node (lf 53843595) (lf 16373517916168) (lf 53843595) (lf 53843595)) (node (lf 62245549) (lf 8175441552633898) (lf 62245549) (lf 62245549))) (node (node (lf 14955029) (lf 17343526271022) (lf 14955029) (lf 14955029)) (node (lf 47008405) (lf 7472853348814888) (lf 47008405) (lf 47008405)) (node (lf 6128138514200037396) (lf 8316999112361992) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33354359) (lf 15969252575292) (lf 33354359) (lf 33354359))) (node (node (lf 60119717) (lf 7892177451498520) (lf 60119717) (lf 60119717)) (node (lf 8202774059) (lf 7895341500241966) (lf 8202774059) (lf 8202774059)) (node (lf 128715) (lf 27938289676) (lf 128715) (lf 128715)) (lf 66962113))) (node (node (node (lf 69127) (lf 210263) (lf 69127) (lf 69127)) (node (lf 8245948021818506) (lf 8741137873420312) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 50688689) (lf 8883532683341908) (lf 50688689) (lf 50688689)) (node (lf 29150759) (lf 8175853064191012) (lf 29150759) (lf 29150759))) (node (node (lf 21241353) (lf 13216056901656) (lf 21241353) (lf 21241353)) (node (lf 32128197295) (lf 8880501778585630) (lf 32128197295) (lf 32128197295)) (node (lf 31864494789) (lf 11288263542792) (lf 31864494789) (lf 31864494789)) (node (lf 66969295) (lf 8389846321647658) (lf 66969295) (lf 66969295))) (node (node (lf 41760395) (lf 17343529416762) (lf 41760395) (lf 41760395)) (node (lf 8470160935) (lf 7190141956287532) (lf 8470160935) (lf 8470160935)) (node (lf 114393) (lf 19879962636) (lf 114393) (lf 114393)) (node (lf 13237654830231608) (lf 8319482677219408) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 31052357287) (lf 6415395885439000) (lf 31052357287) (lf 31052357287)) (node (lf 16793237037) (lf 8738942876680246) (lf 16793237037) (lf 16793237037)) (node (lf 66435797) (lf 5992632319232014) (lf 66435797) (lf 66435797)) (lf 209815))) (node (node (node (lf 22722974343) (lf 201065) (lf 22722974343) (lf 22722974343)) (node (lf 8200149517) (lf 6133921711937566) (lf 8200149517) (lf 8200149517)) (node (lf 8036632797480068) (lf 58488844) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61197993) (lf 8315628749348902) (lf 61197993) (lf 61197993))) (node (node (lf 47000211) (lf 13425303909406) (lf 47000211) (lf 47000211)) (node (lf 12869165) (lf 6556135522326568) (lf 12869165) (lf 12869165)) (node (lf 8389164252632206) (lf 6204150064894984) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 121553) (lf 8175854674803760) (lf 121553) (lf 121553))) (node (node (lf 15281266963598) (lf 17344202864712) (lf 15281266963598) (lf 15281266963598)) (node (lf 8668436843023510) (lf 8738941534502956) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 31769177) (lf 16240104983564) (lf 31769177) (lf 31769177)) (lf 66976507)) (node (node (lf 14103629321) (lf 7259958260816920) (lf 14103629321) (lf 14103629321)) (node (lf 8471211567) (lf 7895068232945722) (lf 8471211567) (lf 8471211567)) (node (lf 15491736383696) (lf 7330463102296078) (lf 15491736383696) (lf 15491736383696)) (lf 204071)))) (node (node (node (node (lf 34323) (lf 205117) (lf 34323) (lf 34323)) (node (lf 31319216805) (lf 8879264022688792) (lf 31319216805) (lf 31319216805)) (node (lf 25684700831) (lf 8950875086690368) (lf 25684700831) (lf 25684700831)) (node (lf 124611) (lf 11429460593700) (lf 124611) (lf 124611))) (node (node (lf 44906123) (lf 213369) (lf 44906123) (lf 44906123)) (node (lf 8468586027) (lf 8948808938970142) (lf 8468586027) (lf 8468586027)) (node (lf 28104297097) (lf 9776422983688) (lf 28104297097) (lf 28104297097)) (node (lf 121453) (lf 12117460672554) (lf 121453) (lf 121453))) (node (node (lf 40185479) (lf 13426112888876) (lf 40185479) (lf 40185479)) (node (lf 10774259678340642) (lf 8949360036965416) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 54893257) (lf 8316174478635016) (lf 54893257) (lf 54893257)) (node (lf 13096848487663700) (lf 8316593237949496) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 91811) (lf 17350645315704) (lf 91811) (lf 91811)) (node (lf 33468804761) (lf 7894104549651502) (lf 33468804761) (lf 33468804761)) (node (lf 6237280849675981850) (lf 16791205077004) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 13449173917031518))) (node (node (node (lf 18092549) (lf 211277) (lf 18092549) (lf 18092549)) (node (lf 5372024291182003210) (lf 7262019845134360) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8740698681) (lf 8880645391555660) (lf 8740698681) (lf 8740698681)) (node (lf 64344805) (lf 8174890991509540) (lf 64344805) (lf 64344805))) (node (node (lf 11978432910470) (lf 217471) (lf 11978432910470) (lf 11978432910470)) (node (lf 14914706983) (lf 7894514719031326) (lf 14914706983) (lf 14914706983)) (node (lf 8247326714725514) (lf 6483700898339848) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8882779749193900) (lf 13079533877290) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 12664958429320) (lf 14182432414774) (lf 12664958429320) (lf 12664958429320)) (node (lf 64320165) (lf 8951009304419368) (lf 64320165) (lf 64320165)) (node (lf 32941386389) (lf 8599298724896776) (lf 32941386389) (lf 32941386389)) (node (lf 65400551) (lf 16245742149692) (lf 65400551) (lf 65400551))) (node (node (lf 7394316839) (lf 6063277284020248) (lf 7394316839) (lf 7394316839)) (node (lf 25684698779) (lf 8880641365023790) (lf 25684698779) (lf 25684698779)) (node (lf 113245) (lf 32779565068) (lf 113245) (lf 113245)) (lf 129729))) (node (node (node (lf 39654023) (lf 215387) (lf 39654023) (lf 39654023)) (node (lf 8200149547) (lf 8953893374980120) (lf 8200149547) (lf 8200149547)) (node (lf 102083) (lf 12662659117064) (lf 102083) (lf 102083)) (node (lf 64868007) (lf 8319476771639332) (lf 64868007) (lf 64868007))) (node (node (lf 6665) (lf 14594741413912) (lf 6665) (lf 6665)) (node (lf 25681548943) (lf 8739901728136222) (lf 25681548943) (lf 25681548943)) (node (lf 16247379040970) (lf 8314800089090056) (lf 16247379040970) (lf 16247379040970)) (node (lf 8953285932850350) (lf 12668021796912) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 78996) (lf 14182435036224) (lf 78996) (lf 78996)) (node (lf 5588619149531696150) (lf 8949360573836332) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 108231) (lf 12666410125324) (lf 108231) (lf 108231)) (lf 65400553)) (node (node (lf 8104935117636742) (lf 7189452077160472) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 21732013667372) (lf 7473130105772086) (lf 21732013667372) (lf 21732013667372)) (node (lf 129757) (lf 8314800894396430) (lf 129757) (lf 129757)) (lf 198933))) (node (node (node (lf 27017941637) (lf 200045) (lf 27017941637) (lf 27017941637)) (node (lf 14645746213) (lf 7048715393062942) (lf 14645746213) (lf 14645746213)) (node (lf 60658375) (lf 14523474927652) (lf 60658375) (lf 60658375)) (node (lf 33481411241) (lf 8175441015762982) (lf 33481411241) (lf 33481411241))) (node (node (lf 18977855382532) (lf 14594742986782) (lf 18977855382532) (lf 18977855382532)) (node (lf 17064493) (lf 7259822969346088) (lf 17064493) (lf 17064493)) (node (lf 10892384841) (lf 8315212405953544) (lf 10892384841) (lf 10892384841)) (node (lf 61186737) (lf 7331842055243824) (lf 61186737) (lf 61186737))) (node (node (lf 17055257) (lf 17069861826636) (lf 17055257) (lf 17055257)) (node (lf 16257413687) (lf 7473128763594796) (lf 16257413687) (lf 16257413687)) (node (lf 31765017) (lf 22832763916) (lf 31765017) (lf 31765017)) (lf 66975419)) (node (node (lf 7661177353) (lf 8878439388961816) (lf 7661177353) (lf 7661177353)) (node (lf 17062196783) (lf 8741142436823098) (lf 17062196783) (lf 17062196783)) (node (lf 54887) (lf 14312731080718) (lf 54887) (lf 54887)) (lf 203051)))) (node (node (node (node (lf 75397) (lf 215361) (lf 75397) (lf 75397)) (node (lf 6486041818646664) (lf 7261195211407384) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 34275686047) (lf 7895893671979072) (lf 34275686047) (lf 34275686047)) (node (lf 117349) (lf 8314941286140964) (lf 117349) (lf 117349))) (node (node (lf 9434640309031940) (lf 199555) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 6589009423) (lf 7893827524258846) (lf 6589009423) (lf 6589009423)) (node (lf 8177095005538440) (lf 12112894105608) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12815647313020972) (lf 8174891796815914) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 41758343) (lf 15419380383788) (lf 41758343) (lf 41758343)) (node (lf 48064147) (lf 7894103744345128) (lf 48064147) (lf 48064147)) (node (lf 43603) (lf 14311925774344) (lf 43603) (lf 43603)) (node (lf 66448115) (lf 8317830188539960) (lf 66448115) (lf 66448115))) (node (node (lf 10280714513697314) (lf 6132958833949720) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 48583321) (lf 7190829419495470) (lf 48583321) (lf 48583321)) (node (lf 128733) (lf 13493731356684) (lf 128733) (lf 128733)) (lf 6885977045520137278))) (node (node (node (lf 9710085) (lf 210255) (lf 9710085) (lf 9710085)) (node (lf 25144153739) (lf 8880500973279256) (lf 25144153739) (lf 25144153739)) (node (lf 17071673) (lf 8951426453121100) (lf 17071673) (lf 17071673)) (node (lf 62245573) (lf 8316178236731428) (lf 62245573) (lf 62245573))) (node (node (lf 14179607584390) (lf 13422886408216) (lf 14179607584390) (lf 14179607584390)) (node (lf 23802500775) (lf 7191377027829790) (lf 23802500775) (lf 23802500775)) (node (lf 10891856397) (lf 8313288260590600) (lf 10891856397) (lf 10891856397)) (node (lf 12886153764588590) (lf 16240641865770) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 14868143221896) (lf 17480967322678) (lf 14868143221896) (lf 14868143221896)) (node (lf 32797451428) (lf 8952246255009832) (lf 32797451428) (lf 32797451428)) (node (lf 8599858840176788) (lf 11426502024204) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66973415) (lf 16386939738172) (lf 66973415) (lf 66973415))) (node (node (lf 5299825683971458054) (lf 6766964731039768) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 33737762475) (lf 8952247060316206) (lf 33737762475) (lf 33737762475)) (node (lf 24422989) (lf 15969252575244) (lf 24422989) (lf 24422989)) (lf 115393))) (node (node (node (lf 43851399) (lf 215393) (lf 43851399) (lf 43851399)) (node (lf 6051088909) (lf 6415121812836382) (lf 6051088909) (lf 6051088909)) (node (lf 5840188786643076100) (lf 14527762571272) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 16267921993) (lf 6485629070234662) (lf 16267921993) (lf 16267921993))) (node (node (lf 41485) (lf 17343520503832) (lf 41485) (lf 41485)) (node (lf 32128196263) (lf 8881051534403614) (lf 32128196263) (lf 32128196263)) (node (lf 14919441935) (lf 6485350165793800) (lf 14919441935) (lf 14919441935)) (node (lf 122601) (lf 13080339183664) (lf 122601) (lf 122601))) (node (node (lf 57750676) (lf 17068653080640) (lf 57750676) (lf 57750676)) (node (lf 25683650215) (lf 7260785578898476) (lf 25683650215) (lf 25683650215)) (node (lf 126615) (lf 15964957591564) (lf 126615) (lf 126615)) (lf 65393337)) (node (node (lf 7661178405) (lf 8737564460603416) (lf 7661178405) (lf 7661178405)) (node (lf 8740697631) (lf 8881054755629110) (lf 8740697631) (lf 8740697631)) (node (lf 48671) (lf 6204150870201358) (lf 48671) (lf 48671)) (lf 199973))) (node (node (node (lf 13764332424324) (lf 209261) (lf 13764332424324) (lf 13764332424324)) (node (lf 23801976485) (lf 7893140329486366) (lf 23801976485) (lf 23801976485)) (node (lf 102985) (lf 14527769911332) (lf 102985) (lf 102985)) (node (lf 8741766846058664) (lf 14315952306214) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 40184453) (lf 17339227109406) (lf 40184453) (lf 40184453)) (node (lf 25950510765) (lf 8878304097490984) (lf 25950510765) (lf 25950510765)) (node (lf 21274185) (lf 6697143594672136) (lf 21274185) (lf 21274185)) (node (lf 30729779) (lf 8317829114798128) (lf 30729779) (lf 30729779))) (node (node (lf 25461279) (lf 15420862808142) (lf 25461279) (lf 25461279)) (node (lf 8739115545) (lf 7895890987624492) (lf 8739115545) (lf 8739115545)) (node (lf 56994457) (lf 15965762901004) (lf 56994457) (lf 56994457)) (lf 129661)) (node (node (lf 14107828777) (lf 7190139271932952) (lf 14107828777) (lf 14107828777)) (node (lf 17062194719) (lf 7191381591232576) (lf 17062194719) (lf 17062194719)) (node (lf 6381115388755739682) (lf 7331837491841038) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 201009)))) (node (node (node (node (lf 83591) (lf 200005) (lf 83591) (lf 83591)) (node (lf 8175442375036040) (lf 8879676339552280) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 34275679903) (lf 8952249476235328) (lf 34275679903) (lf 34275679903)) (node (lf 27576869) (lf 11704338502692) (lf 27576869) (lf 27576869))) (node (node (lf 20733455) (lf 213919) (lf 20733455) (lf 20733455)) (node (lf 14911036943) (lf 7190414955148318) (lf 14911036943) (lf 14911036943)) (node (lf 104011) (lf 13487288883208) (lf 104011) (lf 104011)) (node (lf 62248653) (lf 12667216490538) (lf 62248653) (lf 62248653))) (node (node (lf 6565397) (lf 14182430317614) (lf 6565397) (lf 6565397)) (node (lf 8527424342803602) (lf 7261197358891048) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 108179) (lf 7331424369671176) (lf 108179) (lf 108179)) (node (lf 66448101) (lf 15968447265852) (lf 66448101) (lf 66448101))) (node (node (lf 23264053893) (lf 7047752515075096) (lf 23264053893) (lf 23264053893)) (node (lf 8738943295639704) (lf 8950048037044270) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 114331) (lf 16379960389644) (lf 114331) (lf 114331)) (lf 66974433))) (node (node (node (lf 51712645) (lf 212309) (lf 51712645) (lf 51712645)) (node (lf 31590274699) (lf 7895888303269912) (lf 31590274699) (lf 31590274699)) (node (lf 17068593) (lf 8954175232211020) (lf 17068593) (lf 17068593)) (node (lf 60132005) (lf 15964957603876) (lf 60132005) (lf 60132005))) (node (node (lf 12852749) (lf 13423691717656) (lf 12852749) (lf 12852749)) (node (lf 25682075303) (lf 8950595645378590) (lf 25682075303) (lf 25682075303)) (node (lf 5984022775292528652) (lf 5992631513925640) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62772911) (lf 8316591358901290) (lf 62772911) (lf 62772911))) (node (node (lf 79507) (lf 14594750326842) (lf 79507) (lf 79507)) (node (lf 93751) (lf 6767379732257836) (lf 93751) (lf 93751)) (node (lf 60999) (lf 13075775757324) (lf 60999) (lf 60999)) (node (lf 127609) (lf 8177093504442430) (lf 127609) (lf 127609))) (node (node (lf 31050257063) (lf 8737289582694424) (lf 31050257063) (lf 31050257063)) (node (lf 17205419660442) (lf 8879268049220662) (lf 17205419660442) (lf 17205419660442)) (node (lf 59095757) (lf 16248963387404) (lf 59095757) (lf 59095757)) (lf 199939))) (node (node (node (lf 70153) (lf 197987) (lf 70153) (lf 70153)) (node (lf 14641550861) (lf 7470652983365662) (lf 14641550861) (lf 14641550861)) (node (lf 8036632798268098) (lf 29975139340) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 12673603213496360) (lf 6486041387098150) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 21258761) (lf 13423424854046) (lf 21258761) (lf 21258761)) (node (lf 8385998717799566) (lf 8952244912832542) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 6020685853485730830) (lf 8174200038640648) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62759601) (lf 16241447172144) (lf 62759601) (lf 62759601))) (node (node (lf 25677346447) (lf 14183106911304) (lf 25677346447) (lf 25677346447)) (node (lf 8668436978558118) (lf 7190829151060012) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 23374409) (lf 12666678561804) (lf 23374409) (lf 23374409)) (lf 128635)) (node (node (lf 6587436553) (lf 6556270813797400) (lf 6587436553) (lf 6587436553)) (node (lf 17062723127) (lf 8952248134058038) (lf 17062723127) (lf 17062723127)) (node (lf 114335) (lf 8596688190067726) (lf 114335) (lf 114335)) (lf 208165))) (node (node (node (lf 71179) (lf 209263) (lf 71179) (lf 71179)) (node (lf 23667758244) (lf 6415534129699870) (lf 23667758244) (lf 23667758244)) (node (lf 14112033289) (lf 16795915315236) (lf 14112033289) (lf 14112033289)) (node (lf 29152811) (lf 16789862905894) (lf 29152811) (lf 29152811))) (node (node (lf 55915157) (lf 13424769657896) (lf 55915157) (lf 55915157)) (node (lf 50684591) (lf 6767379195386920) (lf 50684591) (lf 50684591)) (node (lf 25469517) (lf 8315624722817032) (lf 25469517) (lf 25469517)) (node (lf 64349875) (lf 15966836652082) (lf 64349875) (lf 64349875))) (node (node (lf 49729) (lf 17482447125582) (lf 49729) (lf 49729)) (node (lf 10981929802813464) (lf 6556823522405422) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 65385161) (lf 12668020744204) (lf 65385161) (lf 65385161)) (lf 13378667733375036)) (node (node (lf 24874667685) (lf 8878989144779800) (lf 24874667685) (lf 24874667685)) (node (lf 25954186927) (lf 8739493974675520) (lf 25954186927) (lf 25954186927)) (node (lf 117443) (lf 6697145205284884) (lf 117443) (lf 117443)) (lf 205107))))) (node (node (node (node (node (lf 9735) (lf 210235) (lf 9735) (lf 9735)) (node (lf 31317118601) (lf 7471889128649752) (lf 31317118601) (lf 31317118601)) (node (lf 25954180767) (lf 7895343916161088) (lf 25954180767) (lf 25954180767)) (node (lf 124651) (lf 16237689075732) (lf 124651) (lf 124651))) (node (node (lf 11279883) (lf 207221) (lf 11279883) (lf 11279883)) (node (lf 31721609892) (lf 7893277768440862) (lf 31721609892) (lf 31721609892)) (node (lf 31325523653) (lf 29976721456) (lf 31325523653) (lf 31325523653)) (node (lf 65918635) (lf 8389845784776742) (lf 65918635) (lf 65918635))) (node (node (lf 14430743) (lf 12530072972332) (lf 14430743) (lf 14430743)) (node (lf 13217941772456) (lf 7260510164118568) (lf 13217941772456) (lf 13217941772456)) (node (lf 30253883081) (lf 6908799584595976) (lf 30253883081) (lf 30253883081)) (node (lf 16808995443) (lf 16242520913976) (lf 16808995443) (lf 16808995443))) (node (node (lf 84643) (lf 17072546181216) (lf 84643) (lf 84643)) (node (lf 25952611993) (lf 6768204634420270) (lf 25952611993) (lf 25952611993)) (node (lf 63069) (lf 15966568210444) (lf 63069) (lf 63069)) (lf 66448109))) (node (node (node (lf 6836920372497540) (lf 213321) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5372024291182269986) (lf 7895063669542936) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8950050333482142) (lf 8741144315871304) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 30722597) (lf 12116655366180) (lf 30722597) (lf 30722597))) (node (node (lf 27824823943) (lf 211867) (lf 27824823943) (lf 27824823943)) (node (lf 14914706987) (lf 7190827272011806) (lf 14914706987) (lf 14914706987)) (node (lf 61710027) (lf 5780013451320328) (lf 61710027) (lf 61710027)) (node (lf 66443981) (lf 8316179042037802) (lf 66443981) (lf 66443981))) (node (node (lf 7656974857) (lf 17480965225518) (lf 7656974857) (lf 7656974857)) (node (lf 64317093) (lf 8950596987555880) (lf 64317093) (lf 64317093)) (node (lf 6128983214411523092) (lf 8177086256685064) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 31780407) (lf 16244131530812) (lf 31780407) (lf 31780407))) (node (node (lf 60115589) (lf 8736602387921944) (lf 60115589) (lf 60115589)) (node (lf 8471209515) (lf 8739766436665390) (lf 8471209515) (lf 8471209515)) (node (lf 104091) (lf 31165806604) (lf 104091) (lf 104091)) (lf 129785))) (node (node (node (lf 10228231) (lf 214359) (lf 10228231) (lf 10228231)) (node (lf 8245948290253962) (lf 8881875362824216) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 25953923248) (lf 8883534293954656) (lf 25953923248) (lf 25953923248)) (node (lf 62771943) (lf 8316590553594916) (lf 62771943) (lf 62771943))) (node (node (lf 25103) (lf 13426107645976) (lf 25103) (lf 25103)) (node (lf 32124526223) (lf 8950870523287582) (lf 32124526223) (lf 32124526223)) (node (lf 8318658068976836) (lf 6696318960945160) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 66969263) (lf 8600952555753514) (lf 66969263) (lf 66969263))) (node (node (lf 49102491) (lf 17480968371258) (lf 49102491) (lf 49102491)) (node (lf 5586648824694721558) (lf 7260510700989484) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 111303) (lf 11429454825484) (lf 111303) (lf 111303)) (lf 13237654827085880)) (node (node (lf 6415535501558918) (lf 6556133374842904) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 16794286637) (lf 8950049110786102) (lf 16794286637) (lf 16794286637)) (node (lf 113365) (lf 6203738553337870) (lf 113365) (lf 113365)) (lf 198925))) (node (node (node (lf 27017941639) (lf 207209) (lf 27017941639) (lf 27017941639)) (node (lf 14645748269) (lf 6415396690745374) (lf 14645748269) (lf 14645748269)) (node (lf 101959) (lf 31730751500) (lf 101959) (lf 101959)) (node (lf 33481412297) (lf 8385997494050854) (lf 33481412297) (lf 33481412297))) (node (node (lf 7400970914441363) (lf 13426109218846) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 12869161) (lf 6767241756432424) (lf 12869161) (lf 12869161)) (node (lf 8389164252630158) (lf 6485625043702792) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 121521) (lf 8316592164207664) (lf 121521) (lf 121521))) (node (node (lf 15281266961550) (lf 14183643782220) (lf 15281266961550) (lf 15281266961550)) (node (lf 94777) (lf 8879679023906860) (lf 94777) (lf 94777)) (node (lf 25473561) (lf 16377544461324) (lf 25473561) (lf 25473561)) (lf 66451131)) (node (node (lf 7663276581) (lf 7471064494922776) (lf 7663276581) (lf 7663276581)) (node (lf 8471211551) (lf 7473130642643002) (lf 8471211551) (lf 8471211551)) (node (lf 52837) (lf 8315625528123406) (lf 52837) (lf 52837)) (lf 208167)))) (node (node (node (node (lf 4650039322884967428) (lf 197951) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 24874666633) (lf 8949632767390744) (lf 24874666633) (lf 24874666633)) (node (lf 34275686071) (lf 7895481355115584) (lf 34275686071) (lf 34275686071)) (node (lf 124579) (lf 6696460157996068) (lf 124579) (lf 124579))) (node (node (lf 53302923) (lf 214393) (lf 53302923) (lf 53302923)) (node (lf 6589011471) (lf 6556821374921758) (lf 6589011471) (lf 6589011471)) (node (lf 31329718981) (lf 11288257239048) (lf 31329718981) (lf 31329718981)) (node (lf 16805841453) (lf 6697148158074922) (lf 16805841453) (lf 16805841453))) (node (node (lf 48050839) (lf 14041878648867) (lf 48050839) (lf 48050839)) (node (lf 10774259140674578) (lf 6768203829113896) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 59089613) (lf 8386543223336968) (lf 59089613) (lf 59089613)) (node (lf 13097123365570644) (lf 7331843128985656) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 84517) (lf 17488621141116) (lf 84517) (lf 84517)) (node (lf 50688681) (lf 8738529486074926) (lf 50688681) (lf 50688681)) (node (lf 114397) (lf 23906509836) (lf 114397) (lf 114397)) (lf 13449173917023294))) (node (node (node (lf 5511685) (lf 212301) (lf 5511685) (lf 5511685)) (node (lf 25144679083) (lf 7473126079240216) (lf 25144679083) (lf 25144679083)) (node (lf 8740698673) (lf 7895895282591820) (lf 8740698673) (lf 8740698673)) (node (lf 61196997) (lf 8315628480913444) (lf 61196997) (lf 61196997))) (node (node (lf 14177456166022) (lf 219519) (lf 14177456166022) (lf 14177456166022)) (node (lf 14910508559) (lf 8738939655454750) (lf 14910508559) (lf 14910508559)) (node (lf 105037) (lf 9776435043336) (lf 105037) (lf 105037)) (node (lf 122479) (lf 13491852310570) (lf 122479) (lf 122479))) (node (node (lf 14863981684872) (lf 14594749278262) (lf 14863981684872) (lf 14863981684872)) (node (lf 64320149) (lf 7895890450753576) (lf 64320149) (lf 64320149)) (node (lf 32939281045) (lf 8389841758244872) (lf 32939281045) (lf 32939281045)) (node (lf 65400503) (lf 16795500060732) (lf 65400503) (lf 65400503))) (node (node (lf 5298136284355380230) (lf 6133646028722200) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25684694683) (lf 7895891256059950) (lf 25684694683) (lf 25684694683)) (node (lf 25475669) (lf 16243326221324) (lf 25475669) (lf 25475669)) (lf 66437825))) (node (node (node (lf 43848327) (lf 207763) (lf 43848327) (lf 43848327)) (node (lf 6588487181) (lf 8954168252889112) (lf 6588487181) (lf 6588487181)) (node (lf 104131) (lf 14524541333512) (lf 104131) (lf 104131)) (node (lf 60657319) (lf 8389845516341284) (lf 60657319) (lf 60657319))) (node (node (lf 12851721) (lf 15415080173592) (lf 12851721) (lf 12851721)) (node (lf 32128196267) (lf 8951007962242078) (lf 32128196267) (lf 32128196267)) (node (lf 16247378252996) (lf 8385168833792008) (lf 16247378252996) (lf 16247378252996)) (node (lf 62773993) (lf 6697698719199280) (lf 62773993) (lf 62773993))) (node (node (lf 57750676) (lf 14594751899712) (lf 57750676) (lf 57750676)) (node (lf 5588619561984085014) (lf 6768204365984812) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 114375) (lf 22027454476) (lf 114375) (lf 114375)) (lf 65400505)) (node (node (lf 8104935922943110) (lf 7259820821862424) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 97855) (lf 8880504999811126) (lf 97855) (lf 97855)) (node (lf 49759) (lf 6203875992292366) (lf 49759) (lf 49759)) (lf 205077))) (node (node (node (lf 27022135941) (lf 203117) (lf 27022135941) (lf 27022135941)) (node (lf 14641547789) (lf 7189452882466846) (lf 14641547789) (lf 14641547789)) (node (lf 52792967) (lf 15348108648484) (lf 52792967) (lf 52792967)) (node (lf 65393353) (lf 8316178505166886) (lf 65393353) (lf 65393353))) (node (node (lf 18977856170500) (lf 15415081746462) (lf 18977856170500) (lf 18977856170500)) (node (lf 17064489) (lf 7470929203451944) (lf 17064489) (lf 17064489)) (node (lf 13040393805) (lf 6274931126460424) (lf 13040393805) (lf 13040393805)) (node (lf 107185) (lf 8176266991667248) (lf 107185) (lf 107185))) (node (node (lf 25443865) (lf 17344739735628) (lf 25443865) (lf 25443865)) (node (lf 7664849433) (lf 7895341231806508) (lf 7664849433) (lf 7664849433)) (node (lf 59093717) (lf 13079533868044) (lf 59093717) (lf 59093717)) (lf 65922747)) (node (node (lf 14107824677) (lf 8948808133663768) (lf 14107824677) (lf 14107824677)) (node (lf 17062196767) (lf 8881879926227002) (lf 17062196767) (lf 17062196767)) (node (lf 58983) (lf 15962004813838) (lf 58983) (lf 58983)) (lf 204075)))) (node (node (node (node (lf 99973) (lf 220481) (lf 99973) (lf 99973)) (node (lf 8175442375036068) (lf 7472301445513240) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 25683648159) (lf 8740318608402496) (lf 25683648159) (lf 25683648159)) (node (lf 28627557) (lf 8385310030842916) (lf 28627557) (lf 28627557))) (node (node (lf 73231) (lf 201607) (lf 73231) (lf 73231)) (node (lf 14911036967) (lf 8738252460682270) (lf 14911036967) (lf 14911036967)) (node (lf 8177644761352328) (lf 12662652016648) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12814616116631596) (lf 8315629286219818) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 48053911) (lf 13426113413166) (lf 48053911) (lf 48053911)) (node (lf 63794867) (lf 8949634914874408) (lf 63794867) (lf 63794867)) (node (lf 109267) (lf 15961199507464) (lf 109267) (lf 109267)) (node (lf 64349909) (lf 8390123078604856) (lf 64349909) (lf 64349909))) (node (node (lf 10280713976038404) (lf 6414433812757528) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 65368745) (lf 7261198164197422) (lf 65368745) (lf 65368745)) (node (lf 113307) (lf 14318368223244) (lf 113307) (lf 113307)) (lf 8989227831901374))) (node (node (node (lf 18098693) (lf 215375) (lf 18098693) (lf 18098693)) (node (lf 31590275755) (lf 8950869717981208) (lf 31590275755) (lf 31590275755)) (node (lf 17071665) (lf 8881882342146124) (lf 17071665) (lf 17071665)) (node (lf 62245541) (lf 13078728570916) (lf 62245541) (lf 62245541))) (node (node (lf 7259959083209862) (lf 11841667356696) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25682075307) (lf 7472852006637598) (lf 25682075307) (lf 25682075307)) (node (lf 14651005453) (lf 6484113215203336) (lf 14651005453) (lf 14651005453)) (node (lf 12885122300288046) (lf 16378081343530) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 14868143220872) (lf 13426116558906) (lf 14868143220872) (lf 14868143220872)) (node (lf 32797451412) (lf 8953895522463784) (lf 32797451412) (lf 32797451412)) (node (lf 8600133718083732) (lf 12113699413004) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66973367) (lf 16799258171452) (lf 66973367) (lf 66973367))) (node (node (lf 5299825684776764422) (lf 7189177199251480) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 13081846043802) (lf 8953896327770158) (lf 13081846043802) (lf 13081846043802)) (node (lf 32815701) (lf 16244131530764) (lf 32815701) (lf 32815701)) (lf 17488635084992))) (node (node (node (lf 52240007) (lf 217441) (lf 52240007) (lf 52240007)) (node (lf 14641550885) (lf 6555859302240286) (lf 14641550885) (lf 14641550885)) (node (lf 5840189336398889988) (lf 15352396292104) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16267907625) (lf 11704606938150) (lf 16267907625) (lf 16267907625))) (node (node (lf 21258765) (lf 17476664491032) (lf 21258765) (lf 21258765)) (node (lf 32123997839) (lf 8951420279105566) (lf 32123997839) (lf 32123997839)) (node (lf 6020685853485732934) (lf 11425702497288) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62771889) (lf 13492657616944) (lf 62771889) (lf 62771889))) (node (node (lf 112788) (lf 17343530989632) (lf 112788) (lf 112788)) (node (lf 25683650199) (lf 7894104281216044) (lf 25683650199) (lf 25683650199)) (node (lf 8670640303869078) (lf 16239836547084) (lf 8670640303869078) (lf 8670640303869078)) (lf 65385145)) (node (node (lf 5513169417) (lf 8878301950007320) (lf 5513169417) (lf 5513169417)) (node (lf 17062723131) (lf 8951423500331062) (lf 17062723131) (lf 17062723131)) (node (lf 115423) (lf 6485625849009166) (lf 115423) (lf 115423)) (lf 202021))) (node (node (node (lf 13766479907972) (lf 197999) (lf 13766479907972) (lf 13766479907972)) (node (lf 31856089771) (lf 8737565265909790) (lf 31856089771) (lf 31856089771)) (node (lf 14112034373) (lf 16246159497252) (lf 14112034373) (lf 14112034373)) (node (lf 120427) (lf 15965226039334) (lf 120427) (lf 120427))) (node (node (lf 78485) (lf 17343522076702) (lf 78485) (lf 78485)) (node (lf 46489261) (lf 8948672842192936) (lf 46489261) (lf 46489261)) (node (lf 25469519) (lf 6908249828777992) (lf 25469519) (lf 25469519)) (node (lf 32302643) (lf 8319478382252080) (lf 32302643) (lf 32302643))) (node (node (lf 33305) (lf 17070130262094) (lf 33305) (lf 33305)) (node (lf 16257413673) (lf 8741140557774892) (lf 16257413673) (lf 16257413673)) (node (lf 59093705) (lf 16240641856524) (lf 59093705) (lf 59093705)) (lf 16807942717)) (node (node (lf 14105727497) (lf 7471614250740760) (lf 14105727497) (lf 14105727497)) (node (lf 17062190623) (lf 7261750335934528) (lf 17062190623) (lf 17062190623)) (node (lf 118501) (lf 8390117441460238) (lf 118501) (lf 118501)) (lf 197939)))) (node (node (node (node (lf 99975) (lf 202053) (lf 99975) (lf 99975)) (node (lf 8175442375035016) (lf 8950045084254232) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 6768549873409182) (lf 8953898743689280) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 30726757) (lf 7330053738222628) (lf 30726757) (lf 30726757))) (node (node (lf 10615537167) (lf 215421) (lf 10615537167) (lf 10615537167)) (node (lf 8468059687) (lf 7894102402167838) (lf 8468059687) (lf 8468059687)) (node (lf 20748875) (lf 14311925749768) (lf 20748875) (lf 20748875)) (node (lf 62248621) (lf 6697697913892906) (lf 62248621) (lf 62248621))) (node (node (lf 7656975893) (lf 14594747181102) (lf 7656975893) (lf 7656975893)) (node (lf 48588453) (lf 7894516061208616) (lf 48588453) (lf 48588453)) (node (lf 109141) (lf 8175849306094600) (lf 109141) (lf 109141)) (node (lf 66448085) (lf 16243326221372) (lf 66448085) (lf 66448085))) (node (node (lf 44386949) (lf 7188490004479000) (lf 44386949) (lf 44386949)) (node (lf 95803) (lf 8739491558756398) (lf 95803) (lf 95803)) (node (lf 108235) (lf 16792278822924) (lf 108235) (lf 108235)) (lf 66974401))) (node (node (node (lf 43330181) (lf 214357) (lf 43330181) (lf 43330181)) (node (lf 6556273527833738) (lf 8740313239693336) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 11263474171670576) (lf 7895895551027278) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 118375) (lf 16239836559396) (lf 118375) (lf 118375))) (node (node (lf 21241357) (lf 13424765463576) (lf 21241357) (lf 21241357)) (node (lf 23802498703) (lf 7473126884546590) (lf 23802498703) (lf 23802498703)) (node (lf 5984585725245949964) (lf 6203737748031496) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 66969319) (lf 8598066337709098) (lf 66969319) (lf 66969319))) (node (node (lf 79499) (lf 15418170064954) (lf 79499) (lf 79499)) (node (lf 8470687283) (lf 7189592200469548) (lf 8470687283) (lf 8470687283)) (node (lf 60951) (lf 14312731057164) (lf 60951) (lf 60951)) (node (lf 16271069753) (lf 8319480261300286) (lf 16271069753) (lf 16271069753))) (node (node (lf 24606232199) (lf 8878027072098328) (lf 24606232199) (lf 24606232199)) (node (lf 17205014647962) (lf 8949636793922614) (lf 17205014647962) (lf 17205014647962)) (node (lf 66437853) (lf 16386939738124) (lf 66437853) (lf 66437853)) (lf 201607))) (node (node (node (lf 10760713) (lf 202083) (lf 10760713) (lf 10760713)) (node (lf 8200149541) (lf 7892865451577374) (lf 8200149541) (lf 8200149541)) (node (lf 7473132551373956) (lf 28366102540) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 6489412817325690920) (lf 12116923801638) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 75283) (lf 13423693290526) (lf 75283) (lf 75283)) (node (lf 8386960926004366) (lf 8954169058195486) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 32132404879) (lf 8314937528044552) (lf 32132404879) (lf 32132404879)) (node (lf 121577) (lf 16378886649904) (lf 121577) (lf 121577))) (node (node (lf 25677344399) (lf 14595423774792) (lf 25677344399) (lf 25677344399)) (node (lf 8668436978558102) (lf 7261197895761964) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 31765077) (lf 22295890956) (lf 31765077) (lf 31765077)) (lf 33356411)) (node (node (lf 14105727527) (lf 6767377047903256) (lf 14105727527) (lf 14105727527)) (node (lf 8740691487) (lf 8954172279420982) (lf 8740691487) (lf 8740691487)) (node (lf 115297) (lf 6486038165872654) (lf 115297) (lf 115297)) (lf 197927))) (node (node (node (lf 3938827) (lf 218023) (lf 3938827) (lf 3938827)) (node (lf 16241464267940) (lf 6556271619103774) (lf 16241464267940) (lf 16241464267940)) (node (lf 14114132489) (lf 15348110221354) (lf 14114132489) (lf 14114132489)) (node (lf 62248619) (lf 8316590822030374) (lf 62248619) (lf 62248619))) (node (node (lf 76421) (lf 13770111881256) (lf 76421) (lf 76421)) (node (lf 25950509737) (lf 7893279110618152) (lf 25950509737) (lf 25950509737)) (node (lf 25469513) (lf 8597099701624840) (lf 25469513) (lf 25469513)) (node (lf 64874163) (lf 13081412925496) (lf 64874163) (lf 64874163))) (node (node (lf 18979) (lf 15421668114516) (lf 18979) (lf 18979)) (node (lf 50688695) (lf 6767929756511278) (lf 50688695) (lf 50688695)) (node (lf 56988313) (lf 23638073356) (lf 56988313) (lf 56988313)) (lf 13378667733366844)) (node (node (lf 22726658697) (lf 8949357889481752) (lf 22726658697) (lf 22726658697)) (node (lf 25954186911) (lf 8880231464079424) (lf 25954186911) (lf 25954186911)) (node (lf 117411) (lf 12664263700500) (lf 117411) (lf 117411)) (lf 210231))))) (node (node (node (node (node (lf 9739) (lf 198973) (lf 9739) (lf 9739)) (node (lf 24876765861) (lf 7894101596861464) (lf 24876765861) (lf 24876765861)) (node (lf 34276212383) (lf 8739768852584512) (lf 34276212383) (lf 34276212383)) (node (lf 120515) (lf 5992772710976548) (lf 120515) (lf 120515))) (node (node (lf 44899979) (lf 203659) (lf 44899979) (lf 44899979)) (node (lf 89647) (lf 8737702704864286) (lf 89647) (lf 89647)) (node (lf 28104298121) (lf 31730751548) (lf 28104298121) (lf 28104298121)) (node (lf 61707947) (lf 8390120662685734) (lf 61707947) (lf 61707947))) (node (node (lf 14433815) (lf 13424770706476) (lf 14433815) (lf 14433815)) (node (lf 91699) (lf 7471616398224424) (lf 91699) (lf 91699)) (node (lf 54894281) (lf 7331012052807688) (lf 54894281) (lf 54894281)) (node (lf 16808995413) (lf 16379960391736) (lf 16808995413) (lf 16808995413))) (node (node (lf 85667) (lf 17347424090208) (lf 85667) (lf 85667)) (node (lf 24878338713) (lf 7049679613228078) (lf 24878338713) (lf 24878338713)) (node (lf 63051) (lf 16241447165964) (lf 63051) (lf 63051)) (lf 17419646130396))) (node (node (node (lf 68101) (lf 214345) (lf 68101) (lf 68101)) (node (lf 5372023466279846922) (lf 8739488605966360) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8949980942916766) (lf 8881881805275208) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 26511909) (lf 6697147352768548) (lf 26511909) (lf 26511909))) (node (node (lf 27829018247) (lf 213375) (lf 27829018247) (lf 27829018247)) (node (lf 14910510607) (lf 7261196016713758) (lf 14910510607) (lf 14910510607)) (node (lf 54367883) (lf 5991119685426184) (lf 54367883) (lf 54367883)) (node (lf 66443949) (lf 8386547786739754) (lf 66443949) (lf 66443949))) (node (node (lf 14955017) (lf 13425310200886) (lf 14955017) (lf 14955017)) (node (lf 64317077) (lf 8880503120762920) (lf 64317077) (lf 64317077)) (node (lf 32940337861) (lf 8317823746088968) (lf 32940337861) (lf 32940337861)) (node (lf 33353271) (lf 16793889441852) (lf 33353271) (lf 33353271))) (node (node (lf 8033879178167428) (lf 8877339877325848) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 5660817894048289818) (lf 8880503926069294) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128667) (lf 31703726092) (lf 128667) (lf 128667)) (lf 66450145))) (node (node (node (lf 10231303) (lf 218455) (lf 10231303) (lf 10231303)) (node (lf 88621) (lf 8952244107526168) (lf 88621) (lf 88621)) (node (lf 35395) (lf 8953903038656608) (lf 35395) (lf 35395)) (node (lf 61197991) (lf 8177090014781476) (lf 61197991) (lf 61197991))) (node (node (lf 41487) (lf 14044985595928) (lf 41487) (lf 41487)) (node (lf 25681548967) (lf 7473264323501086) (lf 25681548967) (lf 25681548967)) (node (lf 15146256012484) (lf 7329637663262728) (lf 15146256012484) (lf 15146256012484)) (node (lf 62758575) (lf 8601227433662506) (lf 62758575) (lf 62758575))) (node (node (lf 49100435) (lf 13770118172736) (lf 49100435) (lf 49100435)) (node (lf 5588619561984091174) (lf 7893829403307052) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 126681) (lf 11704333781004) (lf 126681) (lf 126681)) (lf 13237654558650424)) (node (node (lf 8104935923207842) (lf 6767239608948760) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 21723960603692) (lf 7472855227863094) (lf 21723960603692) (lf 21723960603692)) (node (lf 66435789) (lf 6485213532145678) (lf 66435789) (lf 66435789)) (lf 203021))) (node (node (node (lf 27022135943) (lf 209257) (lf 27022135943) (lf 27022135943)) (node (lf 14642600461) (lf 6556134180149278) (lf 14642600461) (lf 14642600461)) (node (lf 20746823) (lf 31733897228) (lf 20746823) (lf 20746823)) (node (lf 33481412265) (lf 12666679619622) (lf 33481412265) (lf 33481412265))) (node (node (lf 76309) (lf 14044987168798) (lf 76309) (lf 76309)) (node (lf 17064495) (lf 7048716735240232) (lf 17064495) (lf 17064495)) (node (lf 8389164117101710) (lf 11700580406280) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 119505) (lf 8386960908909616) (lf 119505) (lf 119505))) (node (node (lf 7824008685366414) (lf 14595960645708) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8739122729) (lf 8950047768608812) (lf 8739122729) (lf 8739122729)) (node (lf 31765065) (lf 12117457523724) (lf 31765065) (lf 31765065)) (lf 66975475)) (node (node (lf 6587435529) (lf 7893276963134488) (lf 6587435529) (lf 6587435529)) (node (lf 17062196791) (lf 8950874281383994) (lf 17062196791) (lf 17062196791)) (node (lf 54885) (lf 12663458394126) (lf 54885) (lf 54885)) (lf 197931)))) (node (node (node (node (lf 69253) (lf 209815) (lf 69253) (lf 69253)) (node (lf 31317117577) (lf 7050088977301528) (lf 31317117577) (lf 31317117577)) (node (lf 25684696735) (lf 8739906291539008) (lf 25684696735) (lf 25684696735)) (node (lf 100003) (lf 7329778860313636) (lf 100003) (lf 100003))) (node (node (lf 13904191757451) (lf 215971) (lf 13904191757451) (lf 13904191757451)) (node (lf 14911036971) (lf 6767927609027614) (lf 14911036971) (lf 14911036971)) (node (lf 8177645701663940) (lf 11425696716808) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16805829165) (lf 6908254392180778) (lf 16805829165) (lf 16805829165))) (node (node (lf 41758355) (lf 14041901471788) (lf 41758355) (lf 41758355)) (node (lf 10774259677545490) (lf 7049678807921704) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 59089609) (lf 8597649457442824) (lf 59089609) (lf 59089609)) (node (lf 13097123769010260) (lf 8317005554812984) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 13566757381) (lf 5921852599843864) (lf 13566757381) (lf 13566757381)) (node (lf 50688665) (lf 8879266975478830) (lf 50688665) (lf 50688665)) (node (lf 113363) (lf 24711819276) (lf 113363) (lf 113363)) (lf 13449173914926142))) (node (node (node (lf 9705989) (lf 216397) (lf 9705989) (lf 9705989)) (node (lf 23533541003) (lf 7895338547451928) (lf 23533541003) (lf 23533541003)) (node (lf 17071677) (lf 8740320219015244) (lf 17071677) (lf 17071677)) (node (lf 61196965) (lf 12666411184164) (lf 61196965) (lf 61196965))) (node (node (lf 14179603649670) (lf 221567) (lf 14179603649670) (lf 14179603649670)) (node (lf 14914706959) (lf 8879677144858654) (lf 14914706959) (lf 14914706959)) (node (lf 14649955909) (lf 7328125834763272) (lf 14649955909) (lf 14649955909)) (node (lf 17074789935) (lf 14316489177130) (lf 17074789935) (lf 17074789935))) (node (node (lf 14868143221908) (lf 15419383005238) (lf 14868143221908) (lf 14868143221908)) (node (lf 64309909) (lf 8741140020903976) (lf 64309909) (lf 64309909)) (node (lf 7755433910044820) (lf 8390116636153864) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66973427) (lf 16248963387452) (lf 66973427) (lf 66973427))) (node (node (lf 5299825684777029154) (lf 6415121007530008) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 33738815147) (lf 8741140826210350) (lf 33738815147) (lf 33738815147)) (node (lf 25475661) (lf 16380765699084) (lf 25475661) (lf 25475661)) (lf 127713))) (node (node (node (lf 52236935) (lf 211297) (lf 52236935) (lf 52236935)) (node (lf 14642600491) (lf 6063278089326622) (lf 14642600491) (lf 14642600491)) (node (lf 100933) (lf 12662662262792) (lf 100933) (lf 100933)) (node (lf 8671741968485542) (lf 8390120394250276) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 21240329) (lf 15419375140888) (lf 21240329) (lf 21240329)) (node (lf 32123999887) (lf 7895889108576286) (lf 32123999887) (lf 32123999887)) (node (lf 16247379040964) (lf 8596275067897864) (lf 16247379040964) (lf 16247379040964)) (node (lf 122605) (lf 8175442357940272) (lf 122605) (lf 122605))) (node (node (lf 57750676) (lf 15418975371328) (lf 57750676) (lf 57750676)) (node (lf 24878343847) (lf 7049679344792620) (lf 24878343847) (lf 24878343847)) (node (lf 126663) (lf 13078728558604) (lf 126663) (lf 126663)) (lf 65399529)) (node (node (lf 86569) (lf 7470927055968280) (lf 86569) (lf 86569)) (node (lf 8740697655) (lf 8950873744513078) (lf 8740697655) (lf 8740697655)) (node (lf 48719) (lf 11426507803662) (lf 48719) (lf 48719)) (lf 206101))) (node (node (node (lf 27022144137) (lf 204141) (lf 27022144137) (lf 27022144137)) (node (lf 14645746189) (lf 7259821627168798) (lf 14645746189) (lf 14645746189)) (node (lf 60661447) (lf 28362962980) (lf 60661447) (lf 60661447)) (node (lf 65393321) (lf 13078997006374) (lf 65393321) (lf 65393321))) (node (node (lf 40184467) (lf 15419376713758) (lf 40184467) (lf 40184467)) (node (lf 10700453750265896) (lf 7893141671663656) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 21274189) (lf 6486037360566280) (lf 21274189) (lf 21274189)) (node (lf 16386971771056) (lf 8598479459878960) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 33311) (lf 17482178690124) (lf 33311) (lf 33311)) (node (lf 16255315497) (lf 8739766168229932) (lf 16255315497) (lf 16255315497)) (node (lf 56994505) (lf 13491852301324) (lf 56994505) (lf 56994505)) (lf 65918651)) (node (node (lf 14103628297) (lf 6556820569615384) (lf 14103628297) (lf 14103628297)) (node (lf 8470158879) (lf 8952248670928954) (lf 8470158879) (lf 8470158879)) (node (lf 58987) (lf 16236883769358) (lf 58987) (lf 58987)) (lf 216365)))) (node (node (node (node (lf 71303) (lf 222127) (lf 71303) (lf 71303)) (node (lf 8174891678910600) (lf 7894513913724952) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 34275684015) (lf 8741143242129472) (lf 34275684015) (lf 34275684015)) (node (lf 30724709) (lf 6204153822991396) (lf 30724709) (lf 30724709))) (node (node (lf 12336655) (lf 211325) (lf 12336655) (lf 12336655)) (node (lf 8468585999) (lf 8949358694788126) (lf 8468585999) (lf 8468585999)) (node (lf 8177645701663880) (lf 18269345800) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6561611424266754092) (lf 8385998030921770) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 48049799) (lf 13770113454126) (lf 48049799) (lf 48049799)) (node (lf 49112723) (lf 7050091124785192) (lf 49112723) (lf 49112723)) (node (lf 108227) (lf 16236078462984) (lf 108227) (lf 108227)) (node (lf 65399525) (lf 8601229312710712) (lf 65399525) (lf 65399525))) (node (node (lf 10280714512909316) (lf 6555171302161432) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 65368729) (lf 7894516866514990) (lf 65368729) (lf 65368729)) (node (lf 114379) (lf 15967641956364) (lf 114379) (lf 114379)) (lf 130813))) (node (node (node (lf 39129733) (lf 216399) (lf 39129733) (lf 39129733)) (node (lf 31586604683) (lf 7895475986406424) (lf 31586604683) (lf 31586604683)) (node (lf 17070649) (lf 8952251086848076) (lf 17070649) (lf 17070649)) (node (lf 64342725) (lf 13491047004196) (lf 64342725) (lf 64342725))) (node (node (lf 3938825) (lf 13423423281176) (lf 3938825) (lf 3938825)) (node (lf 23802500751) (lf 7895064474849310) (lf 23802500751) (lf 23802500751)) (node (lf 14649952781) (lf 7328538151626760) (lf 14649952781) (lf 14649952781)) (node (lf 66969323) (lf 16790399776810) (lf 66969323) (lf 66969323))) (node (node (lf 15482395) (lf 13770116599866) (lf 15482395) (lf 15482395)) (node (lf 32795871380) (lf 6415536008748076) (lf 32795871380) (lf 32795871380)) (node (lf 45639) (lf 12663457324044) (lf 45639) (lf 45639)) (node (lf 64868023) (lf 7331843934292030) (lf 64868023) (lf 64868023))) (node (node (lf 24607806119) (lf 7470652178059288) (lf 24607806119) (lf 24607806119)) (node (lf 17205419664554) (lf 6768205708162102) (lf 17205419664554) (lf 17205419664554)) (node (lf 32815693) (lf 15970863194124) (lf 32815693) (lf 32815693)) (lf 197891))) (node (node (node (lf 43855495) (lf 218465) (lf 43855495) (lf 43855495)) (node (lf 8199099917) (lf 6766965536346142) (lf 8199099917) (lf 8199099917)) (node (lf 5840189336935760900) (lf 28362950668) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 12674634408839240) (lf 8315216432485414) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 25097) (lf 17480959458328) (lf 25097) (lf 25097)) (node (lf 32128196239) (lf 8741138678726686) (lf 32128196239) (lf 32128196239)) (node (lf 6020121941324106766) (lf 6696456399899656) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 122577) (lf 14317294483504) (lf 122577) (lf 122577))) (node (node (lf 81439) (lf 17480969944128) (lf 81439) (lf 81439)) (node (lf 24608853655) (lf 8949635451745324) (lf 24608853655) (lf 24608853655)) (node (lf 111193) (lf 16377276024844) (lf 111193) (lf 111193)) (lf 33481405113)) (node (node (lf 14103629349) (lf 8948670694709272) (lf 14103629349) (lf 14103629349)) (node (lf 8740695599) (lf 8741141899952182) (lf 8740695599) (lf 8740695599)) (node (lf 114383) (lf 11701385712654) (lf 114383) (lf 114383)) (lf 204069))) (node (node (node (lf 13766483841670) (lf 203119) (lf 13766483841670) (lf 13766483841670)) (node (lf 31855040165) (lf 8878302755313694) (lf 31855040165) (lf 31855040165)) (node (lf 14114132549) (lf 16247770109988) (lf 14114132549) (lf 14114132549)) (node (lf 29153899) (lf 16240104994854) (lf 29153899) (lf 29153899))) (node (node (lf 55915157) (lf 17480961031198) (lf 55915157) (lf 55915157)) (node (lf 25950510761) (lf 6415535471877160) (lf 25950510761) (lf 25950510761)) (node (lf 13040392777) (lf 7330462296989704) (lf 13040392777) (lf 13040392777)) (node (lf 64875251) (lf 8390122004863024) (lf 64875251) (lf 64875251))) (node (node (lf 49689) (lf 17344989535299) (lf 49689) (lf 49689)) (node (lf 16257413657) (lf 8881878047178796) (lf 16257413657) (lf 16257413657)) (node (lf 65389273) (lf 16378081334284) (lf 65389273) (lf 65389273)) (lf 16805837373)) (node (node (lf 14107824649) (lf 7893826718952472) (lf 14107824649) (lf 14107824649)) (node (lf 5730834862954798110) (lf 7472856570040384) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 120549) (lf 11702191019028) (lf 120549) (lf 120549)) (lf 199987)))) (node (node (node (node (lf 75403) (lf 204101) (lf 75403) (lf 75403)) (node (lf 87595) (lf 7191376222523416) (lf 87595) (lf 87595)) (node (lf 8950050334534830) (lf 7473132521691208) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 28625477) (lf 8174478674646052) (lf 28625477) (lf 28625477))) (node (node (lf 23529856651) (lf 217469) (lf 23529856651) (lf 23529856651)) (node (lf 6319525391) (lf 8879264827995166) (lf 6319525391) (lf 6319525391)) (node (lf 54368971) (lf 15961199482888) (lf 54368971) (lf 54368971)) (node (lf 66444005) (lf 6908804147998762) (lf 66444005) (lf 66444005))) (node (node (lf 14955031) (lf 15419380908078) (lf 14955031) (lf 14955031)) (node (lf 48588437) (lf 8738940997632040) (lf 48588437) (lf 48588437)) (node (lf 15725791765) (lf 8316586795498504) (lf 15725791765) (lf 15725791765)) (node (lf 8883537143515348) (lf 16793084132412) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 60117669) (lf 7258858749180952) (lf 60117669) (lf 60117669)) (node (lf 8471737907) (lf 8880229048160302) (lf 8471737907) (lf 8471737907)) (node (lf 128723) (lf 25517651980) (lf 128723) (lf 128723)) (lf 130785))) (node (node (node (lf 51718789) (lf 217429) (lf 51718789) (lf 51718789)) (node (lf 8245948290520738) (lf 8881050729097240) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 50691769) (lf 8741145926484052) (lf 50691769) (lf 50691769)) (node (lf 29151847) (lf 16377276037156) (lf 29151847) (lf 29151847))) (node (node (lf 7689) (lf 12803740038168) (lf 7689) (lf 7689)) (node (lf 32124526247) (lf 7895339352758302) (lf 32124526247) (lf 32124526247)) (node (lf 5984586550283113484) (lf 6274106492733448) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62770895) (lf 8317828309491754) (lf 62770895) (lf 62770895))) (node (node (lf 95899) (lf 15419384053818) (lf 95899) (lf 95899)) (node (lf 7664854567) (lf 6556823253969964) (lf 7664854567) (lf 7664854567)) (node (lf 6165082517612825622) (lf 16236883745804) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 13237654830239832) (lf 8601230118017086) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 31052354215) (lf 8948395816800280) (lf 31052354215) (lf 31052354215)) (node (lf 8740173357) (lf 7261199237939254) (lf 8740173357) (lf 8740173357)) (node (lf 115421) (lf 16799258171404) (lf 115421) (lf 115421)) (lf 203659))) (node (node (node (lf 19149321) (lf 209251) (lf 19149321) (lf 19149321)) (node (lf 6588484109) (lf 8737290388000798) (lf 6588484109) (lf 6588484109)) (node (lf 8036082504795268) (lf 29976715276) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 65393383) (lf 6697147621204006) (lf 65393383) (lf 65393383))) (node (node (lf 13380115) (lf 12528863702046) (lf 13380115) (lf 13380115)) (node (lf 8386960926002318) (lf 6133923054114856) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 8389164252632262) (lf 8385306272746504) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 62247633) (lf 16791205083184) (lf 62247633) (lf 62247633))) (node (node (lf 15277104901262) (lf 15420057501768) (lf 15277104901262) (lf 15277104901262)) (node (lf 8668024526163094) (lf 7472304129867820) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 23374361) (lf 13078996995084) (lf 23374361) (lf 23374361)) (lf 32831035)) (node (node (lf 7661178377) (lf 7048852026711064) (lf 7661178377) (lf 7661178377)) (node (lf 17062723119) (lf 7894518477127738) (lf 17062723119) (lf 17062723119)) (node (lf 12391577405141072) (lf 12113702576142) (lf 12391577405141072) (lf 12391577405141072)) (lf 200999))) (node (node (node (lf 7084555) (lf 199029) (lf 7084555) (lf 7084555)) (node (lf 16241464267940) (lf 6767377853209630) (lf 16241464267940) (lf 16241464267940)) (node (lf 5911824443228325896) (lf 29975148586) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65920747) (lf 8177090283216934) (lf 65920747) (lf 65920747))) (node (node (lf 55913093) (lf 15419379335208) (lf 55913093) (lf 55913093)) (node (lf 46488233) (lf 8948810281147432) (lf 46488233) (lf 46488233)) (node (lf 28105874121) (lf 6486174799520776) (lf 28105874121) (lf 28105874121)) (node (lf 65922739) (lf 13493731358776) (lf 65922739) (lf 65922739))) (node (node (lf 20003) (lf 17070935568468) (lf 20003) (lf 20003)) (node (lf 48590505) (lf 7893829671742510) (lf 48590505) (lf 48590505)) (node (lf 65385113) (lf 13080339177484) (lf 65385113) (lf 65385113)) (lf 13378667731269692)) (node (node (lf 23800925833) (lf 6768201681630232) (lf 23800925833) (lf 23800925833)) (node (lf 34276212411) (lf 8950600208781376) (lf 34276212411) (lf 34276212411)) (node (lf 120551) (lf 13076581087252) (lf 120551) (lf 120551)) (lf 214327))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e384de12b9a4e6748cfa159848105ac16a689461b06f8611154c53a15499d105ac16a68d8cba695861a1cf8d2d186c30a0d099b205a9a3618699d215490d268388561a08cba69582fe64e8be23dd857215b9a526578c86023836a3ee8f72403878e1379f392f8d9b20d090d2683816a68d868232e9a5631c82fe5b4996e0c28022043834e657839e105864a0239a4a680893206f8be13ddc30a11e9efa192827e1dc455314385561549f1d186c3424349a0e05a9a3621599b20bf853a1d0861a64e4be35b78611186c10212b878e1119f42403416b32e9a563729a26693816a67484b233c99b20bf96d265b83424349a0e1929a0206f867e1d186123fc8f7e3f584771a8845105accba6958dca6898c7266c82fe5b4996e0d090d2683830a15a84760d3839e105864a6929a0206f867e05a80f6043995e64e808e01689323ef8f7a3dd8fee0068be2186416b65b9a0206f8c820bf98a662a848211e8c0e3438d061ce875a69486123fb8f7a3ef835e24c855a021995e01281ca2a882ba26f816911dda4e0c28022020848264e9a422648d0625b84de11d9a51387de8e0744d2f1929a0132ed9b25b4996e0d08e066898cba69284163589a4228f8dc25b54cbb6898cba3ba9f3932ec3424349a0e39e8c2e5b4996e0f08c8234b8cba23990d6387910a3e08f9e4405f4b224808231d88bd440c34243496d265b993a0169e8e07650d728e8a3e6908e13224808231d88c134bc3424349a0e39e8c2e5b4996e4318f7a43591023878e1228e8a3e2f79a42224808231d88c62569a263729a4e34b84de64e5f473ee8f724308cb15b5d93a69098a6693899225b84de5b58b8a29a5f434498fcd7cfcdd269256d35b49f3b3729a4d5b7cfbe44a8fed5b4d93a5b499d201e83424349a0e191865e6899a0269584de3ba83063798c3a5b78d620e783f210599b2692867e39e8e1243f8f723ee8fea24c800a18656df6959a0234583424349a0e0c29a42264896e7ce834e0fc841666c9a4a19f8e7a5a196de39686be2a48eb17cec3424349a0e0c28bea2fb8c5e0cf9a4a57483c266c85667cdc3927ccc02e12056d304084b65b49a25267ca921b049932678b222645f232be892d59edee60a9434359e9a4231d84f26939a2664e84e667483420408cf212396d265b8f96680864a6958c3a6958eea65b805a0408cf212398a67c89f2734b81264388f934268f917c8c89225688be23196e32b796db2e28a613e5c05a22481020c0874606f84523f38f723e28f9604981d62568a3a23156d333c830219486461979a0e6809a561d18c3a3ba8de61148fce3f58f723df900e43f8ff21e48e121b5861559ed93a13999d204084f26938cf20c09a261238c3e25b806259e9a021d18452487d21e3f3567b018888e191864a65b9a5628f812622b8f8e40ed10e40e521f3dc9f25434c40e0c28d6269090d2008804e01e996e18e86566809a56689830606f8de628f81d63e58f723fa861e1ce87461cf99d268d856a11e521b04084b604950d31038d62690830a0d3865218e86562fb8c2631a996e6809a566899a4e06f8a3e0c18de63ba8e1a43f8f723fa861e1ce87461cf99d268d856a11f4d630c2808231d834d1a8c10264e447759e921e150855a674995e11d810e11e44773419a5233e9a4e3438d0a33a98a662a847259e847666c9f2215599ee68d87521d69a022d48d621a89685358d21a19f835668395d2103998e3108d2a0c989a3436910e3ea46a31fc88165ad94da0b98b7e5b644773418d0e11c967a5b484766948cfa6938cea2ff921e029839a0e486a268d853267b83f2100998e6928c4231f8d2a43486063dc815e5ad90ea26887be35846a31a887f26899a0e21b96b55b4da5262a995e271855e5b49a36357813a5b888265365f2f31080660cb5f2b343811a1215f273e281257c8d9b248785c259e8512149852a7c7d95e694810e34184817c6cd2a3f391264345f1764e817665741672dc8ada2f14163058802e059535f1ba86d61bb935d7c4c6de1bc93e1022c08a32083617c3c34207e86717c2c11a2d44c5737d8c5638f5f070438cfa122505343e9051144d9b267b851267459930ee83a26645f032ea8a0224f89c17aec2720af491b2eb9eb9242c91a2428aa97bfc75218d8c0a1225efb34284817bdc77a7bccede3b68c217a9dea60b39eef0a1804924ccc820d9492724c8a8a2495eeb2248a5a31b88c5340c50e04b9ee933fcd0233f8b517bad32604d933d7b9c27609e80497b8cafa0995edf4289edb44d90757b5c2860475ed324e89757b3c94e2735ecb1c981f60985ec72eb88d224f89fe2705ec33b29ebf11687757aec8d22725eb724f89897acd9a267783c267c5eaf34184891dbce6a211426b11e848209f8d0a3438b51095c26a2a482551dac76e2d387697aaccf23495ea708782820b35ea316a83997a7c28a0b05e9b2b586e23a15e977a582f60b795ad7a5d55a0b8982d7a4c2720b05e8f65b82466835e8b0c0854a1d08449) (ReplayFast.packedGroup 6 0x1e49a4d101c2fa124810a1118fd64438faa0cb401367b8522004873a101850e3f099d21469ea2006998e3248c8e6949a4a30d9fad3f0d9ee1488012101850e7ec44071ce869e0c5801a663851a0e2839a1018c926929a5230d9fae67487526899a3612e85323f05faf006998e0be84921479f9f33d9f8f4408449146c73a006998e029995e6899f9e3e88faa449910e3f390127e399d2146810a7df5f8f006998e12e9f8d440cfd64438faa0c94013148869e67b8316006998e0be8fe67eb91027ed9f8a12299d27f08c023788df60e6838e69580a61018c4a6579a4a04283263e891263f390b611380127f2ccf26949fc73679a4d7f0dfae0c5869e7ed848a6749f8a3f9863600c9a260e2839a7e7871a31e8c923e89a524498cf643a8fc23599a367efcf1220f5fb70c58bfe302839a00c8635440d9ee148869e3f99fc27ef80a66579a267e78fa24498fce4409fb66745fc367b85227eb869e3f98316006998e0be8bfe3239f8a6929fb630d99d20c99a263f08fa268d91261688fce657910304291017efd9ee148869e3f99fb66749ea37a89a25004ccf631f80117a8c01a66384921a783167e78fa24498fce440810a6579ea21689fbb6949a367a2ccf67a25fb767b85221a78fe67ecc01a663858e68d9a2612e8fc37e7885a177cfa63f085dd7ebc69e3f9831600b803e03d86363009a260e69f9e3e891263f391027ead9d21649f15440c01a66384ba0be844e7df8cf61d091026944fe70c5850e3f99f7300b803e0e68c0218d4fe714383163f9839a00c80a618d995e302851a7dc4fe71438bfe324848a694851e674452367b831666c8fe61438526144852a148995e6949a360438d061d484893f9d9ee3f991263e89a267e7c01a66384ba7e786426955fa7006998e7e8c05e64e5f9f0be8c4a0c94fe766c99ee0c5801a66382fa18f864265b9a26695806612e83223ea910e4369fa23f999d27e78d9e6948c8633d9f697e7c01a6638c4a67b84ba6938eea7aa4fe7006998e0be99ee68984ba01983223ea910e4368c4a3f98d0633e9f537d49fa93f9c01a66382fa67b9a2612e80660c88fa644a8fe664e8176657810e1219fa67e79a357eada4e6948cee3495fa700699ee142817665785967c15fa3006998e0be99ee12e996e01983223ea910e40499b21ce9f927e399d17e7c85a1775f9b006998e7e5c4be64e5f933f38fba11284462f580060d85f8f1ce875268d885a1e347931ce801a66382fa05a99d21d49a36689885a3ba87917e2c01a663848e12484866745f873ea9f8344390121e35f7f0be84921115f7312299d13dfc102006998e01782fa3e88f7e1138bce0cb4f7f3e8801a663805e68d82fa3f58f7e3fc9f7266c832e0c88bd231283a66959a0e68987421909a021a186157ddcade2aa5f733e8801a663805e68d9f726929f766808c8e0c3801a66382fa0cb8c263108c4a3139a4e6959a4237d88927decd3a3085f777dc9a4a323830e3e8801a663805e0be874a0cb83222f48c423128c4e0e786161879a4e6959a4219d81be0e5996e0078d527ba5f733e8801a663805e0be8c360cb5f6f02c83950a4c07e7ba401311380122f9428f0a4828e0125f6b0c08fba3f383627d9c0061135f630b486f57d7da5216b995d7d6ccf66945f577a386f57d4ceea6935f4f16480a61208bfe0e65f3b1ce878e6895f1b14396d60239a367c683617cdcb963c35f1f0bf850e0d783621a1808e68d85966575f1b321859a69456d714382fe1a0835e0d68c860239a52167995d5b4c88e3118a3e22b521f4498fe9442c7421e350ff25690fd440c5a668d401b64e801a06899ed43fca3a28f90e72319a41435c0aa2aa50d322488c53dcccf20c0810225b8f7142fc0a60e44fc344a8fe53e7da52657810e7ab4f870e2838e00b8bfe1224f7b3239a493dcdf1a1134f6f487844d385cf864394d2f4498fb9186cf7e3f043432f98f8642f416b33c8449021d9d267b851214586a668d401b0d0830a05a83f23e099d20219a3615d801a0d3801e0e286a6680861a2f8c746689461b0d0816a3e099d20fc808668d85760c2801a0d3801e0e48c926948cf60e286a6680993a04086763e796d265b861a3fc9a263df84ae3f58451021c16a3e78be1006d6d265b8c72695834205a83f23588c5e24990d64349a0e6928e7a3098bea3e099d23e79a4201a888e0c2838e0e48086029995e0428f723de9a361a99a0206f8de60068e1634b8f6d3dcc6765b4996e31c9a560d0816a0fc8d62317892643590d26839a4a39e8c263e78be268d86a63dc4f830fc830a1598f820d38bea2fb9f353e7c3f20d0830a0c083066749a021598f820d38bea2fb838e1888f753e0c01e00883922ff84813dec7426894f77159847d3dcda02379861a3858fea34bd12643f4be35b4996e0d0816a0fc8d626908be26958a3e6898dca5b54cbb3709a492f8c16a0fc96d265b83424349a0e0c28c720d38022192993a6809a2606f873e19e88561848fea3dc900e)) (q (ReplayFast.packedGroup 6 0x8810e1f486ae7a994d13e3c4a664e48c733e8f7522ac39e10099b2689831600985520049a0e1a0801a66382fa3148f7e3e891263ee88aa0d799d232196d66948d0611f41bb68d88c60049a0e006998e0f69a4a06e8dc26934e1b2e4898d231da3600988c66749a26314874257148c768d88c6322cc5268948c7009801268383162319fd23ee8bcb4498fa23df48c756f847a11f855200b8bfe0e499b11e4cc921a8d95e0d9c0a60e641bb006998e31080260049a0e0c582fa0e783a666c8c8e3de995e06e83666748cf204285461138fd64438faa148dfa20cb4367159847a00b839106ec01a7ec998d00cc3161a98c8e10085760e34027123801a66382fa689803267484ea693993a310805e0cb8faa44390da36c9a5233b80261489a55009cdf6006998e0be848e0049a0e689803267484ea6938c4264e805e0cb8fae43c8f9a00982320c583661a8885668d875206e436737d801a66382fa123803267484ea6938c4264e805e0cb8fae43c8f9a00982320c5873a06ec64e65b836607481ba18d46a300c99d2006998e0be848e68984ea6938c4264e805e7e1832d11dccf622f4033004803266c84761508e1911dc48e683801a66383a63df8fa24498fce0be869e075c6a211340330049a0e006998e689848e0c582fa17f80320f69a4a3238f7a075995e68d810a1518bc900cc02608c848e3df8fa23e9912644a8fce401847600c857615f9fb900cc316006998e0be8f8e0e380320298c0232486366579a521ce810a33d854e11546f7694995e1aaccf6153810a11344770049a0e19d86a61bd885668d40270c588c666c8792029857a3228026674848e0049a0e6898f7e3ea910e40484760e686a668d885644244770298f8e32280123df8fae43c8f9a3e891263f38c020df8c926948cf61aa8316006998e0be86361ce84753e3cc8a3df8fa24498fce0c583920e28c921a99fb93dec57a323840242f4c8b0049a0e0c5801a663839e0f68f7a0e4479323199b200999d26578792151854e68d9a5232485fe075479300999d2042848e006998e0be8c8a3df8fa24498fce1e44f7f006998e0be8f8d322c012683801a6639a2623199b200999d212382fa0e783da6928c8e0759a362f2c7421118fce4498f7e64e48c700999d21238012683801a66383a64058c8a657853f023853e0be90e60d88bca2f5832642688c5439c2fa3ee8fbe449912a3e88fd20c98bce2315017006998e0e9848e0be9a361a09a2622a91263e88f8f7e98321387cdaa6924c8b16086023228e1b36c9a51322c012683801a66383a600999d21238cf615088be4498fa232293ba21b9a25322c012006998e0be9e8e0c9864e7e24a4f0288aa91d5d0f240542b71d582b620e48c7042853e11348bf15088bd1aac1ba07186a922fcc867da46ab006998e65b806638741d70c585761a9838d009c48e0049a0e0c5801a66382fa13a9a26693993a310805e0cb8fa23ea8fae449910e43c8fba4368f9a7f39fd27f6996e1aa836618d803e009804606e848a0758bee33a8a3a34a895a25b90e51aac01a66382fa310805e0cb8fae43c91063ea910e3e383162fc8c0a3058de237d848a695802203d8eea38690fe049436719d993a006998e0be848e13a9a4e310805e0049a0e0cb8faa4438f8e3e891263ee831662998aa0d9802201080f611b812619c895a25b9a4231b88c622f8c222938c7a39b88d624b8aaa3238c8a1aa99b26949fd668d436719d993a6898012683801a66382fa12384ea6938c42017832e3e891263ee9fd23eb90f23e68fa644a90060c59eae694836668d88567d583da7cf5f570049f56683436719d996e006998e017801268382fa1a999b20e98c860d9800a3875fdf3ea910e4368d257f6c01a66382fa12384ea6938c4264e805e689832e3ea910e436864e1019a557bfc3161a986367bf8c0200b83997f5c2fa0e985560d75fd3006998e159856a66c9a360e996d57f3c01a66382fa310805e0049a0e0cb8faa44390121ce875268d88561e348ab3ee8fce22a5e8b006998e12882fa7a28446694810a162995d7f0cbd60da48af223896e22b5fb31359a25426df423e8504342690417ebc01a66384d26895f8b3129a557d4cd2e3e85ea30be832d3f0c8d624b4eaf0eb99b1314c01a314998d004c01a6639a260048c531349939242c08e0da48ab14e874211284462f580060da4793113869f33c8cf66938da269445233ba8d25101c01a6638c4a1014013004863e65b9a261909a56006998e0be8c4a019832e3ea910e436840736c8dca7d440130c5801a66382fa62998aa67b80120e783a20f499b2692869e323839600b803202c80ae101863618f86422fc8c0a37e996e6959f8a2aa8066312832e3ab8fb2339909a239890a4109a42146c88e28f88a9101d9ee006998e00483a266c839e1a783160f49a4a3238396029995e00e838e14382fa1ce863218f864265b9a266958066312840612e99d20cb84723e88faa30891264438c523f39012) (ReplayFast.packedGroup 6 0x1158fd6370910e6938faa12a808506ec1ba694857e66c8c8238741bb2f6802668d850e0049a02006998e0be8c8666c856615e99d2657874a04284563f5910e3fc861505ac02668d850e0049a02006998e0be857215f858a67499b2657816a1a1808e3f5861a0da403306e9a4e0099a361438012680801a663803244a8fa63f48fee05a99d207582b71cf9a25075c01a6639fb20049a020099a3615999b21a1801a66382fa18480020cb416b0be874a12a816900cdf3e3ef81ba693801a66381d66839a2600c8066196996d075c02668d850e0049a02006998e0be9fd20f699d21d284aa440816906edfa63709a4a68980330099a360049a02006998e0be803212899d215b856665799b202386860eb89327d4832900cc012680801a663802668d873e14382fa0cb8fa24498fba3f3844a11199d266c856e1a1890a65740070da80061154027006998e00999d23e38031009c026006998e15a858e67b83a266c4033009801a66382fa00c910e3f5854667b83a266c85a616886f5021c01a66382fa06e403300c8faa02141bb1969f2e65b4087006998e0be852100ccff20049a02006998e0be8bd200c996e06f8be21874033006998e3129a563139a42009831e2f3850e0be807e7ba895a64e81023db4027006998e0be802666c857616385a616899ee6749a5265784921aa8fd64438faa3df402700c8026674801a6638f7e14f8fa2657912616b8476694403300999d20068f8e66340270049a02006998e15a859a67b9a523219f1e3ee91263e89f963df4013006998e0be8012683802667b83ca07580863e891263ee81ba66c80320ad9a360d999d21659f1a65743670ad9a3600c81ba66c81d60218fa24498012683801a663802667b83ca11d853e7d742b700c850e06e99b207580863e891263f38fba0049a0e006998e00999ee0f282fa1a096d60d7835a6748bd67d940330049a0e006998e00999ee0f281ba10981d600c851213d95bd00cc51665781ba66c803207580863e8912643a8fba0049a0e006998e00999ee0f283160be83660439a361229eae33a9a5214a8c86101835e359885219d9fbd06ec03207580863e891263f3802667b80120c5801a66382fa06e9a361a98fe61479fb615482b6122995e674810a1aa9fca113451f06e9a3607580863e891263f3801a66382fa16385a616886f667442b702982b610e8389075c0267e699ed06ec1ba07599d2164995e145d93a009817667b41d706e850e00999ee006998e12480863e891263f381d616a9f15075d9ee006998e12482fa6948cf607541bb00999ee0d999d214580126838862006998e12483ca06e43670049a0e00999ee21883667c5840700c8012683801a663802667b83ca0c5810e11e848e06e436700c802667b831614c852e3e740330049a0e006998e00999ee1ce803268d886268984ba7e180850adcc8e0d941bb17780870049a0e006998e00999ee0f28f7d00cc73a0049a0e006998e00999ee0f282fa1d499d21248f7e3e891263f38032694851e33d844900cc012683801a663802667b83ca67484923df8fa244982fa00c850e1699f9266c40330049a0e006998e00999ee67484920f28f7e3e891263f3803233c9fc500cc02667b801a66399d212483160be8452112810a14480861e44027006998e64e805e00c81ba0be80261ce87527eb99d20c881023e891263f3869e114402700c9a263148f7e3e891263ee80260ad99d1009c03206e80260c5801a66382fa15a847a11f803e0438c0a34186367bf995e694867666c855a02383590adc1ba22080326898c523df8faa44390da3e891263f3801a66382fa151840636c9a56694864e33d88be1aa99b265786a60ad8295157c1162d445471619f5a15145530c59f71151c01a66382fa1438582113810a657403306e8012683801a66383a60f699b200c9a4906ecc8a06e444714385667a299d106ec1ba188854621481ba1ce84460e78551111c54621481ba1ce8446154da267e18f7d111c73a0049a0e0c5801a66383a60f699b26928c8e0e3856667484463f3912640388527ce454768d80260049a0e0c5801a66398a662a85461549a26215968257286da1a086de0f6938e66c96c66928afe323839602c80ae3a58aa9111c0126838316006998e0be83a60f699b26928c8e3de838e657850e0428445154c62206e454706e873a68d80260c5801a66382fa0e7855e674854666c85522f29f91151c39e15799d206e873a006998e0be84026928c36151850e15f9f9e6944547006998e6928c3615799d206e8026188873a68d8316006998e0be85460e68c926948cf61529f8d151da360049a0e029995e15196762159a25157c1ba68d80260049a0e0c598aa1d99a262158f7e3e8862244996823ee86827f499b259d87e25b386ae6948f2a1578c961a846af3248d067cc839906eda360098012683831600698aa06e839e22a843268988563148f7e3e891263ee86065a692161d099d27f48f7611e96767ed802e))) (q (q (ReplayFast.packedGroup 6 0x447904d34ccd3e34c8c213a2ce8a444901b4528ba24518f193fcd10e3fc50173b08ba21f38e4e3c6500f1b790073928e89400ccaa03088a22414fff3f890453fec93e2654a472898a453fdc30a1994fef199866a01e834d1d9c8d21d94feb42c90813f9da5a66683ae66f4fe345290653f6ceca16b452f0c4852d3eac7e23ea4fd732a8ace03088ce27989013f4dca26e6854e73240332098bb200c4fcf2ed80313f1cbb67a74fbb73083ee7ac4fab0d586993e9d0fa3f84f9f3a186b71ad91312f6cbda3a14f8f07881fa0124f7f2ed822a0a282cd3decb863c34f772d289991add13644546b31ac8aa61ad48632188e7d3d6c1ee0868f472b9825d368cb262ca877133dca263838a49314ce3a298431f2ed831d313caf222ac21a1c088a9184c6221c08669115c61257784563d995c9115c4563144bdb7b69115184ccf6115c4562f295ca2f686125778b7e3a546131158bca184493339182b514cca2a5b84457115949e14c82d24d548bf28988a229046f72df82a1113ceba113453314c95de2df8f7515fd14a3fe4533115949e0b6935607a82aa115949e0b693562ca8531115cc4e11595ea15f8f46577457f313845657a86f608488bd115cda222f8f5a5798b6224c95e22b18eba2e88bb65708e4a0849e921e68f1a451914a41c909e2ef827215f95da2e2845515fcf5a5798b6224c95e2383857d3ddc1ea0aa4f5b3138f763d695dd3ddcece33d4f6f07a8ed309f8c893b3cb9615d4e9709c8475399c51e4444e57452908629f4e1f3978e663084da35778d7b2df857533dc2e25274ceb183869132eca2a5b64c9b40b9029325c1ea322cb960a74c4f5728c4e314c2de5274c4f57095ca2ed86125778b7e0ba93562bc82122f19eba04a8f5257989d23cf8a122868a1e57a95d657495ce2e88eba233893a14489ae2f8d1562f7d0fa41b4bdb0ba93552f5c71e0954bd32ed88267a7493324c8f5e5774bcf1fc88892f2c27216249333d88611242ca322d448bf0bb935522ac1ea097486329d8901216cbb621640172ed880600580920b240172ed880616280160a08049216c7fa7a747ef4478ffd1e4ce563948c211d9cd8626f46f72ec880e7a446af3b48ece30846ab28c8ece38046a32ec8ed62098f291a7ca2a29840f342c90ad03bc0ee00780f119ece2238b8c21186c6221da46130bd95c9177cebe1e08ef916bc6221dc45a735b8d7a308459b2bf825d15fcab22898a4a073857d162cbb6201822a0b045872bf816515fc2720a78b9227d95d115dc2720a845472df829d14fd02e400453307a829506ec1ba41d452f33e8481148d09e147d14a4514517396822a18887061ae45132e88e4e1ed8f1911dc1ea0a7445707b829d113cba239387e63c6444b39387b60ad44471cb825d101c1e607780490f2c8d224b43a344d91310d9d07a3be911e44e435b41d832f44d90490cad11e41e431f205822a7a742b72e88eba0218f1a075d13206ed136453416b084825d059c21a097410b42b90b244840873ae8ef900cc2127a740272ea8165005c2860b0400b3268c962aa40070c38c9a7db4003006998e00199ee7e5801600199ee1438012680801a66382fa00299b20009a4a0f48f7e3e891263f38fea009861e0039f7e7ea402700199ee006998e0009a4a0f48f7e3e891263f3800a66c801614382fa2f7844a7ea400302180326838016042996e0098012680801a66382fa06e861e000832e312816906ec0126808de605ac65a695402700199ee0099a36689885a0059f823fc410b021801a66382fa7cb8dba69340870099a3600199ee689885a0059f8500cc02668d800667b9a2621680161438012680801a663867a0f28f7e3e88fa6449912a40690067d887ed002c00667b801a66383a20049a020099a361a1801614382fa3df8fa24498fba3fa835a0028611005c02668d8012680874a674801616480067c599ed005c02668d8012680874a674800667b850e006998e0be99b21a183a2005995e1679a52321835e3ee91263e8993a006998e0e884be3df401700199ee006998e66c83a20049a020099a361a1850e0be808e0d68fba4498fa27e68f7d001c02668d801268082b60049a0200c9a56379801a6638c4a14382fa05a99d200199b215f857a0219a52657810a1158fd64438faa3fc90ba1878002005832e2f984aa31f81b9001c16a674801268080326958de6006998e0099a3614382fa1a186163fd90f23f18fda075995e1629a5233d8c8600141d7042808e7f0845505ac01268080326958de6006998e0099a3614382fa15b856615c995e66c9a521a1808e32186165b7836900cc01a663816a00c8c4230d81bb32e9a4d05acbd606e9a5205a8da269341bb0049a020099a360ad850e006998e0be808666c8bd60049a020099a361a18cf6674856e657808e0da8fbe44a8fee2f78615021c56615f9f5a67440330099a361438012680801a66382fa00c81ba1a1867a66c9a0e159857e15e99d2694995e1d28c7e0429a4a) (ReplayFast.packedGroup 6 0x484cb0e25f4e533948e0140acb4a265500f23390f9035defe0354c8b2d68ab227b88a266449072308c66265425f0b3814704f814601240d703596b25b096be2d68ab2452825e40a96b627b88a22e690a24299eda42d8d3e2908e0648496c6403825602d890632a8e7a11580d222e9e1a3718b9632252133d2825d40ac25e03596b25b08d4a2e3902a27489e23fe96b940ac25e2e38d4a03596b25b096be2d68ab24528b9a42890a67b690b634f902a290889e7ad96ba2338f4a5b19f1609580b62408caa11580d20318b8e484921659e502b0978b8e3528e06322d02a322500f45287261c084565a0858732a900d097c0d65ac96c25af8b5a2ac96ca16196b627b88a22e6909e428851e7b6825e29045875b082e27c1425f4528e0e5b18afe161872e09796823cc82125b3844e5345f1b3b28f0d7adca067ad48630308caa2185f1745286ca3a38e8632a8e4a115870e5a05f075349efe5b8cb924394cd739396e1111ccd6308425b31d90d1035d6c2452825a03580ca11181ea48492167c159d308495cd111d14a07a96ca45296c209680de1158afa5af8b5a2ac99d25ad89f611196c63838b9a42990b641b88aa5a044474528afa0b894d20848445315c6623158671674d212485914a03580ca67450ab2f790a97c4c212099425b45281ea4528afa09682120b894d17c1dee63225eff07a91497bec09a10a5eeb20c82c14e3c0e601b8299452d14a4e382d23b394d17b7cbda2925ecb2e582a1452d38e5b282ee0b496c25348b7e09c914a27480262f196be3d78f3e2a48aae2da96c65b382c23839ec9452d38e0bb96c22df914a2ab8ad22f18a1e5ac514b4e382d253482720bb96c22df96ca4d596b245296be7b3c2020a6514b4e380be0bb96c23d796c60b494d22da8e0e4528bc63cf8a925b382c27b2ceba391879a3c6914e4549eda42d8a4a0918e857aec2022975eb32909eaf41d8ef1423d08e4555ea705295cd452ca1a28496b65ae88a2233914a2905e8b2839e897a7c0925735e9b02480e57a4ce6218a8e017a3cb0e3c55b9b30891232528d7226f508f2f789b129fce463ae8a7e423915244e91226e64cff3ae8e463c549bb0a282cd189cc0238f435b241835a29042230888625255ccfe26e8955401c6e24015e8b23489c1732c8ce26b5ca32278a4142cc22e42c5b9b3c58e7e3bc8d5a695cca23458ddd694ceba3bc5a037b78a41674cb9259e59bf2f889a966cd05e41f599b26d8be23c7513744d95cd664ca467b690a22e6598f0808e3d65bc21e01258ab39196e33ae8f195b7c2be0a2883d5b6ca92573462718981c95b5c93e26f56d32bb969b2df8bc559dc20257855eb09f829d579cb5a3838b9a7b78a49578c2722e28299577c21e072514b0d688fd44dc12a26b512b29a9f4a19c51273b08f19004c0120068665447c36e1b0511b383871543ec93a26a50f718886b10cfcc5a22d433b0cf833a43450f3234891d43ac09e2aa50cf3818d163bc50b30888049005c22a005426b0c48269400cab64004fab3938fa93dcc4b63dc47672838765231c30e2314f870c48f852efc3127d348af30f88ad2e7c6ea7c448a70ed9991022c3c602246172b99ec90c1c306185461f0c1861d0d8c2fe0d8436b0bf83690d7c2fe0d744530c084510c9c88e22942fb0be832526bcb9e26b4a4b2898a49290ca262904b9b2e68bbd3c6cba23c64f1f2e88f1d3c5cba23c54f272e88f2526dcb9e26d49ab2e789a926ccb9e26c43230be8321423d0b2423503744a9035417d0fa4174fdf43e8fdd29fd11e29f50b74479119422d136422505b44d9059402d14a402501f40790f5425d01e4334f9b43c8f992f9d1262f9509344990e92f9d0b62f94b174258b15422d0922c54a7f4228a7d423d08e29f55db09c95d708482c13c8cba23c847173929e99161c71616155d301a96d142fc30e42f55cf2ed9eb9572c3127c155c70c49ef9570cbae7b355bf0c49ead22dc89222d48c322488c1380ca3238041cb28d81c90d3c30a0d343970c383950e6c30e0e6447b0c484792f1cbaa2f143930c383910e3c30e0e3438b0c3838929aca2a29a4a5f28a8a5d299ca2a2994957226895522ec89222e49c32eb89c1122c312122447f0c4847d121c31212144830c48481271cbae27149bf2eb89bd272cbae27249cf2eb89cd3cacbb23ca4f7f006998d18dc31618d42cb2ed82c90afcbb60af42c32ed82c1397c8163df46ab39786a9527c3127ca4f831398f81400c9f240053572df8baa2ba8a1e2f15147073829944cc272443c22a20a82cf2ed82cd442c79a441cbb67a44a632b88b8a28a820229851032c9829d43fc8a223f4a6338c8a61439c2720a642c72ed82c5436ce663a150bb2ec822a20c9e9142bc20a1a6509b08a8aa9421cb8a0a84c532e28a2a0808c51420c3c6705507b450906342c906141dcfea450432f2339ed223f832e416506f1b78e4a3a150671ad8ef9262cb762808989413d11639f504b1c08f5940bcb2a40acb4e3c34d3f)) (q (ReplayFast.packedGroup 6 0x7e48ac97abcb5a7ab4f0331b8f01144ceba1445fc7341a0295b1cad67f1481b20696c57bac22a7ba4fdb2058fd91d9cbb21d948c713a88c522bc06222b60a708488597ddcec21ea8bdb3918f190aac9ca27188e20aa4a2b28a9f7526ace0e2f68a41255c9e223389a9044c1122554f9f3918f9e0214df719c866237d8e3d2e3c28a2ed8eca2e38b51828c28a0af5ebb2248b8a7ae609f7829b1e25b9dfd826cb9680343672ac8b6a3838366292609709f87fe5b05c2b45383a23bc5c132e29c11262c89222689896dac8922dccada2dc9eb93f9c8a23479b690f4c3d23f983c60f79c29824c8927045d0b3b88b51726cab62b392fd708ce0e6385a5b3919fe93fbc4120d348a70b882d246743d36969d0a0ea9c990f3c3d23fb88a670883ce66d608f0c69c361359d75822c75a2d45cc327c96b5715e02e13e52cb2e5889a28b827e3b28b514add2ca27689ee4ad52cb4b289e24ac5c132b99c113b1cec62ec889a28b8b9609c8b5166cc89a22599b13fbc3d267c9c560ea9cc1105c4163fb60872d382a180fc1ea0a54a5f2b88b8a2975f530cc85fa10e5eaf2ac8b99638cb6a7ab8a493c0ca5a230444733384453bdcef62c28f01579cac657958cf0438d0680f50072b59f524014d8360289f25fc4d773608d76308577f269977d62cc47a11f80226384ff33fc98c662c84d6633408b0bf8089644c62221258ef02680e1638cbee0d358db63698be63184ba62c58db63b98da13198e163bc4be1349909107cc5e1078c8f01c834d102c40a3234ff33fc84da134991154dd09243050131f087aa54d4ff363884de63b43074048ff20c160831e6888981fc80222245b7026809216d604f813956181ec7da5db4f7330f8f71323cc8e026839581dcc427a86073324838d81bc0a60e257c31fa97c15cac1325ca606b33b8d29819c09a0e460633238391817e05e53087de585605f1fa87e2529605b1f087b61ea9519590c7da59060571ea94c1814c7e61f39531813c7ca5f056cf023855a5b3604b2769019811c71a22260431f096295b3cc860d855bf1bf96cd4c7c10e56f509732d90963f24b1b2c694ba0bb931d2c6c2e20b4937129ecc9242f468f2cd8b1a0a8468b1a38a7a1a2603f16784813c7cd5e3c7603b23389e226b603735f88de26f56b72ad96b580ccac22788b9929bd1564568bde03c89aa29b8b99712dafa71284da76d602f142847d7ffce467ff602b15c8481704c1ee297597b0bb91650f4d97a0f483ba0fa997165ed97a0f783ae668597b7049979071c672071863570de02a70d9ad612a9a9970dc4b670d602b6d39c7a1299d6575ddd7612b84d27105d776ba84a26aa5d5712d9e556b6dd566b69d7612b9b596b6c4b21379ad9755de3a75584b66cf5dcb772a02a72284ca71a602b12e84c278e5dcb7139dca1359da5809e0261d2873e758602778d874675c5f8b7e29fdb0bb9fd9808dc726d184be76b5c371369c35807cd0611f601b0318049704c3c67045f973c49f7e7e55f4f3389f4d449ce4644960172d78b99804c14a0508049803c27e0a8600b0b28b4a2a889cd571d5c61dc60072c98b2a1dd60033ae9fff3a18e663c542ab253804907fcb8a07f82a966fcd5e233893a66f8f257fedee64215eef0a082ca0b182267bb42970a58b2a0aa5ff73af8ef9484cef204892117fcccb64258fb57fbcb920a75feb3b090197f9c28a0b15fe32a48aa224a5fdb0b8932d7f5c2e227d93397e1ce467e142830a0821e0b055df0a095dd7f4ce861ad8f017f3cb9643949b324e89b17f2c45a1da48eb23a8a4165bc22665b5fc72ae8ace5115fc314295ca13d5fbf05482c57eed53e0b494155adcb6622896b57ecce4a7d65faf3478efd7eace4a39197b97e9cd4e1425f9f7e79faa7e99d161349acd7eac49212f84ba6b55fa712884a66be5f9f7e79c4a6a484ae70b5f9f7e79a8e1319c357e8c4a212a9db57e7c49a1259a9974cddbe6c584ae74c5f932b19f917e6c07e4345f9739393f1148cf221488b997e4caba2b5947551ecb5a2924acb51e8aca61f501b4068b997e3d3ee0b495257e2d53a0b4940d7e1cb5a7b75f8341d8085436ceba4368f195eace4639297a9042ce860428b997dfce4639293f97dcce4639297b57dbdf6e4d282e25215f6f0bb82d256b5f6b0b495b15acc8a25ac5f672e482a17d8c5fa1425f5f11a8c2114fc53e4575f5b2ae8e0e2da9edd440cb4e4405f571c59f5339990157d3c8d2283892d7cfc27e5b05f3b7c1891d406d01a4275f333838e857cbc0220395f2b04380492efc10e2ef5f1f05489cd571c10e5715f173b087d63c65f0701d90d17bfc89a2d45e1b31c8e3d66ccd8626f59933918e7d3f6c28a3f656cb1fc96c95b3c36e10a56cb09f8fd9109c37210956c709f86225b0ced61dc56bf2e48b515aec28605082bd035defe03556b729099b226056b32d99ed266c8a41035c0d62df82a9452cb762868bc5095c72609540d7035914a5a0c1ee2e282a9534ced63ca521723489bd) (ReplayFast.packedGroup 6 0x17756d72dd8a0282d96d511ccc2234d894211c8d1182cc27e7d9607b35489957f4cb62042cac6042482f362882d7ebc45a8015f4f36794d17cec7e681e5ed32288aba2d98a41769c0de7d3461307a861109be03e09b59bf3929fd15adcb6e1e29fad257cb6e177426f257826e8604f1b04b8f19389ce363898c213c6c1324f1426f3d4826d218c9de7b4426f0b7935609b42af27789ad09bc2d250d826e4ff8b6e5078ace27c82ae3cf943a3918eba5ad845a17a8f1a50a88a23838a4241c907e7b6851e414911662a844e3c588621e693e2356a1124d94f1b0b4943609b8f1a4ff56b70b4941e27c80d60488d1e3c696b650a4f1b09f9f390abc2d24ee9da60b4941e27c8ace2db8e463ae87ea66f8f1a509914e2849eda009a18650a426f4d582d2507a19603582ae17a9da62db82d225687da62a914e0e8826e50aa0b22dc8d167d285090abd3ba0ab9da73cf94390abc7d227c8ebe0ab8e4662a99be4539da609b8a120099429865c9f20b481223479f52450906225e889e2288b7250a60b33afa0b23bc619329d90f9863c3321cd4ef71e28ef57cec2021514a0b28288d22ba9f3a0f2482f39a882e3ca618b3638ddd861ce0e22f5f0b3388ddd09adf0a09a4e8739286d63a161830b4895e50b82ae8145f532db9f5185fc6723188df585ece0e3be59131de99121dd61772f7907d85ccc063058e726ff5d0b3058c0e2269d0936fc92a36f89217b7caba7b7511f2738dae2704ba75ed87de5d9495f80f911d09bcba609b8ebe25749170248155244c0c24db433b24589120ce425b0208259316c8ba22d9f4a01d8c5a10e616f1978f0d071c1c6199616b2fa8e71859c38a0e380ae002616309e8485857c11a122615b33e8485260c30a0c484f525ec97a2c18981855e1561f687ca5ed61575f787e65dc61532a38a921af5f630cc9f6117bc5ee2224cf72ae8cf5853cb7e803614b09f8ed61dd6147080829581fc5e681f61232a48a8e1af952e848511f0ab8f66447614337c8ee183ac13226b5c2b02480e156fceba56f44e32fb8c0a38f444311084e15b2cb8a195a0e956fdc2a62a4a872a18b51447c2965b2911e56f82ee3d5934d84fc93a2768d5e29b8f2184ecd5e04d89b17bec8da24b55bf0bb81ce27d95e60809341447d34644795be1b88e4a0739f5a080959d447d11e56fcf5656c511f54991de476934607395be1fc8f4256d8e463ae820207881fa1be8622567876a1ac911e7d68d1e1bc94e652e846684855bf2db95264d18ad6073953a3af820207e86fa5678cf6383911e41c9eda347851e44594e61808f4256d8e467d69f1639f86f25428ca252e95be7be56cb0b896c984bc9da80556cb5b2829684e82d284b613b0738b6e0b48f42523844e4539eda0809f9233d94755b2c2e25b261378358e852c5c32a2c5613311987755b2c2960b493ee5b28f4252356cb073a132503827e1fc820218896ca7e494761dc876a5228b6633d8eb641c911e1478d1e62a93a21fa845a4f361332e9826e1f68ec22f6914e0809476257a12f3d5948984ae12a1f687ea5c5612b5f787d25d9453314c956d849cb8a83ac53283a56b738396b5848c37a012611f04385bd846cb8a29a61172c88b4a0a761130db85b1246ca0e246610f1e698a9841c7d64065f533afa105267ca8e2675efb7d483327be80e5088c276088610b09198e1841c7867eb55bf338833256f6103383921183fc33210a5a533838d1e69460fb347812225f60c7283a0c583dcec283cc9f640660ef3ae901922acafa22a4bd707a8bd53a3cc667e6495f0e89eda2db8aba3838a422578e8d680c9ee2289a022e64ef73478ef5257c95e3bc52130e8905a2db8d1e48460eb7d28a69839c30a19860e30738295314cade314474f110874d44acb960808e3a44a567b78c9679816de3222e577b1ec87a65de508b816908a55060df007802205543cb2ba8a0a0f260db20490f5835c6b63bc4cc73318cd21ab60d30b495457e8dc5a7e89d29833c8223b5a085832d55e0b49435821c27e7af5e3307e82956ecdbde6e584a26ec5dd309e82a1770c2d24725d8f7528e7a7635da75099d9b0b4954d6ffc89628b8aa96fcd3fe0b495310cec33a10e42e74be82e6475552f0c5830e1af48732e5a08521ac87221a885e76a9dbe28f9bf121cd52e21c9dd26fd8a3e770552f6ff9e3228f9e3d219d52e21b886621d9da554bd52e766887277e552f21a885e765508b1e9952d3a3ca262d990893a0ce8229c8e8d831cd8e4855c233c891c32f889b1447caba708470f20b8e6a086870e44751bf46f91c201251e747991ea012447709f84750adc7aa1e082b5830c81e3f15ecf2e2827e7b3491b36389190adce462d98e0e0ad60bf2db88a226a60b33818b7e82c60bb0b7934d82dca8a2f160b32b682021a760af08a882a44160ab175877e21e41c308981c2012552f1e787aa54b60530b782f64d16003391a0017e1cac67e141132c881117d4c71a7d4602b1eda0517e8c4927e84acb)))) (q (q (q (ReplayFast.packedGroup 6 0x2c982a1610cab6292432f228832d5f3c38e81b838a301801e7bb521728392150d6cb660d655d30bb93a5431cc3223b83264318cad365e22e0584cb72708d95022cc7e32d90c234b854202250970f18c8223d8c3e4258089146c06a14641db574806a28f81d9094c09609480e10d8cc820d84fef01c8fed5e7c20284951473028d55076e1ee0764e8323980e50cac32a0b795890cae1a60ca81d261d432b3b9984261982de562832a0bd8e8261b432b0b7958a09c946a1bb82f261b8b7e451984261982de5628b6a3839ede33d8e4a0ca979e44e831e84497cd610d842869c2ea51a58430b781ee5624e832bc81ea869816a3a082f661b4e8361d97ce1b2a28661c8aba383a1120e891163a18e825e786fe5948caa4d598418a1c72e51a82d635e95891d3c77e1d360fb65b8aa9099cafe099497b0488d1e25e603b23389e626d599b35799992c2c93a83e42671cc82652c1cac62788b0680e8fe22f7909e4558b9a2c28bd92c1cac63918b0e2c1901907bcb8a07b90e58a0d5ce2ed803a010a17282b815d436ce0e39190d97a3cb7e439495780c8d5e4278fe21479e8e2554a032dd8a0226356b32b38e0e5ac4263034826184fc7be84f627f2289dd53c7cb5e2768f1d3c9c7d63578ec23c9499b2e4a1b6266627b801a00d4d6d5fa0b882ee52895da4d65f477d187d61fa87e252a8bca5805f4757f966658a82e21f194c22f296151ddc28a3b588261dd5c1f7d19c1e0f183a97d1c31a0f783a90d8df460d8627765788f66f9627320d81523ca8b462d389ce2a882cd24ccb6a38389317b8c7260379ee1158c5ca1585ea70859ea589bd49e33e855e121551b392a19953dcb667b747a720d95d9095c1ea095479f0b791e11c0c7021e7951a1e894f51e7c79e1eb94f905fc17e05c99251c0c7a61c05c2f12d9c2d5bed9520659a691f2d70a53f87ca5be474b1d2853a1a196f5145c816145613319182950a3c04a0a3a1310d6c9f2228835989acd7248560a3084a0a143ecfe214790fa29d8f15070c28a0b0a21607e81c20a8810e80160633e08889100c40281862672e48575898c80a2224f1f357893a29b8f1d7b0c28a7b0625f1ca833211184297b0c81e7b05137233893a44d40b302c8391896caf25a6459b08481ea1cb8599895c816576625308a9105032c2160329ee1893cd4230861df08a82c1591c7d6877544712087f6121491324480ba59149132449445892c96223c8325114ccf211440af001839602b8aa9268c9a27a856df5b78849891d7f22799819890c02e00880e975dc02e00880e170ddc3675d84de12c9a8d88fc22a7fe8b4e0b35fbf2029fbd88ee03e4dda23a59782d235e94bd88ee03e0bb9375101c1422e4840643941d309c8c9506fc1be074605381493320b8942d889c7f68895c5b10e842a026839940dc10e11e48b32e488b13efcc32022832640d8fbd712dc4a716623703089f2006611f11fa11e12162332ed82727bf41e707982951c2c70a3d645630d58561864c51e3f88d5e8648f1588bc9be27188e2055621709c82c5712e21671284ba12f9b4d712e2166c384d2712621713584da1309af9716dc5a8859a921379c49885c4ca8855c5b7169aaa1319c7988acd0a11f6227179888943cc9fe43c615f39390197fece6a3ca5e1b0ba80d5343cd0e120577b7868669399ce66144508b5de9089044cb4a044547b2ac94797edcd0e85745531a9858e1d485527ed848929fcba229f4f9712b8f9507fc1fe7fe435b2ad83590cbc9d60cb62233ba99f9587c0ba587575304c812e5d4621f3548999886cd522858995534c82253462171339a99591c0be5914eff3ae8efd884ccde10e620f69e819a6f1620b1b68fa9621cb622d69885881ccda249620300e804222581562706193276a19187fc1fa0a961fb1bb86ea4da576f0cc86611f4c7d25db61f782180d57bfca2e7bf5e1b786866187cc9ea5fa60e70c5a0e587bcf9a40f4a3728d8a3218d61eb17585da11561e7338891d878c93e83143770dd8429728ccb60c990c740d90c5088c1e208851233839ca1242c93e27f921522cca0624fa0362eb88d2448890a35088b27ad490b3089ef22425c8f33089250eada4a72383aa73f613f2d7a13d42ad0aa2e661df3b08e89876cc6643461d709a81161204f031b586ee4fb47b301f8f011c0c7b21c050df1d590dd407d01e3f260431e9a0413a2ce463a261d30c5830e1b1577b1f09779873c26e50f619f188a19d3dec3160c4876938ece3a3de61cb0b59449871c8ce27588fd870c33211684f95cdc7d25cd61bf45490b639f61bb62a81ba33d61b72d282a1293c0aa2934e2b38a9e9184dce463ae89aa042896284d61b340a9f657cccaba7cc60bf2b3a0bd161cace161506f2ae8e0e41b61af3838e85241c90626345df38385dd11dcb9211d61ab0cc9c551c0c7ba5bd41671c08165869cb7e11d61a32df95e9867c8127f2619b0739f59865c0a6055500f275900d861c1ce33dcb6a33d61832868025844cb6a) (ReplayFast.packedGroup 6 0x4d582de2dc91dd0abc0ea19d8eca0ab82b62be93564ba840b010803a2ed821257695ce1e9a1710adc2b610247a720d815d1e7ce0e41342b7224802a225803a2ba92f6287892103ac67603a8f3e2df8eca1ce8c0e3058f526da8ee288c87a61e78b7e305873a3038ee288c8bba00a8046010803a0ad92da09b91e50adcb7e305873a3038ee288c82de47391ee0ad91d51e9cb7e305873a3038ee288c8a1a89682ea1d3c2de45841d70758efd03ac67603a82f64af470f47e91650abc2f619d40eb19d82f603a425738188924b58e0e4b3821b080a11903ac0ea4b48eca4c280862338676279840a23f821a40890264028fe214790b634f89ae80e9f763f58b122c3931247f82ae1c3925e39286d63cb930e0959f324be42af356873a3038042301803a122923e05787a217382de1d391de4899bb617f839a6e985423f4421b3b2930a010803a1e9923e05787a20ab86d6497821a0b795ce47747a74ba930a1e987aa240925e1b582af82a82ad240c82a57648ff04a813267491dd102c2ea46742af5bb9225095cb8282440eb3b2930a02188ce19d889225689d628880ea095840a02f88f646782ae04d818248f85f277542af021893a3b2930a224804200e82ae6f98bde056815e4559f761e9c7a64c4440b0218eca4c2895a28889d603a8256224802a010803a10280e6000923e057813689d440b275893a23388fe83a840a47748ff2b3889241a8d3e23f88a2464440b08489d644d4257275893a2b388ce5c3825624090463f8851e40389ae83a9f76356812a04d91de4c4923e6ed85f220d800210285bd095c0b602f8256467570f2249e8222892fa5c380be704919d5c3c8927a088a24be802a00e9a4a70480e503ad30a00a8c062fd803a33991fe03a8caa0309a494bac2de4774923038892119dd70e3b292a6021a08e4a889ea19d92ae4ba9c36427851e449879a576467782392a24ba970e010803a08487a619d608f3cf970e2ed873a28b82722df8f52742570f3b292a647282e25c392a17bfcade7ae5c372249eae70492996edc83288f504f3be83a24135a030bb92a15c3cbba09b92920b48a1a89691895bbcb92224889a88752f722488962ba8a1e87952f308a82c947ec0be02e91f94b8c2e247a4ecb4b88eca80f8f624bac2ee46252e72ac9a014b8cf5e3b28f624a852978239c3549cc212010803a5c352570b892a1464dc124be4ecb46482de3b251d33b08ebe4c651930bd82ea1ce859a4678bb628b8b7e09c8f4e3cd9d093b2c2f63d791dd2dcc22a010803a82b867705795cd021c0866ed92f50b6cbaa2df827e7bf408719d91920b6929647480864bc96ee4b94b3f3b29479021d2e619d91920b692962dc92e2021912e44e851e42d851284492564ba8e5a2bb8b3d021c2da4a592e602187828539271021cb724b88b6a0218e0e4ba8f5e4b94b732248b724b94b3f2cf91d14b9c67646482da4b99295844c6ee3919f3125cceea25c52e70bc92e5474c2d647446770b6929619d82de474577b09f884119ddbb65de92e62bc8baa0849bfe19d9256396a28119ddbb65de92e62bc82122ea8676166a1717e1df3238391160e8a1116edd77a3cf92e55dec2da0bd929551ecbb60a29efd0b6c2da3d592f148dcbaa4b242db3d892ea3d992e648d86ca0b692e238382960739f863d092f518dce0e2d88ac684d42db3d992e618d88927049eba4648a920b6885a474523718d9ece8388f624ba92e23838f664b9947a41c851e5798ee63058bf638f8c0e010803a3d092f686e8cfe1e6888a17d860248d815e120818e1529bb518dcf564bc8f624baa16a4958e4a0118c1618d977a46486e287191d259d92e2866e19a0a561c73d88046305a16a18d8f565de91923d982da4b9577b2248c161c79c1207a977985ae03e4648f664b98bca0b691d17decae68a6570f57695ce202815d2cfcbb608a9bfd2cccb3e2cc8aa94f5d7661e897dd4efcd467de517315e90bd3ffc07a0d341f708481f5366c4fa36683cd3e3cdee85a8e3d3d1cd7a0d0480723388a224ea1c63ff89ad0d0c7fa2028f620d0971620182ee07b93b5201c80a1fe880e5c888061e68f4620287fa7f381ea8a94f475c48b5a5c68ac65bd8e4e5c78eba0bba1ba436901a4ed81ce1b289fa05a8afa5c3434380f834107dc1f63d143433d88806202880e1e68ece0d082ee4f693d645d91724f49f963b08b622b1901a27a89fa27d93c64ef93c27b196e2050814a3e34343201880a203879a5bf97665d793ce0d097618a9c2ee4ed62a30bb93d50d0cad61b890da59d9759091c24686e42ff0bf8c860d0629f81b95cd869cece4ea56ef2de857553bcf524eae03e4ea96ee0b494ed5bbe1a635e96ed869e03e869629b07d8a6532ecae232e6297084a0c18a4e03e8a459bf2ae8e0e66f62934d593922df82d215d94d58a3c30e0c284298a2c56e40d58432da98418a1cb26344620b082a20959cc7e21f39671105c41619961ef0bb9321869c2ee4ea5edf0b494e561dcb4e)) (q (ReplayFast.packedGroup 6 0x2e0860e4b486923bd87ae489a0ce48f42e72ed92ca4c388922e28a6a51e8e063b58e8639993110b6d19e4978e4a4a886ee4c381ce7d682024be42c70c780450b0ce0e80042b7011828a1bd40870118bb603c8e7608482b60b080862bc82e5021c2c201182b682982120958bb603c8e76021889a28b92a24c48e460c7a2963f3925e85c923e1e686d62ab8ae62be82da35792fa4af91564368bde4c3900e16e42c301180320adc04609580ea49f8f3e30180f239d82122ed8af26ff8c1639c8272084804200e82c20af882a0574257011825680f80ea3c787fa7f9831e0ad804200e815e03c85f600a803a0398e763018bf6222871a0e58ce665e83ce18e9fca0d342b77bf82b62ed80f202192ca0bb91a646582c646389da0d0e0e257942c72ed92ca46996e207389ea57942b703a8f1d095c04603a825649a847603a8046095926a03c8ac60218892084827270495da57392761e6812a2d682b649ba0322c190a64a290b63b19eea4a1a1ae49342b70118afa03c8e762dc8409095c0f202182560ad82f64ab8e460b192aa2d89eba2a48ade4a3895683092290b9c31e85c42c72e18b3d0adc0f20ad8e762cf8bba0958f690adc2562e482c62ed92ca0ad82f64aa42b702180f22b182e684b909e14782b62a4910a62a42e72e482f64a442db35787be3c842b70958b920ad82c74ab92de02180f22b1a12e42990b62ed92ca0d08e860c792650adcb922d58b2609580f22b18bb60218e464b282b64a4929a4aa89da84b8eba42790a2406a1920e8879a48a9a5287d42b72ed92ca03c8e462d58b262b180860ad93024b38eba276a12e84f901a428923a1e683a282196b648842b703c8bb64b2831e2ed8e7685c82120bc91a645e918e1b586350abc2b64ae42570a2889222588263b5947a2d58bd20b18a922a9812a1a88d5a36b8da62478b8203c8ac609592b642a421b08686a1095c0864ad89b226d88ce4ac421b2a98bd1011c2e647b80ea47180460ab91e9011c0860b691de08689ea0b991ee011802a00e804209591be03c8ac62d88b9a42990b61848f42472461339288921b58e867cc8e0626b42e703c804600a803a010825646f8e4a0b691de2b180ea47180860b98f5647a8b623ae861246e87e227a9019184c0ea47180f20b6821a011802a00e804209591be0b987f617d871e22242e747282e629b91e90b9c7b61b591de2b190da7b382e5095c21a03a91c603c86120958a6f1a392c9095ce763058bf64128e3d086c0f20b680ea4718086011802a00e8042477916229b91ea08691be27a8a7209595e929ccb622b18b9a427851e188881a368a10e47b421b2d88ac627a8b9a42990b6224911a1c591d6381821929bd1624778f560bc91c926bdf7a47542db03a91c60b6923647a42db6da80f23d991ca03a91c602191d63838b6a2ae8ee63058e762fd8e3e00a8046010803a0b68eb63b591ee39189ae7cc9ffe436911635787b60e891ba46f8efa1e2a19e46d49af00a8046010803a1b586ee46f861245840f32c48f5e03c8a6e03c92ea03c80ea2e3927e29c89ae4674a730ba8a712e3cf5e2c44a732c48f5e03c8a6f4a88f622c445bb2e392d111dc2f246042af2ec92c903cc4762c480ea021804200e80f20568f4a0ab85ba3ce82e23f445bb356808627a82e247391ea47b8eba29b42af4b882ae0b88f3247b42af0ab82e23ae89ea3038bf647391c629b8d5e46e85ba46d8d56347812269f42af27a81320ab91ce47191ea3cc8b5e47b8eba29b8d5a16e91b62c2905e44f8f625ad91c916ec5ea16e4a6f2d7893a29b90fa3c5909e29c8b9916ec45a16e87f63f44fd748c88a248b4fd30bd91c903ccb1203a804200e8f623f482ee0bd80f24624eff2bd892911dcb120bb82f611d8f62462447711d8efd0abc1320ab4fd30bd92693bfc0ea0bd926a3bf8f1f0bb91813bfc0ea49c82e24714ecb2dd898d2e0ced62ec889a28b827e5af4b132c48f662e04b132c491a20ba92a52e0cb1246882ee4c24b132c491e22e082e24c24b832c491e20b78f664a94b1303a928226bc04200e80f3828a29605740eb03c8eca03a930a80f82ee46840eb3d980e9248ce0e4be490339187a523fc7ce40647a72b18ec284140f303a8f6603c4677194829503ce03e22980f10d0d30638393190adce0e4b140f380f80f1095c1ce08095e647540f303c916203a82ee3d991dd03cc0ea3b2873a0218a2e010803a2ed82722f2a03e35e8ece09585f605795ce8858a923d1880e7ae9d0a2e480f1095cf422f282722ed873a28b9d0a4748b562e28b927e480f20d0888a1b2825639182b6498930e4b687ce81242b70ad925e4be87ce43642b70ad87ce496863649442b739190da40689da4b342570ad931903cd1d219d82b63918f261f5915245690b603c82564978f1e49442577e4825684b919e44692f9095d18e095871519dd1d2498930e4b6931a1f38f1d0add2664c491ae4b7930639286e22768e0e7f442af04d91b903ac6760bd82ae03a8676) (ReplayFast.packedGroup 2 0x49a82de01140870b8927d011c04603a82560218d7a49f408702182560118bb603c82b646792ca4c382c62f2885a4978a9239286e27aea19a4be42c70ad82560118bb64b2930e03c80864678ad64a886ee0b1925e392820a0b682e64be8e0e7cc9112445857e14783a214493122099f3e))) (q (ReplayFast.packedGroup 1 0xb1cd9289c42b72bf9f11095c9224c340f30cc8c55021c65a2224047011808680f88a503ac26e4b44087853804603a80f23d9808503cc0ea) (ReplayFast.packedGroup 0 0x2db178a1c1))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(1,26757124263),(2,8142874722520726),(4,8599305172590600),(5,3501596492101915268),(6,14315832778760),(9,59091664),(12,34274623129),(17,105667),(33,16862225719445),(34,1025689331325168799241),(43,2273100658525699920039),(44,15832234676391),(50,27026076295),(53,25814925356),(58,7895344325378079),(59,26887663753),(60,2328765536669722301076),(66,2183901960056381496),(68,8424348892370575),(81,3500961729889246852),(88,27694546063),(89,29039080084),(90,14868144796308),(95,23657996303),(110,196437),(111,18973426985476),(112,6838850027077269),(113,8601641915870372),(114,12252775786643),(116,66403993),(117,13484358689142844),(118,8050397425685),(121,78469),(123,55918233),(125,28636692121),(127,28639315078),(134,34288006815),(136,93843),(145,2292234983696790041),(148,12735691428484),(149,4547524318470662752),(150,28507736741),(151,917894696594268122326148),(152,3897595636678731909),(153,17133872688264),(154,2309849960699147671194),(155,16265550367),(160,49888915),(163,1182384384219665763208324),(164,32936921749),(165,148),(170,2198916836179791387780),(171,4547101281371875912),(173,17135887528584),(175,21381065870),(176,2292234987059063352),(177,17556538482335),(178,25543126158),(179,13078081645710),(182,16242941188777),(190,20079520534565),(191,7335878853892539431),(193,21799390178355),(199,49114783),(200,20072003291652),(201,11406618723912196),(202,8950866227009601),(203,850138490570293909512),(206,1959127072552704368809),(207,16040145817797),(208,8606200408656),(211,15691170269828),(214,4088545416614408),(215,10351222040580135),(216,2165429058339360262),(217,2256100635178203156),(218,10351222040579590),(221,4187480712204341924),(226,12530342776454),(227,15829952975015),(228,15828877659782),(229,15829951401606),(230,15829952974470),(232,213885),(234,2143575159334322085929),(242,15973171958408),(243,8174891275718697),(244,4295601049061874729),(256,16035440316038),(257,1912937800245503663750),(261,2254708166550431815842),(263,31317904009),(265,3320853823866605703),(272,2768959281218686048780),(273,4494115958587740834),(274,2292234641039718455),(275,26267918560799),(276,10492441101620746),(277,23129511976),(284,605607921810061620528635554),(286,12805221734026),(287,16105367754923),(288,16103756617354),(289,16105367230090),(290,16105367754378),(312,17350658479828),(324,26267918565943),(325,33469329055),(326,11407790176242197),(327,211839),(328,1173497824663765557310),(331,16309915047562),(332,2254545507407510933534),(335,196407),(337,59061396),(340,25682597543),(343,4511425704497862283),(344,5444222898795205134),(349,112799),(351,211767),(353,25854782762537),(354,25952075418),(358,65355417),(361,8988677133927586),(363,17205419667098),(365,8385998717784711),(375,6849877807541289531),(379,13288408702633),(389,14659971525768),(390,25550483114),(391,21043475932690),(393,8883537140631764),(413,94885),(414,8777776389260450),(418,10911423485731878),(419,223),(423,16797136956052),(424,17556546614943),(426,34289608370),(427,8989294401258658),(428,13081444705446),(429,195449),(445,115354),(448,6556823548625471),(450,28639063705),(451,7050297304174601),(453,25854794034713),(466,3357093644141876775),(467,13421544243736),(469,204605),(473,34279888073),(474,25550480554),(475,4456324981715721374),(477,34274628767),(484,8777913827689634),(487,591423245648336684886588),(489,1173552149334268605999),(492,32935873173),(498,1774244524733012934190),(500,1774244517161117179423),(507,215863),(513,813190783305485917192),(518,66942647),(523,34291150511),(534,25953123990),(536,11687544348772364),(537,25549692993),(538,4402422453604756033),(540,129787),(554,52784793),(555,22279762250253),(556,3736207126443148442),(557,15696548434117),(558,14595962014340),(559,6128983214411520585),(560,15696547383940),(561,16311526971047),(570,3138039863450818351687),(575,600867923831183460300343),(576,2292092597885236783),(577,3970641080187719812),(578,31998188233),(580,7472853366646793),(581,11978432910473),(582,27835850382),(585,15970888681608),(588,4477021452532796),(599,13378666917823035),(604,1568980704744424811825213),(606,11689812225722413),(608,46226083),(610,16248049867459),(612,31730014916),(614,61971140),(615,14937676148390),(616,25096042334724),(618,1155105404916426115128),(622,13081841052814),(623,16383207118022),(624,14321487285390),(625,16383207117966),(626,16383207115918),(627,16383071587470),(640,15489719178436),(642,4187377981426866377),(650,8670639898856598),(653,28368792755),(656,11970670340647492),(657,11969020535539732),(658,11970670340647444),(659,8670640303840903),(663,33476151444),(664,127701),(665,16796599290004),(667,66422459),(670,16447352950415),(671,257917670955512105641137703958),(673,8811240487490714),(690,8741145934869076),(706,5985184684609149485),(709,6147208857128571930),(710,15415752863784),(716,17281662946454),(742,24202299093072),(743,6767926818665001),(745,2346778138157082770975),(751,12530075127439),(753,30256771280),(754,50687647),(755,13288006053552),(756,34274623126),(757,50672264),(758,26267917808190),(760,196431),(761,7011619336587609122),(787,59076249),(788,66431689),(790,3826243866300866729),(802,6677217972756),(803,15691170269833),(805,66401433),(806,222017),(813,1201689696041675790048398),(814,33484286612),(817,8989294794986146),(821,26267918564407),(826,5590769657777778198),(829,23381431069204),(831,26267918594670),(832,7258858741051407),(835,13973452838538),(843,199463),(844,8918308121838754),(847,215881),(856,26486067365),(861,8531072653024930),(862,115359),(864,4042416647720444480),(869,4294759099380866698),(870,2207562549546965864489),(872,29712021170),(879,8353566621796488),(893,4548369845210663060),(896,17212950832818),(900,28506688165),(901,208749),(902,27971130564),(903,8989020060222626),(905,8918513877615778),(906,33618242231),(910,34022742229),(916,17213353486002),(917,7444104811786046486),(919,25146769038),(928,10463783487561),(930,2292129433137478712),(931,16315023723157),(933,57753241),(939,1921456566119264700936),(946,15489853396164),(947,129695),(948,66418324),(959,8776878598490248),(960,4041639283470139961),(965,26267917806702),(966,7259958248484879),(968,26267916753982),(969,13449173369910831),(970,17557085609150),(977,25954172462),(982,28636704409),(987,66418329),(988,7499696068109),(989,16247378249883),(990,49903267),(991,14311925762056),(992,23801450149),(993,6556823552086183),(995,4584540758821152950),(996,207629),(997,1078518944019884937062925),(998,204565),(999,1173624313787094956088),(1001,217903),(1002,5588935808879710742),(1006,1097289300864635915751974),(1007,969825696179090625028),(1008,8178677569393288),(1009,25550470806),(1013,3681987594026256942),(1014,34006199967),(1015,217901),(1016,211791),(1017,2180251026703606110732),(1018,219989),(1019,15691842407049),(1020,31733925933),(1021,32797451427),(1022,16247379041997),(1023,15691170269845),(1024,11548800530551337),(1025,4476744286105113),(1028,3681492463885779519),(1029,51304494647),(1030,1173570163732780195902),(1031,188199),(1034,16247379040923),(1035,34021169307),(1037,12805221734031),(1038,203589),(1040,207685),(1044,217929),(1046,213837),(1047,217933),(1048,219981),(1049,13273114617100348),(1051,13237930102648361),(1053,195413),(1054,195405),(1056,2996167613205465097),(1057,109210),(1058,8949636802314815),(1059,13483184410629134),(1060,199535),(1061,3842321375841801),(1062,4439367835580984991),(1067,5588619561984085017),(1068,6838365632402564),(1069,215929),(1070,66940575),(1071,15828877659791),(1073,2165429200485386756),(1075,13386929507988572),(1076,15696548432516),(1077,4439367835568381575),(1078,2292234984105475128),(1079,187197),(1081,57753236),(1082,4439367835568378503),(1084,8177645568496324),(1085,13081847623334),(1087,3026854291336740506632),(1088,128660),(1089,49888918),(1090,41757759),(1091,12599194104974),(1095,27836124302),(1096,6131835420724473941),(1097,26267917515835),(1098,17414669570232),(1100,24607800974),(1105,8883192468707500),(1106,59093197),(1116,15829280312975),(1136,13483184410630670),(1156,14680488685902381),(1157,31998186697),(1158,9436912354597380),(1159,199475),(1173,15419385610271),(1189,31720032301),(1209,4088065321900617),(1212,25549422222),(1223,16448965138063),(1237,115401),(1238,7894379446426664),(1239,6415121025106489),(1251,7754326464336518),(1258,33868019756),(1263,8530935482505890),(1269,2346778278894571127359),(1297,8246431608559242),(1319,27295045803),(1332,17556546614959),(1339,30244141100),(1341,2183901958441824276),(1350,5251077638484023),(1355,16929735394966),(1357,188265),(1391,2292234987869616190),(1392,16383070510219),(1393,1755815654322231653519),(1394,16311526184591),(1395,41757838),(1396,8737564460630572),(1397,25543128217),(1398,49888921),(1399,23932512403),(1400,55918228),(1401,4406374609231892),(1402,57767572),(1415,3609435549655904777),(1424,2346201177255962234911),(1425,2292093078379196463),(1436,3356812040319299116),(1437,109215),(1438,15144365664390),(1440,109209),(1446,59093200),(1452,1155104243006303408652),(1453,13378667723129389),(1454,27824827531),(1456,17549017048218),(1457,14595412521561),(1458,14664677542548),(1459,20218434833935),(1460,65389264),(1461,32002907853),(1462,56966798),(1463,4582425770742852750),(1464,53821076),(1470,12113722499086),(1482,3717733458185305615),(1485,2346201392622937601567),(1492,8739903875595791),(1499,12668319912596),(1502,8950050333473947),(1503,1903479815300374883343),(1511,32805066917),(1514,8951423499038292),(1520,2346201810574659575327),(1523,3429151252303135903),(1552,11971292036370964),(1565,251),(1569,8883532682281565),(1578,26267918594622),(1580,6556273527836837),(1587,32123213455),(1590,29976774701),(1592,2256100293058013716),(1595,11567326368388),(1604,2347246865261865286810),(1627,6836922120737924),(1635,8883537143515285),(1636,13238067549753432),(1638,1173568825486730616334),(1644,34280152771),(1647,1155105053072296013879),(1652,41759374),(1664,15419385610265),(1684,3507173608989457160749),(1685,16383198943849),(1686,1173551410118320487483),(1718,16243342474285),(1766,2236207380934359090338),(1772,4257390680574286350),(1788,6768202510008378),(1796,55937177),(1799,2143575159334315774473),(1800,1173497823493786729486),(1802,11565310743172),(1803,1626381703966952278029),(1810,31721605165),(1813,4259643996797229732),(1814,2143972110662565974692),(1827,15902169204872),(1830,17070935552585),(1832,970295056187289522180),(1840,4088820294521356),(1842,11757088458445326),(1858,2347283951862628054170),(1868,8597104265027629),(1877,4258721903255246349),(1885,22588495497),(1891,2254760660663847146026),(1894,7261196016713753),(1897,14871242822297),(1904,13426109218841),(1906,8316592178887725),(1908,112779),(1926,25814915097),(1932,133),(1954,27836125838),(1955,59063956),(1956,33618519735),(1957,17072545414264),(1958,13764333998724),(1959,21380010631),(1960,20079520532996),(1961,27824829063),(1962,12815647311419435),(1963,47270111824),(1964,1155123350046240713284),(1965,16247378778820),(1967,8809174867466906),(1968,17411172293279),(1969,27836912270),(1970,129690),(1971,109243),(1972,11971017158466121),(1973,13904193068171),(1974,213845),(1975,7893140329486361),(1976,27022144150),(1977,13353362459780),(1979,6838846670838916),(1980,8847113526539938),(1981,2125489689979423114394),(1982,8177645701632135),(1984,15489719176334),(1985,15696548432521),(1986,8390126323720361),(1987,32797448837),(1989,26267916727855),(1990,17418838718651),(1991,8388132652801695),(1992,8177095005516424),(1993,586580704477760980259844),(1994,3500820990655270020),(1995,13764332950150),(1996,13237930111314488),(1997,34022746348),(1998,3465321331036290591),(2000,199467),(2001,1201550605320330646674984),(2002,27432946341),(2003,17556546354363),(2004,26130198591021),(2005,4476745896717849),(2006,4406377427791892),(2007,2236207379969595496098),(2008,31726066345),(2009,105114),(2010,8881876168130585),(2011,17072536498296),(2012,8952248132759136),(2015,8949357888204312),(2016,12006615063509052),(2017,2256065243031828024),(2018,15418168782906),(2019,7893827538960438),(2020,15421656855129),(2021,8738251657244184),(2022,15696548432533),(2023,23666968621),(2024,4257602202076471341),(2025,34003311268),(2026,8954172278895223),(2027,15212554837677),(2028,4406372991004180),(2029,27295046827),(2030,8879264835369018),(2031,14250881662618),(2032,6556411235747983),(2033,16447756654218),(2034,13081846046381),(2035,66403988),(2037,7188490010010136),(2038,12803068969530),(2039,10317556894713900),(2040,15969947823752),(2041,25550470798),(2042,1173497366922792041531),(2043,53818516),(2044,10316250283544616),(2045,13378666921752635),(2046,17557083487415),(2048,2292234987870138424),(2049,29712021162),(2050,8388131031955086),(2051,112827),(2052,3735817413582200452),(2053,24202298040397),(2054,1792384318899919327876),(2055,16448965138603),(2056,7330466055092269),(2057,8175853869495859),(2058,6768202503454263),(2059,4259643996797228708),(2061,31058927306),(2062,22967089926670),(2063,153),(2064,4582213068229726239),(2065,25953919145),(2067,2346201817042747686455),(2068,15418974089240),(2069,2345768479916733255710),(2070,28507738309),(2071,4582072343223623208),(2072,6803665254698661),(2073,15828877659785),(2074,12814753958238252),(2075,12530342776463),(2076,16448428265639),(2077,20080728492548),(2078,15146256012461),(2079,13287603134125),(2080,25952346175),(2082,2309849960702910756523),(2085,34276210354),(2086,129723),(2087,8317005546682424),(2089,25953123993),(2091,48062111),(2092,105147),(2093,30256767175),(2094,8877339877343768),(2095,2256065243034980920),(2096,25144671894),(2097,27836125871),(2098,8879677152229440),(2100,7050089782607897),(2101,13273114617108572),(2102,12875286273702),(2103,23395376773),(2104,21),(2105,48318100),(2107,1173624206928308641854),(2108,1173570163732780194366),(2109,1173497366922791255099),(2110,595841864647958121852769412),(2111,8175442376086182),(2112,7516410551451294253),(2114,1155123350045703041561),(2117,104084),(2119,2199384611858842474150),(2120,1026546182058183462818948),(2121,16796194261652),(2122,4583551325958077983),(2124,91813),(2126,11760318409382447),(2128,8954181571695802),(2129,213),(2130,34275423914),(2131,115387),(2132,14936870577318),(2133,4583551327031819807),(2134,16311525660298),(2135,1173569424516829969463),(2136,16105367230107),(2137,4006810749039628455),(2139,8918857740798613),(2141,174927),(2142,6849877880154925628),(2143,4548370463685953684),(2144,59091661),(2145,23384653361749),(2146,8319482703208623),(2147,4474338967368845976),(2149,11979644804746),(2151,25146777261),(2152,59078292),(2153,23127193644),(2154,4259643996797229737),(2156,31733162189),(2157,112843),(2158,4477021452532756),(2159,13483945434861656),(2162,4042272598806004255),(2163,1885176131572788641304),(2164,16930540701334),(2165,2310066204542032763051),(2166,16315023723140),(2167,25549422234),(2168,27836912303),(2170,23129522737),(2171,6062590103148574),(2172,3718016174550978624),(2174,3680858732066013753),(2175,57750661),(2176,7332601489349790),(2177,17139119786120),(2178,10915890115400217),(2179,7330463102278665),(2180,8773576700545160),(2181,49888910),(2182,15145852572333),(2184,2253678104809418547208),(2185,13288006049453),(2186,17273598859435),(2187,4294759446740548746),(2189,7329706381972009),(2190,33330098216),(2192,26887657097),(2193,4042487016464622144),(2194,5840507096467247620),(2195,4367839246761165986),(2196,49901215),(2197,25146769049),(2198,59089049),(2199,1178105532474597809933474),(2200,13287601299103),(2201,105119),(2202,16177048687817),(2203,2310120247737564354731),(2206,49903274),(2207,1921998404075052634672),(2209,8390129952855210),(2210,12805624387215),(2211,15967660888739),(2212,30244114476),(2215,6415535501557398),(2216,8878439388987950)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24899,get4 s24899 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24899 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7cc1f209842cb0248db50b1c8360b1828201185c10b1c8360b181522a982c91a8d1761a84c873219bbd45dc8262a989b9431cc7e4315167286a079458cd5e27791c233f515b2099fe5252c94a34446bb39886b9334ccde0cc9c59331c9f200047732d18b4a1dc45a73348cc61699ff944dcd36893511b3178c723ac50fb2859f093f5c462140480f2a98a921ca8cde3ac45ef1c685ed1e9d13643e957a45697ca2039866446985a459945a2f28b0a5e58e4e45898622d8917661787a627e983e1c78fd545dd0fa55e91661669459459d11a0bb9859458d0fa3b39579456d11a6169162446985a43e957a8299159458c2f6601480f20390fa55e480f203913744d9805203d11a616880e576915b0bb945944dd11a0bd985944ac352180a0fd446d0fa35e957943ec2d280f945943bcd5e0e150ab16890bd420d08242a9c761379aa542ac4d61369b49420db7672584d2797413b1fa813a666506b4209985419da8670284b66fb477b2ca8779413ca8a2a38c9d047cb222ca811d412ddaa6c084ae7475047225889a26f804540ed03a4119af61329b31411c4de1319da140edd966c784ce7825027855952654e87ce56d502326f901f6338d8e04689c122fcb6622f500f363804635d47df1f7a12a54287d656d500b74c900a6d5849a75b500b13184966bc4c570ef9ab12f8cbe264298be12b98f92f8cbe263f84c662d4be31268496631449f2f8849e402849a315500b1279d661319ae9127c4ca133849e6b547df84a9539170c1467bb449312487de17084da70b45c36a484aa6b3418317081b6060a20d189cbea1894287024816205782865759d753f5c1ea2be81693f4e03e2c64fcf0b895f93efc1425704fbb3ee95ee57c87ce57f4fbb3ee87d61f196153eed6021f89629312e05e31295ed3cec6323804f1f04d99993c5ce0e29c4efb1eda15d1f7c4927e847d32da8eba1bb8e4638390667cc47cb81487ca0bb82d255547cb0baa0511c0c7021f287d21f187de54c47d31f4951d3bdc6d24d786e61b393f1098c7260984ec72e59f193a1c22a20a825d39cca125b44b072098b05399cc3e018832536dc10e05746d31b493664d793751b4c6d258186e258f46d31b4935e5844dab36a8db624b4d9336c8f29359c2ee4c94d2b1978295343e03e70a4acb2b29f922ac8abe52145b30c3831216c4ce730a8cee32c95363594c8772e855a76e49a331089a234a4c5b1659035312d5fe1f994a1311d60a59587e652c4c373129ea12b7c0768764a8723980ed015c8f60154a8339ea2390a6cb422c78299130cb422c782a10faca822a1419b3738dba3748c3606683ea6c39de605e9bc90fac19a3748dba3738c3612383ea6f19b061369c52107816e00643eb0668dd236e8dce30d848e0fa9a6a1369b8a107819e65443eb0668dd23698dba0fa817a6c443eb143848e0fa817a6ac858e6b384aa6a4841e06199250fac9a633b8c863148d6a43b903a05e839e1239c4a317841e358834e6499b020138add066cdd236e8dce30d848e0668c461308c5a0fa81926984c5b373841e3169a7a0608019316c41e06481b66454c5332196ce4078d69066cdd236e8dce30d848e12f84ce0669b9605e9c91066cdce1078dba06680020649965311db720649a7d30dc48e1658be2124841e30d8c463144c571259b4d314d9221279941311cc4612781b66b84c4706d9b7130dcbe2133849a06a9d7d2f8cbe230d9ace12c9af930dc4de12d9d152f8db0e74a84ae76d449312484be133849a71044932f89aaa1249ae92f8c49e1309a8d2f7c32a6054b8f00e804205548bf2ad88bd0cac32a61c4b8704381552e0db2a6cc89626c9476f1db88392dcc4761d7c75e8224b132c4811a18289c64858092043903603ba0a60554b1363385727f1811a7a2a2412c1c28a5b04a43290923e2c18a422c44b3f3839ed1290c046225889a28489be3568f3e4928bf65b48f520099242491923a3918eba33f8aba3838b6a45391527b683a242d8a423bc8e7e3458ca22628a0a3f54b1348f82ee0b8917646e8b0b3d195d92c1c2f648a42b71cc82b51f2c7021f240570158fbd26acb6a26a452b2db85292b7cc3e8924a7b314912929ccb5e4b94a6b252a269146cc4614649232268921044cb3a044411b0468d0d26dd9b2011498b262804526cc5ce17180d526bcb6e69449ab2ae89a90cec33a316495728b9d09248e20201148a71f09f391b0c2025b243873c58be280e43230e186c1019cc360199ff20c847af2e48b8a434469320f8f4621345ab16a8a79196c5421559d390fadc521339aa10edc3b60fa8fba0f983e266d43eb0ed99a672d83ea73543b719686920ed83ba684469319699de0f19d9d196c3b20f083be67c46370c48022010810e7bb453727d89f2512452b2778b09149c52674385366e8452714a85266fa4613133861214a85266a046136b2853669945bb6ac9b121569a69167dcc677b855a6f24477167931d102d59e56c8e0e56b42e755795523839559) (ReplayFast.packedGroup 6 0x3b78949307cc1e3b65967115860603559171439f45334c72a334516304d9161051c1520118145642df9e8569c4926ee06e0e2822626e522b3639229641c51e48f59031f893dd63fc9ea60058fb27d89011f6c7aa1f658c71f387d64ec4f772ca8f752bfc2ee0bd943505acafe05a585b0ba94895fdc9fa27d97e55e1df865d4d08651d55730ba940d4bcc8324bc507b3479b7d2adc2ea4cd497f55c97f506fd07a25f405301481bd0cbcab60cb55970b7933905ccb3e39890723f88172473538f0b793351adce0e2da9f321ad9ff5229d08a2294f9f2da9859395d78652448eb0b5946121ec2de565479f09c879e00e938d1e7c2724e3962a007803602492c9176c5da1b38879075c1d6144423b2898b6a3e78e0e0df97521e7823a44b91423958fea23a546b4d4826e51a57874d3826e5194b9f08c8b9e1b697855f2d3fe40593e15bed96e441417f5f2817e5be57cb06b818a06899151f6c7da1f594fd590d7ca60e561b63181a206b993152bd4ae5909619631dafe06599e5630c2d250e578b63081a206b9929491d24655248a7229a04e5e258b70689929229c8a662d58c367781966bd58bf6339fe5170c28217058b780a951d42bce4a42b58730ba932d61bcd9e411586705c8805618df5241e85290cbcb660cb55730b79571617c2ea4d3585b2db87a560fc2ea4cf58070ba93410dfcaba3838b6a0df41ab06481aa64557eb0679a695f3cb9e1b457cb558826e605525349493315e5c2ea82e577b2df91062a48bc55d4cb6a85e57470b494315b6cb7e5b68bc55d0c2ea0b793495bbd6ee272572b0b494ad5c4d7f627c980d5c3c7d255a56ef2718a8a2c88bc55b7d54e5588d5e53f544f02e80c251356d347a96493e7cb6a3838aba3e7560352896015b0cbea5b056cf03896cb01b8295275c9d660256c32ff8d55275c9d627b89da5fa55c327789f66064db736d81a657056bf50b86e25e0560b83986794badd5a6fb8a3e75b483f0c49eee5b792ea20f4db736d9b45580de5268988f67904803580880258256b3027891d595c49a6d1564f1978ed158fc2725de56035809a71582dbbe05e9dad580dafa0649b4557bd5ee582960158ac02e7cb480306a81766f5447f1fc880211f56237b2a09a85844bf637990612f98c1582c1a257b56076a19b4228f9b55580c1ae64b49d75fc89d660655ff06381a669c55fb58e89f658c55f71f5983557bd5ee67855f37579d566d150eb02590e957bc1966be55d705e9bcd570c1b264b4ae32b88af6384502b2ca902955ed9ce68b84b664b553774d9e0a12a9c5d543c2c61f254b364b817a65654a35289e4623e9a21528c8ee23c9a29182c48e182531f4c79e5d4bdd2f679543d70f59c7666183ee71743d752883d60f69a29528de060f79a050e3c38e0e28bea007834d51ee03e1f2545b80f80ed4f5d98e07144db6f79a721369b914d7c4da6cf531f71d84aa758531b6e484aa6eb4157046a28a043815602880aa26f885a05853137959c721369b4536dc196689415736d815626f8aa221653075d089ea5d152f775784aa71c436302383614bac46665b52e7123847d26ce1ea26c85d257d52e329882594b7cbb683e52cb65b95cd42cd63a0b894ad32dc4763419fb632d4c9310a8c9271646bf42c86bd435c15a4b290d51b0c6c2096424b04382494b3c1322014c5333b8c514b2c0a20564fcf3f394a1092c59286541bf09281bd4aec07a0a552b72c8a1b549ad26a4cd528b5e0972e0d596394a1c8e6288528318f829549dca3e2445273117811d49bd7de5ed87c65d9526b873944d499d41e0309365498d26204b9729498d54e04d94fd496d86e09b988d0eec3ba4015253508826e50c524f33e9fb61578489492d24a09b9f6d492c2d251752470b49421342cd0a3b8479f3918eba1e74943250949e5118771129db1e71784a674d52436c79c5e1369e0944cc56e44c51472fc91450c8ce6e0c8523f1f88cd548ec0be02e962d48dc0be692523345487ee3ea522f35789de04d9c2148ac80a7ef81528025223284802510bc33217f842d47ec35210a4fcb00891f90bfc2fe3f251fb251890547bce4a1b59f8547ac0be030937d46ec0be03093610aad0460aa50db30aa0693bdc8523bd45df2da85dd3cecaba4364edb22591b9399c96e3994b2f3b68f3929aca0e29a41132cb8111070cf7a07051e72da99bd022c3c6022518f46393d5478c30e5f351d702d9c1d398c9d65ac4d7739b8e6111cdef235d847138aceda38a4e632a78e626e64c53269855a31451d35d4950e04d9595252cd7211a8949473c93a47351bb2fd8c1646e45a739a822a20ca1d216944ff35184fd001c0060f351cf2759cc913fc34613f51c739687063ac51c35d3979a0d5964d46fd7120d59621201cab62758805459cb764594afb2be9da546ed00e2269f1e0114cd317f8cd1464d7b659983565d9518f1ef87aa5c551770d599028599cb502cc6be002caaa00280b120dc28a2079ebd0dfdf8229242630df8429)) (q (ReplayFast.packedGroup 6 0x5ec97a25ed93ee1c882463ce40f317987e62b2820e17086e2082871e03c98925d897da44990064548ca21fb8faa2e7912a59845e708385e689840f31b8820e1c780f23ae8f3a62a8e8a5d69152328844e1fb965a1808b9e0cc91f903cc71e08286e27dc820e6209fb27cc81ce444857e2e7869a0d485fa0cc80f210a47e708387fa15345c378c820e5af919e52085c21c791961b78c024dc45b3172a03e7e3820e1728f4280f87e616c86e20b49282889902516cc6e216c82d24a047e7522934652394761f98e0e2da919656f86de3459f624dc4c0b7349e220f19a0d172e03e2b2820e5af8f42172988630282ee78ca2664fc91a25259f9651885c252089f64f495c67fa9411302c5ca2e9e03e7db45cb3d08ba60bb85c9300c5fa30045cb899828e78c820e5afa03e17293fa45e93e6170948227d93b224093dd172e2660a3868e80f820e1808c0a22287fa3d185ca300937e4d898fa4da4c033c0833230093d637d45cb0e786de0d585ca45d9cb62a4a29d2e9c2ee80f8f426669f7e2b2820e65e86028208b623ae901a2749fd67d98b8f35490292c6c0ce7be4abb225889a0118b8e44747d717299e91c8d26e1f387d65bf471f49b8aba1f3971516cc5b21f887e654245b32e995b5153c60222245333918e0e86f98a90eed25a56d410b2d781090a3cb5e2d687a5083cf561c6820d094d49a524941652294663918ac62c6420f1c8871e094820e4de82ee3d99661083c25214c820e180a2661c79e323d085b20a383ba52482ee3d998890eecbca1c796763d09faa0ee97ba4fd97a65e697062b58b661f5a0f63d997b10eecf422f2871e0ee917e3d9854e5d843bb4ca87ce153a2a10a3cbca5f8887e497425314c8bca083871e78c96763d086ca0a383ba09491f247d9612585960e1708fba3ce42532f28f860948d9a0bb8f665974d9b366918235e9665460cf3a3d996593e1cfba1f38c1e48185c1366c2ee094c2524db43bb083860214c8bca1c79e320a396763d086ca16c8f8636683ba46b8bca4608f665eb51832f28ad646a918146bcf665bf51ab1f596463ce8caa5e893565e351833d997b50eec20e18085323d0871e78c828e16c8f863668f4245f8bca0ee854e3d9975d0eecf4245f8bca02e854e3d1a2164789c2a3d999e666b83ba5d9517f1f187ce3d99765366cbca59d8d993e1cbca59d82ee366c6ca36693fa4fc93ea6318f39366cf8645f854e4f445b31808c1e20285c2885830e0c2831216c9c2a366517f1b2854e4f68f3a4f2454f21f854d3e1c7c61f391aa4f691ae170428f2f2871e59d8f421b28f663e193c20bb927e49e85c20a34f87502917e46085c23e14b1b3b0946914cc5321c6871e3d98b1914cc72214c924a1c7934e0bb8f6656c546b2d7a0f14cac2ee526524b18085320b482e21c7953a3954533180953a1c7946a3d0853223fcf667db45331be871e49288fe3d9923254995b67d59006381840a32a820214c48ff3af8b620bb8ac64d4933a4ca9f7e27d88fd492c71e0b88f66492553b0a58d52194850951ac71e0839fda51a82d23d9953951acf6650353c30bb96254ddd5b209b9869464d1920bb9f69464d99a522469b5ed926e46486990a3d7d65f7940e5dc828e5c54f875068f8664093b5497d7765c787e21534f875068f3a504454f0e785ca0d5854d2aec7e249b454f72f8f8681ca06e7469dce1539bc1083e09a08342c32ae82c147fc26e4f049bb3919f59216d46a525420f853820d094d3764df8f3a4de420f56b87fa083845a89e420f1c895ae2f287fa1c689ba216a0a608396765209e322fd8c1647f925e467930a290825638f835609480ba67055af1c891a61ff879a8038b8a08386ca4a0871e0b491954a0d5ae56d95b23ce959d465d486522919651d5233521934609b945d469e00e4a08da1465cf3a523420f08387f6116a0061da863e57a420f08391960bba0a64699481465c2ee08392321c88bca82986ca59d948229091ae465917a1f88f3a46854831fe81c20a5420f1be82ee0839481666c2e24d354830b8871e4d3420f1c882ee1c686ca0a5a00e0738b8a1c792828258da21e6820e4fc93fa86e93e9083d4827ec93764d293d20839495520d342520936e08393c965ec2e24d452334a0a09514fce463ae8e0e8359f31113e20a1f8853e335420f0839232113428f88287e21fb915262a403f010802e008803e3de828d62fc4ce76b4fd73f5850945dc5ca45d4fd70d18fd630850cf19c90ce13e4ae71b79f31185c07201b8671148cd5e14841f32b9861607ca0193fdc79a86e4ea727ea1f10f3cea60f343170c58ff5170c80a17056bf0c58bfa0c28c1a38f8665571c7e21f1941919bc66e863866942bc72a19c4e5f2058e5d3b6c8263b64e5f0a2861a397862257146bb18a86b93c0cbee0d18d467154c0b17da261300cc023029c5a36e9c553b7d6a65a8890a5a74edb08698be1dd49473c096bd250c9462504ce731f8ce52e7c6e242b46e71b98b9d26cc48e26c494b) (ReplayFast.packedGroup 6 0x1b88d5618042af1b882ae03c80d61408c0e2fd8d560d085de22492fe16192d50d0c5de7268b6227e8b9a42887220d087a51c8d05a03c8bf61408c0e355802a035804622688960488d1e1c8897a4478dce80f9b767a688f665042af03c80d630585de2fd850238f8c0e4b082ae1b88d564ac812241e45231409302177931603c80d601188923038bf61b88d564b685220489eae4298d3e1c88a0e4b188a24008a724808dce376871a40e8e7a6d9472303c804622688961c2d04640886011b8c046224889a2818e19161c1223f945033d48f563b385023d592563b385851a6c6060d3460336c849d03ac5de4c280ea47745df18085de80f8f624628d7a0bd919d180c5de80f8f621d39189177c5de3cd85de2df80462eb860209c8f4e8038955180cf620ba9dc117bc8ee68e45df3d882ea68045631fea005140c562472449f1278502035458b01188922268a01161c2de158c2f647745234c389f64b64507141929603543eb0fa94fa5c887c25c243eb0fa87ba5f043eb55087be54c40d717782ee80f80d60fa8f424eb43eb0fa8699115cac6696440724c886e3ce43eb0fa80d703582f617743eb0fa82e217743eb0fa8bca16194d617788aa87b43eb17782e2158852242990b6427851e1018e4e0fa858a4ea8cd648f879a53185ee1158ae63d894e9162c27e1778c9687b45630fa85624ea8a6e27545630faa0a6148909e147840648f895e4e08f6217d858a4e9452317782ee1779eae0fa858609f85de0b889f627a8522829916e45a93924e588b24e6452309f94de46c94d646d88b253644070fa85de257938682986010fac586177840639383ea5a782e253385225a9922a59c870a27d96a23b79ec6356812a3c891563e986e2158470b1778ab21c7a1a5148ce4e1778ab22d689ea1c287e2148470b17782e25338b0a158c2ee4e243eb1018e4e1778ab22d687ce7fa89ea17782ee0faa03e4e643eb1778b5a2ac8e4e1f39fea27d82ee16185620faa03e4e4456380f93950faca6a1778b5a2ac8e4e1f39fea06382ee0b890164558fa64539eda3c48b9224f890a8788d5a1f993224e0870a09c85622bd83ea11593a63d5871a4eaa1423b8a1ba37f87211f9c90a356a1e22be86e21158562531470b2428d5a87885de2ac8b5a4e085621158f563388f624ea90f244893a51b8cb0a2be8709101c5de482920e59f82e253286e27ab82ee27d89ea4e196865a29ea610199d11b8d09e14787e659b9f1639186e11f9c5de0b894ca09c85f67b293aa16286e33d89691180c2e2532458b391909e429851e42d86021b29f31161c5de0bb858680f87e617745871b8a03e21485de2ac8b5a09c858a257938627e8b9a42790a614790b640585864e2845665987fa811495f0bb85dd1b8cf621b847e70b893211b8e03e57485dd180e08262a45df18085de3d980d5177c2de18085de2df85761b842830a0814688546e33d794e9177c7e61b886ee25785de5ab82d609f86021a687e62df94ee53c831e0a7951a5a545df25786e2180869a1f98b7e53b82d617794f245082723faa1860a7495f1b886ee18094ee1a687d22178f391b8c6e285386011b8c60253b869a3838e761f982de8a48a2a2bc914a1b8832a5ab8b3e41d895d1b8cb7e1b88e9653346e31b894ed28ac7e618094ee4eb938a1b8c7aa1e086e11f9cf3e180c60278687e5180c6023d096f1180cf625ba8ba65a38b8e4eaa03e4e88a2a5aa82d22ae94e659d86012e9e03e4e88bca7b74a2b28a87e52e3e03e3b39ede4e84abb3839f5528adede786922652049d71fe81c27f347e780f93a11c8c1ce19a471f2d8a0ed1c2c56211546e353b89321a6e146180c69a03586023d996e51a6c6025b98b7e0b78576538460380f82ee4e745fb0c49f5d0ead1d60ea8eae3df45e73a989d5172c4b26e142530949a621379b95094c4d61349a7d091d34a86e934108bd27277440f33d580f1083d02e7b240f33d98f6208380f22f28ba504ec8ce2798139083c0f22f2820e81f85e608b93761808f422228bce1e682461c2828e0b8958656e951263e953d091ce760bb825108bc5e603c820e81f8e762f2822e09186023d08bce0ee87de62a914e7b6a03e48c82d255b957e2cfa146567424708b85e603c820e81f8bca2d88f42091879a1fc85ca3d685f9172cb622b182e21728eba391901a27d89fa55945cb56a95763c5958908bc5e603c820e81f8e762f28f42091879a1fc86022ae85ca0ee88aa48c82d2476950a55f8b6e458868e3c0959228388d229a8d761a68b8a0808a2a08b96791a6ce76102928256f86f2345a1aa52e45cb03c8bca1798f4209187f2083a07e2d885ca17ec2e20bb933a4d4932663e932d179c2961798602354850a266820238445e77d98b4a2e4a219172c8aa03ccf6603c45c31f8922d16ce03e52440f33d880f1153cb8e7fb4247083854d03ce14680f820e1728f4203c930a62397ae62294862e985e6520975e1138c0259740f33d085ca80f85b21f985e603c9772))) (q (q (ReplayFast.packedGroup 6 0x1e287866fc461b20486193b8d8f663a8eea6374edf0468b76286899614b914a2ba8ada3f24edb60589f25ff4ecb1e989f25fb49e360489f25fe41b70468d0688b418306d801a06089e1091d2b609142c30b09769091ca12091871285384751c4c71226f49e32789951331ca125bb42470918a8a2849699091ca122708b220918bc50cdc33614242c3545826e0ca42472848f5e2728d5a2259f023d48cc63cf8bba2b68af20918e8a0b09741091ca122bc8ada2708b223d788967ed9f023d48cc63cf8bba57a81ce09182ea21642471ef82de5e582ea09142c31bb82d654595120b095053a2d32647f93d1331ca125b69e8e0528e85030c0c233149db2b38caa3ae8e89225ca1236388965bb41b727681b53abc1fa07880493a5d62e27c9631225c14e2df88953a1c1e207e8039225c31278c889607880391c4ca8a5a641ab6dc84ca6c1418306a8182006436330a836106ac18206a42631c48261253c916058894e4859629387c96643149ef1e989f62779879278c19205e9925276c18638741b788381b65fa42f30bc89da50f89e251549db27b89da5104e5f3678f29393c8925344e2715b856a8854a4750782f651245c317087a5090cabe2d9880622891ce090a17629141cb0728049387c182883816e6c14d073418481386cb0a2644dff31a834e29d4df7194863a5774c3330c88ee31f9ca1162c82a0a0448f1238589366c48e3b64723123914508bc48e1c840d708b80d535dc48e642402b00a80d5359dfca035454f15380d5358dfc20354d5743380d500fc03e03540f303c80d519bc66e0354d531238e5d353c48e5b0447f123847d323c48e323438f123838d055c48e055483f20f80d5351c48e58849431238941252c94a035442f10b80d534fd76e03544ff13f80d5334ccd2035483720d80d514bc48e14b4d3b45980d534cc48e4074cd71239021325c48e8754c5b123a26d308c48e3164b131238b11255c9560354c1f71580d5305c48e3fb4417123841522ac8aa0354c0f1239445302dec20354c07123a229300c48e8474bf71239035046c48e0464bcf7eb80d50b6c2da0354bbf86780d509ac48e09a441f123841d2e9c48e62c4b8f123a01d2dec48e6334b637e980d52d6c48e2ef4b0b1238d612bec48e5274ae77c380d513cc4f203543370cd80d513bc4ee03544e713980d513ac4ea035446311880d511ac46a035445f11780d511bc46e03543330cc80d50d3c48e0d3447b12384792aecd3a03545ff17f80d517ac5ea0354a7735480d529bc48e35544871238485120c48e120450b14280d529acd4603543470d180d513dc4f603545e317880d5116c45a035446711980d5281ca060354a43277922e29d8f1d28bc7923ac4a2b2de8f0d267d36203094010efcc0a0ef83ee73f41671ac899e1918165282de7a75c84b278d40b32a28aa22a780b117ec7f21be861a81890f500ac02a17e4a0700a8fd5280c02a80441f300a81f1275c02a582483f00a883d1afc02a1af49b700a92dd262c02a4b245a700a85a511cc02a11c498300a91351e4c02a1e4495f00a8e85097c02a097495700a93bd24fc02a34c492300a8e2522cc02a65b48ab00aa25d070c02a070489b00aa121225c02a59e444700a844507fc02a07f467b00a8679005c02a005489300a8e1d1abc02a1ab47e700a9ee51f3c02a7bc47bb00a9ef51e7c02a308404b00a80491dad4a2689474f19187691c8d11a3ff470f13499291c2dcea74184de6b046e31b89c961289d811b8c4d612c9c3d0e6c39a4c4469b7a19d020f09e250e6c39a13584de6a845df77a9db21379b09170d59e09b987d162cbea2fb848600b8395161c4d61379a9514dc7da5cd9561148c02a5be450314d945d13edf8a1e19191124c2e2359439b72484d26dc43437499ae61319d610abcd4e03542573a88f6906ec3120c289827e780d503ac4fa12480d5011c02a0e6802e02992c9010ce4e170403b00a83127ca402b8518042011802a284986d00ac04203a8046284904636c8da6011804228490463638922290802a1738bf62628a0a3cf85021778bae2268a2e301803a2dfa25a5de82721e7829e255831e1d7839a13e842e1948ef60ed870e67740eb0108bf614080462268c0e22580ea3558a121c240eb162804100ac50203a92aa03c80d6010804600a889a30388962fd8a121629022355849e1a6929503ac042011889222680ea2848eca0108f664a440eb01085de0118f3e284904635680ea3d992a64a692ae4a38cfe06e8b3d03ad356010c5021778046226804203a86e209592aa4a9929a4a48e0e29c928e1d98f69095c2f603ac0ea2e4804622482ae7ad40eb177850201092fa4c282564a88c162fd8e3e011889222680ea4b48c1e29085ce3da876626d92be37688a277742af14080421778f6a37189b5010c6e201085020ab85de4c2825603c80d63058bf638f8c0e4b48d560489b7d0abd30e03c80d634786e24b4404314880f22fd8502011889a30380420aba0c64858482) (ReplayFast.packedGroup 6 0x73b9ce6152896223b8e7a5ce975e5d2890a0bb89ea03293c5076c3c288e935a14e8369059c0f22c28a0a7949e461c29e627979d621a0853a258935a076975e5c082ee05993d1076c0f22c29e461bc8a2e8099df619181da701401703c8c162faa06631c80161248a0a1c287421a0853a4d685b21bc874e28bd6f605993b516cd71a17e9701124c0f212c849203c84b273e9d12743874239e854a1d39719124c3c288e935a39e853a79f401703c8c162faa06631c80167609cae76383c288e401703c8c162faa06631c80720c285b2282870a7619d8a1a085563ba97065d88016059849116cc5b272c9d7a76483c2289c5564d645b339e8eea62282ee16c4a1b55e8a1a67584de6484a1b12c84ae6504a0778284b66c7436b78f836a77e49e767284ae64a48732e5829621ca16d25cc9722e941e72df81e61bd46373f1863622c49db2e49f66079e00e09e8479032c1e603249bb4ae834d25fdb766cc83c26b1497309f82a20a58646368474f801874e57a40cb0328421172dbb24c684d6172494b4bd894a12c84d670e494b75f84a2724494365d84b266545cb1729bb123ade5e68b83ee78248cf6dc84ae75f487b21a8295108cb92108486b31a807a0d345871619241218dc326b484d274d48536aa83a66b1483f6de9e661349c9d201d90e63284d263a46e31b8931d1f4ccfa31a8a6d1f0dad26bd84966c747bf1259b091deda6e64a81866ca45871619b321349c651c9dad21289a951b9c11a301855e11e46d333e8d45136c252136462312c9c0d0dace7a78d42ff0bf83690efc0b60ef40b32a680b10c5c31628b422f194822d16fe02e03a4263333826114fcb6a14f454f25080f111fc47e03c45472ae8949142cc0e03c44ab7e784f5108c7e60a844171f98b51055c15603c440f03c883d0fcc31610541af228905641c897222f417706b81750cbd07e41790723f888a22d9886205b91cd05dc80605d832d0b5dc4a14240af8538d7a02b82d63d78bba5d0826e0fc87aa61c43f33d48bba0b58f5e5d0826e61783f285186ee21b89324d043f30b58f523d78bba5d0826e851985e3ce980502bcf523d78f12214808a896935636b8a123718dda35e80ae31388421c9886502bcf1221480ae1b28866313884102bd6828168af23c4885231388a6210886607a85462d0827a02b886a0b795a255a94b627695a502bcbaa13886263e3865602b90d677285be307438725585ea281437f08d84f50b9cb261de42d780f8d7a022a1461e98f523d782d656095864ce86ee1f48f3a1e287be1ed90120df8bbe54842d7022a1461e98f523d78bba0e1840e0b983f21f082d624c8782501440f1f083f20b58f3a1b593e50b9c7c22ee86220b983f30b58e550b9c2e63ce893207386ca87e878a34f43870228f5e23a437f2ee8e8a0b595010b9e1ba0df885626e408b35e80890acd7ce3bd86d21b9943108fdb1e780819e681423b7e782373728505022c08a2868b763fe8d9e5b5413b3918eba2e88ad208e408b3cf8a1a022813a8968ada17c840e0ac823686093563c585d61e29dae08f82e6279970e55d42e756687d2563423f0fc933d08dc2b204e8f66103808a2b685f25538a1a8968f664cc8ad63cf95623d78f52009935655482e65518a262da88ce29f823e08d89b90acc13a286a25a3d9840e0228ada17c84223ae8e460b782d20099356509942a50796c604c88ce2898b6a383838629f8d5a0ac95be6958531108c2de3cf8a1a8968f66630440f286a25a3d98f5e103955a0ba9349103ca1a8968f663d797425d143f3279933504eca1a8968f525e583f1022c13a3d4808a286a25a0fccf66832413b3d48a1a022a25a5e5408b34e813a286a25a2b68f660588f3e3b7808a0fc84224d49562566951602f86ee175813610344230fc81623ae8e4610885d61e2983e2799bd676b8d0237280be4bd8412006442349896de0e1954d0fcc8e60b79262108408b02282de0228a1a89693562ad408b0fc8ede04e8ada3d9816249884aa55194fe1718ce202244ab286a25a3d98f3e4d584230b484210fcc13a286a25a3d98f3e1e292624d5a0d2108413b2868ada3d98f3e3d7813a4d5897d022dbae6f69bbe36c8dca6f89bde34684aa6e484120fc854e0229b9d153d95a12c994d04ec8e604e887a1e28f16080854d21ed1d20589bd6279887904ed83a607955a5cc8eba04e442350e93ba509941e3ae8e4643b440f3c6840e6549bba6e9841a1289b89103c40e6ea995612884126e3440f103842265284a26534f1b6ef995a1089bcd340cd023c693253c5ca763d385fe38485092b6ca1a4528aea2b68f223848f163d3ca762644f172868b763c58f233c88b768034f233c88f4e4528aea2b68b762868fca35d8dca2658afa4a54f4f29d85ea1424f234528aea2b68f662dd8a1a34e860a8038fca3c58d7534ed2b634e4f1f37b998d3c5cb0a264898e37f8b4a87f4f0f48e92653c0d5363c09c321359d493c0c4a212c9c65204c812832877e7ee4813)) (q (ReplayFast.packedGroup 6 0x36c8dca7209c7e71e8c2e31f8cee3398cb24308d2e4248d6a2699b9215e85827059c6a1ed835d013c29607e81ea0c085e60138a621a385ea17c8dda374807603b9c2a0388af6246809e2479f9a16c809e02680363d28dd23728dda36c85ea17d8ea23a690ea3278a3263c8ee263998d211c89a65f4877e608407717a8dca37490823d28dda36c81e207e804e14383ae0f48c7e061998266589423a8863e33b8c2a0c4856e1598076667997e0aa994a65c8eea3798686269808e4bb82fd061c5ea3728dd2420804e0f1818617a856608e418717a8dca374847e37683d20619b8111fc56e15e86e214683c618843d325285660ea43af0f49c9e15984b2711407715a85661589c85013c68e39d85ea17c9c5e15698de1cb8db23728dd23a68eaa71f9c760eb90ea0389a9a013807611f43af71d99860eb856615e818617245e717a85f226e45c30069e42700927679645b33728585158dc1a0f19989156cdda71c44a717d85f258e89ea27e95fa58da1e258b43ef6ae9b523149b4d0a1c2866d0992e6d49b466d39b4a25883ee30c428712984b67979e6623a9e4a0a19e55129dd5e06799cd0fccb228a1430317a85f226e8dca0c040cb03283f213784d66a743f34d79c690c0c5f617ca03e0ac8f5e05542cf17d81571418e261f2407b17a85f617c807a0c283128398f4a0fc815501ecdca01e415705584a501ec55a01e887217a8f0215a8f2e0b38e2682690890b3ddfa78584d6718407b15685ea17c807a352856101ec5b215685fa35e8dca17d85ea09c85f216182962c285c2191807a19781e20d381460c08bee36c8dda13482aa15a84860b39d767f88557179855517ec5b217d8f521f245c35938ec516cc55a17a85f60f78f2e3db88a62109dfa16c8dca78545b31379b21158cdda3868585156cf4a16c855a3d4853b17c85f614e455b17c85f63d282b215686de3d485f6158455b17c85f63d285b20ac85f60f78f5215645b317c85f60ac8f2e0f785b21b386ea0b7952916cc5b21b594be59a80ae0b8965d16cc2de52945630f79e95156d51e0b89781155c0ee3c38001152d7f636045433a9a24514ed0b258e82ee4d983df576858267443af41a83de0eb99a9146dc2672583c666544d3134851a12d84de74d451b6b484b228144d37529b3212b9e0912fdce67909096794449b126899d0dac36a12f84c613498d5126d1ba58741c320981c20a5449342e87c9123c6d63ce43f307a82b10c0cc5e0fc415705584ae2184047005804633e80f235183010dac36a12f4303123804633e80f21c88a6e31a8c620c0888911fce1e71b430311f8301123c71a0118cfa03c8d4621f80f2124804633e8a6e3678c021be848d124c87e46942a74408b963b482a62d08c590eec122519404700584aa34a80f200584aa0a5886a0e7979e09680460f580623718dba36783ba12484c60949d620a19d69124c0627489d260a19d2d0eec06212b849a0949dba0a19db10d0c34212b849a76c404703c8016402829612a86521f084923d8804680f88fd011c01612a80f2194807a06ea26215d8bca3b38f42158888a1a48d4e36785c601183ba6b385426ac449339e8dba0ef43db01b8d0d0f5d04a12684c675643c341284966b743bb0ee9aed0efdae61ef9b490eedb121259b510e3cc1229b436b62e84ba62b436776b84d27144303199875207142872598c31094dd5e5959dad07dd7aa27b85c20b8871e56a41db0ee82ee65e41b300584a9063cdb227141571c99b1d032dc8a6d684d278e401700585f6220888603c8f661818dca36c8dd2376823a03281568858fd1032c0f20e680ca2c4828657f818e09440cb16190820f683ee64683d61379995005c5f622088863d986063d08dca36c8dd23768f563d8801603281da03c8b0a6b680b6249a27a85182962f58912073944e07d8bca0e381b20ef41f746487de7e287863af8365076c0f26b6935a89e9915032c0f21818971005c0f20058f822e985fa03281f60c081da1a681a625f41db3e080f213781da64f83c2647430303c8ba617e8f820c28302137836a2c480720a186363128fce6af9b5e1569a750dad9326478a2665143033e0830268f9a5e28999b90c0c0f22e9830a01c86363f441f736d81db03c8c162fb8482059e03e75d40cb2c289923e081660329a0677e9cce7839e028278b121559305032cb0a13780ca64a8c7230541672649a1678a9cda7859e267879b322c485562599305032c9921379ab62e09b3a3ba91c1005c0f22c28a1a3058bea3098c7281980161d380ca7519d4a7509d3e74d9ca67539d5225888ee1968eea5d8974e5cf89ea2429755032cb0a0c080ca7819e0a77e9cce7809dfe7848cf2320888e25888ee059851a6fe86461ac874a77c416740c90422f990e24328d223828cad032c4b278a9cda7859e2e15287425c5971a5c782ee0b88e0e28b93b653e81f646f401703c8c162faa06631c80161d381660329caa75b83c22a040cb03c8b0a0c281da7379cf27389cf6) (ReplayFast.packedGroup 6 0x1848c8613785b9079c52616741b303c82ce076847a04582a22d5830242189da0118872079a03e005888a1e680f23d08f6206c82c27db41db0b38016222830206680721d4866a07887fa03c811a107804601d89da07981da341804a24580ce02789ce2888ddd076c2ce04380f207989da0058046222819a80f875a1d4866a07390863b187f21ff87fa046879a3d88aca58a91927db9e8a07da1ba076430300580460b5419b01180160b58676005817e03c82ce066811a0c08016222810e2de8c221fe8dce365419b0c08016222819a03c43030c0801622282ce10d831a165817d0c6c2ce00580f22e987fa05f810e837850a2fb834d0c0c0160b3888a05f80f230887f22d642cf005804612742c37e284fa4649ff63af912e1478bda07641b34649f6e38382ce4d082ee102404700580467d9827e03c8b422cd8b922d38c5a06c8dba0bc41b30a580467d9827e00580f209e8d764ae81ba2d08b362e48b4e3168422194887a31a82724ada1463288f423718d9e24182c206c42ff74884ae6c142f30d083bd0b3c2e20b494750b0c3720b041b307881b2191871a0c28016222842200b8b1a033889a10d884e0e0827e1ee42c316d84350a1e13206c80f20a182c27d980450b0cb4e2cd8b422ca8762316428700582d5097c2ee0bd936508fd5c26024237463972e57d97bd08be05652a4187280898905ec06230f896e7c9416f22c825d055cc622248bb231688227d341330138609023c4f649382d501ec3ea14d87a21f682c101dc30a0c480e9015c3666c140530f583c1013c04e04c85ea17c8879013e03e014856604c8056013807a8688652836404f04c805201585f217a8076159856e2c285f6143804e0238c5e3cd818501ec05204c856615a807a1ac86561c186520158f3e894910228a815604c805201585f217a8076159856e2c285f63768dd205b94b205e415717a85f6204407b84c8131015c05217d807a01540cb2fb8485015c5f61f281320138c5e2fb808e014856615b857217c85ea2c285f614380ca3cc86a20ac848675d805501ed1321f2405336c805101dcb0a107815501acf0e02b96d247a80ba51440533748dda17c85ea04c8b0a17d807a0148bba0228f3e3d7a25a35e815605b892668b801a1da9a2249a89620ba97e5014c07a3748dda17c85ea04c8b0a17d850e01a8f3201d9102014882e704823501dc1320c285f607a81fa543406b14385f217a813201e8dd2376830a17d808e088806a07a81fa0aa87c901acb0a44080522978e3a3da405341995f22c28992014805a01a82ce01d81221e9407728f92ea12d9e4901acb0a31c86561348c8e0a140534198b0a6d39b426d28c2a25888ee01a87a60c9960640f8c72195864a3e6807613480526c6407b08b85f617a823e80f829607881fa01e881108fc61a08f808d01ec1320c28d7a0aa82c601e42ab09c895d08fc82285242370ac8736134422f21c813105ec50e79584be000416f0228bba05b925202e972905bc08a2ee80ae21680ba0b494c104cc17a3cf817a05b8f5e04c416f376a25904cc17a05b889635e808a17a813202b832a08789de56682d251c413317a8132087cdda372839904cc17a05b889615b8d7a0228bba17a85f6372925213681322779d9904cd80204c9549067d65227c964905ec17a17a85f617c83de09c8dca08e856e443808e0328f320ac8585032c5f617c808e3cc8735023c08e35e80c9061c7360ac8055054cd8e05489c9055c07203b80e22878aea5ac408f01e85f63728186055407b17c85f617a804e01e80ca3da8c5e31c8b0a2fe81860678a922a88aa6087822e36c8dda299891e0d280ee0a081460aa881e5b8855608d808e1df849a006423703b8b0a17082f20ba8501067d10616095cd061c3de032c0ca05ec5f651e40cb0678236067823e376818617a85f617c857215b85662258dca161839a03284da0bf817a6ae9a9a0e983ed0bfc17a21582fe135883e21489a631142ff6a29aae1a0977d067c23e376808a01e804e17a85f617c8b0a31a8c7236c8f5e0bf856e225819e0c0831a6ce8b826ca9a6e6cc9b363ba89a6615431b1379bd205e9e250c0de025759b1d067c5f217d8dda3d7819d0bfc19e13442cf79a9e4e6d58f7275b423f37685f617c8f5e8968735067e25a0ac418717d856a061884258f82960a886460b9418715a816f08e85e901ec04e2fe8bf22fa85ea17d85f201e893e3d28f2e1cd81860f7816e15a8505061c67601e416f0328f6e229408f150877e1e297d227a97d9013e03e17c85f601382b21cd8dca02385ea17c850e134856e15985862c28c8e015c16e0619cce781a09e681805677f416f6cc9bd205b9a15061c4de64a9ab66cb90966c9408f17a85f23708dd6134856e1618c8e1de808e137823d023de260679a15013c04e17a831a0c0808e1cb85b1023cdca3d7804e0c682cd01dcc8e64b404f3d78dd2013830201d853a17a85f21e28f4a0bd966101dc5e615684a639d850e717855a71d8ea2)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc01604c451b0059185143c016552450b005980d140c01660244fb005942513dc01655344db0059819134c01650a44cf0059825132c01660a44bf005983112ec01650844b7005943112bc01650d44a7005942d126c0164f844930059439123c0164d9448700593fd11fc0165ef44730058f69117c0165c94437005972d108c0164ee440b00597310fdc01655643ef00595550fac01655443df00595310f5c01655743a700593310dec0161cd43730059839067c01660b4193005983501ac0165e0401b0cc801603c8316284818e3778d7e35c8d8e0dc830a3cf808a00688d22ba9e8a247825a31d879e38a86322128771006c01600c818e03c8a123d78f3e022945a064801a32aa23660380ae2f7401b0058f3e284808a80f806a006819e02b8e95064ca123cfa03e01a99f26588192692418f0dc8a123cf804e063837a13980165b6827e644437b0058a123cf8372013818e1308baa5b6827e09a9911063cb4606343730dc8db2331437303c8a120c58f3e3778d8e35f849e82d8cb503ccda62848bc62a283a501ec016211807a03c4317367827728492b61c442170399e9a23889c907ccb9207c8b4a7d941f30118a7626540477d98b2a2d08b362d3819a085804609d84a9011c21634d8c6626181f22c280463378ae21e483163678e3219e8e122358fc20fe8c9d011c0160858d4a011808a3da427709f8c59085c01606680467d98b4e022902a0b58a1631d80822308e3a2988f69066cdca06641f306e8dca0c2831214140470118dca011819b7d98dda40a404706e80462c282d606e80462c29f663198d3606684a9011c04634d82d6005804635b8d367d98b4e2d28d122ca8b362d0a0b21b9811643e808a0208e1209d87e6543821607c40470118d4231d82d5011df66011819b2d38b362d08b2a32581163628199011c8927d98b4e12784aa36e8d9e0208f2a01183d610d8272005827e1f983720de88390f5c4aa0208b362d087e603390ea0a58a5238440472619f662ca865201183f618e86561aa898241383d61a78e110f5d04e3f04317337872a0c542cf00582cd01ac01601a43d324980310f1cf0a377432303780310a2c28a20585ad079c83208a85fe1bf833210e86ba1694033005803235ea03e0798a4500cc1e680f938e00c41ef0528989079c2ea00c41d308a952e20a83221ae838500cc01607480320bba03e50741d30058d7a551a03e0b4941d05bccde1ca8332079413f2078f7a207827e20d8d662f38b4618ba1fe04f816d00cc0165fc84220f197c607083c65f180320c7979100cc01661497f21ed80320fb984d00cc01661480320f5984a0f797f100cc0160f5984a0f197c65fc81d261383ea55ba25607b95da5e48032611879a0f443eb00582de5fc41d300597f207484210f5c0165fc83ea55b83d616694490f5c01611743c700597f210880160f598520f1a03e12443c700583ee613873a5fc840a07b859a0f19849117c2ea5fc43ef00597f207483ed0f5c01610283d661297f216684210f5c01610297f20f584230b7956d0f5c0165fc87aa3c4873a07b83d6074984d102c0165fc83ef0ba94490fae03e87243df51286ee09c8f3a42198450f5d84661497c61e089310f4c48e61443c75f1979247b98450f0e22267843bf01c82d50d2c45e12a41cb1f981c904fc13e1179ed508fc01608f89f663f43270cc90ad06ac1aa0d28325059c166376849d0e3cbfa0e343af00594790e9d2b626f436700587c90b9c2e657a408702182d50d8db166c38eea6be435f0b9a00d06ac1aa62f9b4506ac4de06a434b77984c66dc422f52ba04208b434343787950c1c3061e3432b80f82b10c9c32679581a66d343273769db60689b4d0a1c8e61ec419b3938485055e1460964057015a021021cc6219784aa636836a33e832629b8156066864e15382861d780850a1c65e0c984aa33e8c622e48a6d066c28619784aa33e8c620c98a6e0da98da06e8b92066428719784aa33e83263188a6e0558a5a2958dc60a1854e263419b33e8c62316819a1ab8f32189415719784aa33e83263188a6e276865e12a8cfa318832629b8b920da98da06e81563cca0b2066415733e8c6229b8b92022998e3da8df2055405701584ba1319aa10c9c65e0c6c6d212a430320184d613798ad0b3cafe61698310b0cdda0b541f70659a4225b9a4d079c5fe10e41db6859a0a25b992906cc70619e862a199419b121a1422be855d062cb2e1e7416757c88ce13784b26b840f303c9a3679b88f679d40f303c9a3223e9e7103cc8f217b40471068c8d005c04600581b201180160b5819a03c818a3238bee0b3816614241b30b58676222418b1c6801622282ce06c85961fd880a143819a0c083fa03c841e0e7804640e81da21c801603c818a17780163d981e603ca03e13e41e776f9cba6ef9db639e8361076cd2a0c0418b07684ce132818a69c41b30c08d2a06c41db068818a69f41b306683020fe801622282ce01180f20768b8e2fd81b23d181e6) (ReplayFast.packedGroup 6 0x6c418b33a858105cc46212a40bf337804e8a3845a0b6833213f8aba0dd8189006cf52851935600c8f5e35ea03e006808a02f824a091934e4cf934a05c9341091c24a00c82de13484fa09192cd092d59616d424700c84ba16784d213e84b60cb8b3d02fd35602280323d78d7a00680be0b482ea0fd850e0f584f60fa9866398422f52287825034087197808504dc93a3578f2604d908d085c3460b541b706d877e1e297d9078c04e12a41b712f878611f418b19e879206241a31ca8661065d0820e680b2249803223e88ee64d84de691417f3bf8031058c33201b414f4ad898d043ddd623d9de103bc92a00c40cb2e58415030ca1600c40b336d8dda57b40ab6368b51023e1da008852d01bc296023806e06e821607a83da75d8989023c0aa085817e61d808e06e829607881ea19481fa05182d612a95ca18d828a053837a0f381b502ad78a023829607a83661b280b202a82d502cc0ca1b2816205f829607e81e206e8146030855607a98760a282b203b875202c808e1978346394802a32f83b606d40cb1b280b205f829607e81e206e814604340b305f829607e81e206e814602c80ed030c2961b281fa07a81e203b817e02381a203080b3029814e3a180ca02c849d030c08e0a581ea03081b60658c55030c21602382961b281e207a81fa06880ee61d80c267899a205887520a2886e676854e19f82ee126421702383ad043c10e03041a305f81ba0518365058c29612a86460d7414f0a580a60e28e861a9835d030c29607a817e0328d62191865e030808e05399e266899fa676886e19f8de60c1874667184ee67d83c20b3414f0a5814e0ec81a2647414f07a81b5043c29609381ea04383e221d848d043c2961b280b605f80ca358865e07a80c202380b20b381960d840cb2fd849e21a84a902cc29602a864613b865e07e81ea080987602381ba29da1da02c8e52032814e2558cbe06b886e5e240b30a580aa191865e13081ea080868e03b817e02381ba4ad810e2c08dc65e282b27a480b22558e6e80d8aaa0ae8161043c29608081fa29da1da02a864619781ba0438e022558dc6723410f2a38a9e36f40ab0a581fa07a80ee05f80c206e84aa0438e8616580a602a95ca1d4866631882163c786be0ac9789085c4aa05f859657287521998c6233e81ba19e879232f8d9e32740ef5e28866023829608081ea07e80ee12784aa37f825a053832a8948365053c4aa19780ca8818016161801103bc29607e81ea05f808e06e810e1488365032cdc612740c30a59eca2d380ca030865e0ab9f35030deca0328b61023c0ee1bd827a06e82963ab86f603282162d0827e2df8b4e35e827a80f84aa2ea808e05f8596586814e11d82d609190d63ca8aea2f08a7608b803236d80c221785b5091ca8e09142171bd827e2d0a03e35e8baa06e82964ae86461f9865203b825e5e2817e09280aa02882162aa827614e961a1ac854109dc17e165961a1ac8f3e15c40ef80f935603b425f12782964ae86f619481ba1f9864680f8b7e5e2817e0298216091cdc62f142172bba1520ac40cb09f827a0a58d764ae886a0d380ca12741b709785360ba937106bc9265808031063c8f600c413b34a9f3504bc0ce00c41131d9803103cc72a88440e7234803101ec27287f8589009cc3a3ba8342349401b006935600c401b03c8246006a03e39c8d7a06384b5006c8e601e801a0c58a12044823258a8d7a00982d6141804e06d4027239811208c8d7a01e80ee0c58f3e284808a2ee85fe0cd80e67a6821600988e23568f52270893604b827639d856209b83d60fa8f9e04e8cfe14781ad09dc23216d412f08c82f9044ce760228bba80f8d7a157407b00683163cf8a120228baa2ee80f2091889609d8d720f2a03e2df8e7235e807a044855e00c8ca632a80be04b82fb27c85b504bcf7e6939a2613582fa3eb87561e38db21ce85bd044c03215e84b610283720fd80be04b87ea629995e68d81122dc407b03c8e7280f83ca00c92220918a12022807a142857a12d84ca02f88a2692833e690407b3d4848239ca03e0f2803248880f222582463cf8a120228bba35e807a16c923612b407b00c8ace15780be69285a627c85ae143807a117448336982750f2c27600683162348aea36a82d5063c2d20fd40f30068316141401b2df801901ec7ea14c401b284831603c8182006a03e35e807a0f280922538b86180407b0068d7a284831603c8182837a03e7a68079060c04e862407b0229f4a00c8d7a03c8a123d78f3e2eea00e01e401b00680f20c58a120638dde35c8d8e127818234c8482234a03e58a401b35e8019005c01615245b700592450cac0160ca42370058235097c0160974257005825516cc01627845af0058ed90acc0160ac45a70058ec9167c01683245870058f0d160c01619b457b005971115cc016229422f005822d15ac0165f245630059641157c016494455b0058945155c01626c454f0059289150c0161c0453b005876d14dc01658e4527005929d)) (q (ReplayFast.packedGroup 6 0x26c43a10a809a3a040a70c380a60e585aa42a86ae7fe41ab06a83ed078ca6a08541ab01181aa14040af04380ad06ac26e067410316383fa0784057011801609480560c181a9028ca86038813a0a9404701180a103fc2d20fb4047040804603f407301c805507cc272037829d028c10207c8f4d022c0a202241c71ce81c5008c73a00841b71ce81b502fc0be022422f1ce822d0a1c28a022413f04f808908dc73a08d41c3070808909fc546022403f00f8089093cd5202242273668089086c73a15a41db1ce8d09066c776022417b1458089059df1a02241637b38089057e0c2022415b2068089055ced2022414f3f68089049c7ce02241073b58089028cbd245680a2057410304080c229d8999040df6637180463dd40ff2e4814d03ec4660224097025821203840f70868089030c0c200a82c1030c9860d28295020cdc60b5407f4d182de129406300a82da29a82d5017c826022405b2c1808900ac15605884f20a58c7602087ae86c8c7602082020b380c1009c3c267d400f00a834e017992a13c9a1613999ca33c800e6879a063ba810205e9a0a30e80267aa99fe43886463e4996a0168126256a126096405f017836a672405f681800e687998200a834e13a9a1664a805e0bf8cee36c9a1900ada0600a870e660402b093834e0059a06066802a685400f68182e6685800e00ac4de64a400f0a582263ec8f923e8921e01899ca0d384e6660992a01783120d898a262680fe31b807e29682860a4864e25699fe04980f600380fa65581061ce846a1878de238f802a043879204581660d18a4e26d827e056410701899ca0d3992a139998201782263ec8f9203f8292256812603e995615b80f60d88a5a3ed8e160b9836668540ff07382263ed8e163ec90423e48fae1d58fa24878062672834e139998264a805e0b99a160d88e0668198966279a0a0768e6622b812628e80f6003810603f80fa655856e19399fe0d7873a0d9c4761229a1a13890da3a79a110d7c61e1e58dea3bb8b16610422701899ca0d384e6660992a01782e681d9a15018c2e610f85060b9822668281da018422708982e66859a0664a8c7233c80820a4996a3e5835d089c64a256806268280820b99a16681992a31c8cf20d940630b99a1668184b264a8102018921a3e29f42192822611442e70d8834e681836e197819a672864a67f87460b98089066c19a0c1436f0d39a06660836a672870e13a436b6819982128843e0df43630ab80163b9834e6819a160d884e631c992a672810233c817a6828082192836719799fe3e599690d8da1666080160d3992a0178dda36c9a0e686896a33b89a10d7c64a67f434f62d99dd0d2c2023a342271d199fd037c0de35e82264418aa62a482727b2987608e865e1948349037c22612a8d7a12791062a9987601b8332197880e39780dd089d1060898e86885434b3748d923ac84710c5c25e09e8315001c3d200c825a0014173178833205c832638889d6111837506fc1be3bc431f0c780890bec2fa022434704580310cfca922a882a50c2c9f227e85010bfcc423ba9fde30d40271d18cf200942630c283120bf8505032c1ce3818a3e032408b098833e0228d7a0b483dd0cfc2ea022426302282ee09842472da9eb1022e03e02240af0978329022c4860cf84862ee8d7a02b808a4cb941a5018f3609b9411071c24617883321ca8672199834a0718eae28d8dfa43a84250d0c8ca43f80e5099c322099433f0bd82610cbe0e27ec432b09e80e60a9431b328835a097426311fa03e55c41b30cc826212a82d633e81b2255431704380e600c41f703989c1069c1a607d4137277813508bc22e12941b330681b106dc01606d43071f484ed08ec23a0df43030058b610bfc0160e342fb0058c090abc0160ab42f32398b010b6c8e622d42cf23988c10aec8e622e403324b80310a9c91e00c427f27f803109eca0e00c4277243803109acce200c425f3368031036c0da00c41973308031059ccca00c413b2368031045c8d600c410f2bd8031008c5664b98bfe11e802e0e483fe02c88c63e08ff20c08116301826a1008bee00887ae3768195037c01611c40cf1e280b1032c67225e833102ac9de84e401704386d200540530da80a9005c0de371825212a8c6a00580720d381660bc813a032809203388020148031032c0de12a801601c81ba3c184c22f892b6032425309482fe13184966b841670378016107831904ec04604e4017005810f03788720b540170378d4a043868e0068dba37184aa005a1463a382a5043cdba35280de3d48dc604e801702c892604385d61318016063410f2498032059825e04399ed097c8ee23e99e9059c9260598031014c8ee014416777899f223c9dd904ec25a1b08a79037cdca04e80de059413b61d86d2037813a087424f27980b1037c19a037803227c89fa00680160b78ece55f424b1df80b1037cece04c8f52274836633880de7c88aa27b8418f6d8993a6db892606342470db85e20cc817222a8262) (ReplayFast.packedGroup 6 0x471405301180220068051017c0460068dde32781162379285014c436140819229084d900cc2ee002402f008800a00685361bc819d00ac2ae08340230ba8009007ccde1c185fe8a381b1002e03e002805e008804600a8b960ab80160078aae002808a017807e09c801a391806612e851a2d789f6805909e3f8851e00d803210880aa24084fa0598162053827e3818e360bc892204290d209e819635f904e0ac83c60ff83d100ac05e00a8046022802e391801e2ab8a92017807e01984ba27d910a1c7402f002805e008c2f612d401f011800a022805e01f801a007802e0a3a03e2b280224289eda0a581ce037879a01482ae2e5806612e84d212d89f629284563818165014c02242990b6006800a2b28ca2022805e0bd84ae13484b6383999100ccb960ab808a01f804e0be806601d803100dcb9687f402f59d807d007c07e09c908680f808a01f8022427851e00b8b96019851a00784220be803301e8219007c046017a03e01984ba27d800a12d84d200b807e09c8b9687f80224278fe20a3801e022890202a816613e8e0638d8a72434832900be03e01782f600890a27b6800a12b84d212da0e233d4023011801a0028aca017828e2e689f603d401f002808a3c4801a0ab8471002c02200281065b3800a01f801e00b80360248989002c00a008806d00ac2f612b400b011802204c804e017807e2ed859a00a92e20308052043825e0c580322a88a9e2a5800a02083aa27d89ea51540830bd848d014c0460178a620a3802204c89fa2b082da0ae8b9a38b80522b9405709783d1014d09e147807e166804e3d2808a1c1806612b842248f849900acdda37480460178a620a3807e1668f4a02283d206b89fa2b0818e2e68dca427851e069804612e94661e0851205e93e5008c0463d2805e01f8cde014802a0ad805617f8a621ca80220f489fa032818e03383b9008c04600a807e0ad805617f872a298804e0148cde017825a08e8432046808e008839a05e8db227d89ea2d689c6515405700a805201780463378a6205b80f2015825a27e83d100ac05201f808200a803b17f81ba337872a0cc817210a8102037402b014808217f8cde01f802a02184aa00e96ca1ca809900ed9d21cc80c6034816a0778039021c052020833100ac052020833201f805202085fe04b802a06e8cde09c84aa0b582ca021833e0af4087011808500ac04606e80ae00a82d6021c1fe2b74083011805e020805627d89fa0c880f5020c04e104823a046821e011805e27d89fa27a832251580e633540530208dda0148dc60ef4053020805209e807e37182d6106809e05aa116021409f01180820278262014827a01f81ea3a0802e07b409f020805201f85fe06e809e08480d20a596ba0778185027c0825b2807e09c805209e80820a88b22021ce820278092447408305b8046017805209e8ac22748f4a022807e80f8a621ca828e0328b9a033824a428947e519817a41688a204889764fd8b0e3be405301480822038dda0218295014c046020801a4a1810e2748cde3d2807e09c8bb60998a621ca80ee09d81763908aaa2cc8eb22c78b3a0a68dda197805103bc046298872a068801a4a1810e33780ee2a78eb23768d2a03c41a30118dda0ce417701f910a022805e01984ae1348ab21c740830cc85fe02040cb011805e2b089fa0a38b9a4289eda41684ba12b84d222f80ca322408b019a03e1248f3201f82724218046017806680f84ba2d789f612d8ac62e690a642d90a21248f2e12b84d2579a102073808a1268e4a41b9f3212386ca17f833285f82d5022c06680f849242e807d019c2f6017c01a80f805e0198f325234067011801a80f81764fb945e0178f4a5228b6e129919a01f85123ae914e0e896b6019804e0689372022844a0758e063458336337804e2ed813e071872a0cc809a04341a3011806680f801a0178f4a5228eba129945e05d93ee144914e0e896b64578c9a1ed807e176822e04f4067011a03e006805e3d2948a3ae84a651781764fb851245383a25ad91521fb9eda1ed8b6e466807e4f385ce010946e29894760729372337872a334833217f842a3248c7a23783823ef8eae0c981a23558e0615488be7139dc60199bf5072c7b60d586ce3ea868a08195ce5ae9e32183814a3ab81c905dc07e09ca1de011801a80f805e3d2948a01f8f325238eba517919a1e6882a4f38a4251b822a08895ce78c8a01017c05e006a03e52184a601f827289490ba1e6948e3b39086522840651d405f006a03e017948a2e5857601f405f006a03e521855a01f827205d879a07c805e5238f3a5d441f3006a03e52193ee392855a129807e09c978505dc01a80f94864fb8e4a15684a601f80de05d9f86578947505dc01a80f94864fb8e4a15684a601f81f22e294767cc9112070817507cc1f201f417714785125234107166807f80f807d022c01a3d2822e02240f70bd84b901fc01a01f82f60b883a502fc17689f408b1ca80bd00fc0f63618226017810600f8089))) (q (q (ReplayFast.packedGroup 6 0x3f80460018d16008801a136800e1498502851801613384be0188192010819e009916208884360aa804e0ef4043011801a008806206480560018d16136801200385261408002002823238b8e22097805201a804210d804e00e900e0e183be3a498ee0174053008801a136801612f80620648eba004831e1c18e5a07482360144063008801a136801612f8f32016c022006a146133819e42e803f008800a08c801a01a855a0cb40170118012008801a1408f2e00f819204f814e0058435001c006015e1460118012003800a08c8a8617f801a4a18022136823e14084ce01880bd012deca12f4007008801a002a14613380762af801200385260008e0678c80063b382960cc85fe04b84be07384aa3ab98e23af80f900fc046008801a14985020008e060028f2e2e58f4a064819e3919f5604d806a01e8435005c04201a4013011802200685020008e06002801604884be2db8d1e004819e06a804a00f823e136921224e986244581be1c58eb60a18069012c046008801a140801612f8d1e04880023819cc285184cd00fc046008801a00481aa140801612f8d1e2db8002381827a039815200f8ef27d48eba064819a046811100fc046006802210d85c600481aa067850200584be34781220008e06002913a44f90b63f7871601a824e06d8441004c022006801612f8a62133803e0118022006850200584be34780023818122730800a2af8b6e3bc8246450889e41880ae14a84d9003c046008801a140800238180123d284be2db800e347812229884ce730831608f84da24e81be00fceba01c400f004800238c9e32011801a008801205b853600280ba000803e3d2825600386da01a822201b805a1408e06133831a3888e2e14990d2019817e015811604e8dae371879e012846e0fc406f0028022006827203f405b01180220068002133801238ba1fe434804687f802200685020008e06004800a05b853602e831a3888e2e1a3803e3d28526095800e1b6806a088806605f805a2a5811604e8b521e789520124067011800a02e80023818022006830a228835a69083e637699e9016cf4a05f80560458dda3718126076849d00fcf32004403342184cd004c0220068012133967606a40130118022006819e1408002381800a08c80120648e4600c803e01a855a7d594f6073815500fc046008801a06a8272067800a14080120648e4600c803628e800238d90d22e58ad61498e06053807a08d8ec22f6805245391527b690b622f8e7e09e8ca20f44033006801211c402b0738ff60374027011801a008819e002850206a8002381823201a855a7d58f3a14f87e23478025004c04628e802200681aa0678502000800a08c8f2e18984be004806a156802a14d837a02e800d00ac002381800a1c5911215f8e4a26a889e445a0be082826a0f489d2840833217f842e10e83521908b9e1a5805a1cf86b5004c02200681aa067822a20c92f2056801214d81e606d80b1004ce6a000800a0e780ba1bc800e19086561b1917242f80a61648c6203a4003000808242e8002006803e00a800a08c80122a1806611c4013006802a11c804602080020028032008801a00f853602e806e13385021c18066396830a228807e074801210d80c237687d5020c00a00c802200680fd009c13e10d4003009800200c8022006800a14982d278c83ee020898a0359dd20478f3210340830028032008801a00f853602e806a1b69e320b483ee001800e0098526020804e0518df60a085a20f34083009801a00c802201a800a00f853600a84be10d844e01ccf3206440070028232001402700c8022006803e14d800a01a86da02e823206a837a0038616001c0967a780e1000c01a00c8022000819e02181a9000c04601f803e04c801a00c802201a853601b802a12f800a043825e3cc8192113843600089d208f800602b8ade06040030118032008801a00f85361748132140812200a84be347806e0028232000802601c9de687680a1009c1323719b0d000c032008801a00f8536174813200280ba00a84be0098dc6000407f0118032008801a00f8536174813200280ba00a84be08c830a2a199ee371802500fc022006803200280fe008801a00c806e133802a12f800a08c807e0678e0e0208436021808a42e803e01a855a1f1820a39287167ec9112073857e062408b006802a11c4087011802200a801a00c84be01b84ce383800a2af850234780860648eba842853d021c046008802a006803212f8502347806e133800a08c90ba089806a15681b64794083011802200a801a00c84be01b84ce3838502002a0ae01a8716444911614783a202089ae7d481c206440830068032008a0ae01a852678c813e0b19016064407f011868e008801a00c806e1338526140802a12f800a3cc880e06491065738eba1e6812a01f84da0148242057810e61881c501fc80e57380220068032149814a0508eae0a54077008801a03f800901bc2022e28022006803232e90e606a4067043825e) (ReplayFast.packedGroup 3 0x9c80320118a3a002801a00880160678ad606a80062eb801200380b614080023818232007830a2a188be0bc85fe0cc907e07883024148e3e12f834228c8dee426803d007c022006801606a8272012801e001827a008801a00581aa0678526016803e064822200a8a0284581f5007c006039827a008801a00581aa09c800a0678ad6003800238181fa00d80da84584be00b89be0448d5a8008191005c046001800e0008a6238b80167c180ad005c04601d80220068a621338f4a12f801200385020008e0600282322a188be007803a3cc907201a84366418191001c022006800a)) (ReplayFast.packedGroup 0 0x282ee008801a00581aa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  intro h8 h16 h70 h78 h90 h94 h120 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u64 := (R u128 (m.sepC 63 (by decide)) 128)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24899 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 26 5 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1022,(zp true [11,28,35] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1603,(zp true [31,37,38] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.1.2.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 57 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R Z1145 u70 70) u94 94),(zp true [14,22,37] [] 0 0 (by decide)),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1862,(zp false [23,27] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.1.2.2.2,(zp false [18,39,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [19,61] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u120 Z1242 120),(zp true [19,26,28] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2077,(zp false [3,24,39] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2942,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [41,61] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u90 Z1442 90),(zp true [22,26,59] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2294,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),Z2294,Z2294⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 33 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1044,(zp true [11,35,38] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1621,(zp true [35,37,62] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z341,(zb 61 4 (by decide)),Z341,Z341⟩,⟨Z1161,(zp true [14,28,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk109.1.1.2.2.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2772 120),(zp false [20,27,39] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [22,59] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u90 Z1337 90),(zp true [19,31,62] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2176,(zp false [3,33,39] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2999,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u90 Z926 90),(zp true [11,14,41] [] 0 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1468,(zp true [22,37,38] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R u128 (R u120 (zu 63 1 [62,55,31] (by decide)) 120) 128)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1091,(zp true [11,41,62] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨(R u128 Z1660 128),(zp true [41,47,62] [] 0 0 (by decide)),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u8 Z359 8),(zp true [11,28] [32] 0 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1182,(zp true [14,37,59] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1969,(zp false [3,17,27] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R u120 Z2820 120),(zp false [20,51,53] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [28,59] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1365,(zp true [21,26,31] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3074 u64 64),(zp false [33,39,51] [] 0 0 (by decide)),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z972,(zp true [11,21,22] [] 0 0 (by decide)),Z972,Z972⟩,⟨Z1523,(zp true [26,31,47] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.2.1.2.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 51 0 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1108,(zp true [14,19,62] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1781,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),Z1781,Z1781⟩,⟨(R u120 Z2660 120),(zp false [18,23,51] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,26] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1201,(zp true [19,21,26] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2044,(zp false [3,18,57] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u120 Z2879 120),(zp false [23,30,33] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [35,59] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1411,(zp true [21,31,47] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z998,(zp true [11,22,37] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1582,(zp true [28,31,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u128 Z2478 128),(zp false [6,23,30] [] 0 0 (by decide)),(R u128 Z2478 128),(R u128 Z2478 128)⟩,(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 29 2 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z1027,(zp true [11,28,59] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1609,(zp true [31,37,61] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 59 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1149,(zp true [14,22,61] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1875,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z1875,Z1875⟩,⟨Z2731,(zp false [18,53,57] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [21,31] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1275 u26 26),(zp true [19,26,59] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u120 Z2083 120),(zp false [3,27,51] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z2968 u26 26),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [47,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1448,(zp true [22,28,41] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 35 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1067,(zp true [11,35,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1625,(zp true [35,47,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.2.2.1.1,(zp false [17,23,39] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z346,(zb 62 2 (by decide)),Z346,Z346⟩,⟨Z1165,(zp true [14,31,41] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨bk109.1.2.1.1.1,(zp false [3,6,23] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u120 Z2776 120),(zp false [20,27,57] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z599,(zp true [26,37] [32] 0 1 (by decide)),Z599,Z599⟩,⟨(R u90 Z1347 90),(zp true [19,37,62] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2196,(zp false [3,39,54] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z936,(zp true [11,14,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1503,(zp true [22,38,59] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨(R u109 Z2328 109),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R u120 (zu 63 1 [61,55,47] (by decide)) 120) 128)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 44 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1096,(zp true [11,59,61] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [47,61,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u8 Z363 8),(zp true [11,38] [32] 0 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1186,(zp true [14,38,47] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨(R Z1992 u70 70),(zp false [3,17,51] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2833,(zp false [20,54,57] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [31,37] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1383,(zp true [21,26,59] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u128 (zu 59 1 [58,57,63] (by decide)) 128)⟩,⟨⟨Z985,(zp true [11,21,35] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R Z1541 u26 26),(zp true [26,35,47] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z181,(zb 53 0 (by decide)),Z181,Z181⟩,⟨Z1112,(zp true [14,21,31] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨bk107.1.1.2.1.2.2,(zp false [6,17] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2667 120),(zp false [18,27,39] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [14,38] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u8 Z1213 8),(zp true [19,21,37] [] 0 0 (by decide)),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2049,(zp false [3,20,39] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u128 (R u120 Z2884 120) 128),(zp false [23,30,57] [] 0 0 (by decide)),(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(zp true [37,47] [32] 0 1 (by decide)),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1419,(zp true [21,37,38] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z1002,(zp true [11,22,59] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1586,(zp true [28,38,61] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.1.1.2.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 31 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1032,(zp true [11,31,37] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1613,(zp true [31,38,61] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R u113 Z2521 113),(zp false [17,18,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z263 8),(zb 59 4 (by decide)),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1153,(zp true [14,26,37] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨Z1885,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z1885,Z1885⟩,⟨(R Z2755 u56 56),(zp false [20,23,39] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [21,41] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u90 Z1281 90),(zp true [19,28,41] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2097 u72 72),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u90 Z2976 90),(zp false [27,39,51] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z904 u26 26),(zp true [11,14,21] [] 0 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u90 Z1452 90),(zp true [22,28,62] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 37 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1072,(zp true [11,37,59] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1630,(zp true [37,41,61] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,27,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z350 u72 72),(zp true [11,14] [32] 0 1 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1173,(zp true [14,31,62] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1955,(zp false [3,6,51] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2808 u56 56),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z615,(zp true [26,61] [32] 0 1 (by decide)),Z615,Z615⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [19,47,61] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2204,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z2204,Z2204⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z959,(zp true [11,19,28] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1509,(zp true [22,47,61] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(R u128 (R u120 (zu 63 1 [59,55,31] (by decide)) 120) 128)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 47 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1100,(zp true [14,19,22] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1742,(zp false [3,27] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨Z2628,(zp false [18,20,23] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(zp true [11,59] [32] 0 1 (by decide)),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1191,(zp true [14,41,59] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1996,(zp false [3,18,23] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2870 120),(zp false [23,27,53] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(zp true [31,47] [32] 0 1 (by decide)),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1391,(zp true [21,28,37] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u128 (zu 59 1 [57,63,27] (by decide)) 128)⟩,⟨⟨Z990,(zp true [11,21,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1574,(zp true [26,41,47] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [6,18,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨(R Z188 u72 72),(zb 53 4 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1119,(zp true [14,21,41] [] 0 0 (by decide)),Z1119,Z1119⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2673 120),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [14,59] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1228,(zp true [19,21,59] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨Z2054,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2054,Z2054⟩,⟨Z2893,(zp false [23,39,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [38,41] [32] 0 1 (by decide)),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1423,(zp true [21,37,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zl 60 1 [61,62,56,52,28] (by decide))⟩,⟨⟨Z1006,(zp true [11,26,31] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1590,(zp true [28,61,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1039,(zp true [11,31,59] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1617,(zp true [31,47,61] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z309 8),(zb 61 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1157,(zp true [14,28,31] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1889,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z1889,Z1889⟩,⟨(R u120 Z2762 120),(zp false [20,23,57] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z565,(zp true [22,37] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R u90 Z1287 90),(zp true [19,31,37] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,30,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u90 Z2988 90),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u90 Z920 90),(zp true [11,14,31] [] 0 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1459,(zp true [22,31,59] [] 0 0 (by decide)),Z1459,Z1459⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R u128 (R u120 (zu 63 1 [62,59,55] (by decide)) 120) 128)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 41 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1083,(zp true [11,38,62] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨(R u16 Z1639 16),(zp true [37,59,62] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(zp true [11,22] [16] 1 0 (by decide)),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1178,(zp true [14,35,59] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1964,(zp false [3,17,18] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u120 Z2816 120),(zp false [20,30,51] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [28,38] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [21,22,28] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3047,(zp false [30,33,51] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z968,(zp true [11,19,47] [] 0 0 (by decide)),Z968,Z968⟩,⟨(R Z1515 u94 94),(zp true [26,28,47] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 10 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1104,(zp true [14,19,38] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1769,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1769,Z1769⟩,⟨(R Z2650 u56 56),(zp false [18,20,57] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zp true [14,21] [16] 1 0 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1196,(zp true [14,47,61] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z2020,(zp false [3,18,39] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u128 (R u120 Z2875 120) 128),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨(R u16 Z730 16),(zp true [35,37] [32] 0 1 (by decide)),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1407,(zp true [21,31,35] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨Z994,(zp true [11,22,26] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1578,(zp true [26,47,61] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [6,20,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨(R Z193 u72 72),(m.conC 3 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1134,(zp true [14,21,62] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1850,(zp false [17,54] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u90 Z499 90),(zp true [19,26] [16] 1 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u120 Z1234 120),(zp true [19,22,28] [] 0 0 (by decide)),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u8 Z2062 8),(zp false [3,23,51] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z796 16),(zp true [38,61] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1433,(zp true [21,47,62] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨Z1016,(zp true [11,26,59] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1599,(zp true [31,35,47] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 24 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 27 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1024,(zp true [11,28,37] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1604,(zp true [31,37,41] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 57 3 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R (R Z1146 u70 70) u94 94),(zp true [14,22,41] [] 0 0 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1863,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1863,Z1863⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,51,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z512,(zp true [19,62] [16] 1 0 (by decide)),Z512,Z512⟩,⟨(R u120 Z1245 120),(zp true [19,26,31] [] 0 0 (by decide)),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u120 Z2078 120),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2946,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [41,62] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u90 Z1443 90),(zp true [22,26,61] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u128 (zu 61 1 [60,63,53] (by decide)) 128)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 35 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1063,(zp true [11,35,41] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1622,(zp true [35,41,47] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z343,(zb 62 0 (by decide)),Z343,Z343⟩,⟨Z1162,(zp true [14,31,35] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨bk109.1.1.2.1.2,(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2773 120),(zp false [20,27,51] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [22,61] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u90 Z1341 90),(zp true [19,35,41] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2177,(zp false [3,33,53] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u90 Z927 90),(zp true [11,14,47] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1471,(zp true [22,37,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R u128 (zu 63 1 [62,47,31] (by decide)) 128)⟩⟩,⟨⟨⟨Z88,(zb 42 0 (by decide)),Z88,Z88⟩,⟨Z1093,(zp true [11,47,59] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨(R u128 Z1669 128),(zp true [41,59,61] [] 0 0 (by decide)),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,30,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u8 Z360 8),(zp true [11,31] [16] 1 0 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1183,(zp true [14,37,61] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1981,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1981,Z1981⟩,⟨(R u120 Z2821 120),(zp false [20,51,54] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [28,61] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1371,(zp true [21,26,37] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3075 u64 64),(zp false [39,51,53] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z980,(zp true [11,21,26] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1528,(zp true [26,31,59] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk109.2.1.2.2.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 51 1 (by decide)),Z175,Z175⟩,⟨Z1109,(zp true [14,21,22] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1782,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),Z1782,Z1782⟩,⟨(R u120 Z2661 120),(zp false [18,23,53] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,28] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u8 Z1204 8),(zp true [19,21,28] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2046,(zp false [3,20,23] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u128 (R u120 Z2880 120) 128),(zp false [23,30,51] [] 0 0 (by decide)),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [35,61] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1412,(zp true [21,31,59] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z999,(zp true [11,22,38] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1583,(zp true [28,35,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R Z2483 u80 80),(zp false [6,23,39] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zb 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 29 3 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1028,(zp true [11,28,61] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1610,(zp true [31,37,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 59 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1150,(zp true [14,22,62] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1876,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z1876,Z1876⟩,⟨Z2734,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [21,31] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1276 u26 26),(zp true [19,26,62] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u120 Z2087 120),(zp false [3,27,53] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R Z2970 u26 26),(zp false [27,30,53] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [59,61] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1449,(zp true [22,28,47] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨(R u45 Z2312 45),(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 37 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1068,(zp true [11,37,38] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1626,(zp true [37,38,61] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z347 u72 72),(zb 62 3 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1166,(zp true [14,31,47] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1939,(zp false [3,6,27] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2785,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R Z612 u80 80),(zp true [26,38] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u90 Z1348 90),(zp true [19,38,62] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2200,(zp false [3,39,57] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z941,(zp true [11,19,21] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1504,(zp true [22,38,61] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨Z2329,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),Z2329,Z2329⟩,(R u128 (R u120 (zu 63 1 [61,55,31] (by decide)) 120) 128)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 44 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1097,(zp true [11,59,62] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,27] [40] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(zp true [11,41] [32] 0 1 (by decide)),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1188,(zp true [14,38,59] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨(R Z1993 u70 70),(zp false [3,17,53] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2839,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(zp true [31,38] [32] 0 1 (by decide)),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1384,(zp true [21,26,62] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u128 (zu 59 1 [58,63,51] (by decide)) 128)⟩,⟨⟨Z986,(zp true [11,21,37] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [26,37,41] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [6,17,53] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 53 1 (by decide)),Z182,Z182⟩,⟨Z1113,(zp true [14,21,35] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨bk107.1.1.2.2.1.2,(zp false [17,23] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2669,(zp false [18,27,51] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [14,41] [32] 0 1 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u8 Z1215 8),(zp true [19,21,38] [] 0 0 (by decide)),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2050,(zp false [3,20,53] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u120 Z2885 120),(zp false [23,33,39] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u16 Z783 16),(zp true [37,59] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1420,(zp true [21,37,41] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk109.2.2.2.2.1⟩,⟨⟨Z1003,(zp true [11,22,61] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1587,(zp true [28,47,59] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 31 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1036,(zp true [11,31,38] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1614,(zp true [31,41,47] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨Z2522,(zp false [17,18,53] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R Z272 u14 14),(m.conC 0 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1154,(zp true [14,26,47] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1886,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z1886,Z1886⟩,⟨(R Z2756 u56 56),(zp false [20,23,51] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [21,47] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u90 Z1283 90),(zp true [19,28,47] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u90 Z2979 90),(zp false [27,39,53] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z905 u26 26),(zp true [11,14,22] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u90 Z1453 90),(zp true [22,31,37] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 38 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1076,(zp true [11,37,61] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨(R u16 Z1631 16),(zp true [37,41,62] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.2.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z351 u72 72),(zp true [11,19] [32] 0 1 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1175,(zp true [14,35,37] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1956,(zp false [3,6,53] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R Z2809 u56 56),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z616 u80 80),(zp true [26,62] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [19,47,62] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2205,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),Z2205,Z2205⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z960,(zp true [11,19,31] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1510,(zp true [22,47,62] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R u128 (R u120 (zu 63 1 [55,47,31] (by decide)) 120) 128)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 47 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1101,(zp true [14,19,26] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1754,(zp false [3,39] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨Z2642,(zp false [18,20,27] [] 0 0 (by decide)),Z2642,Z2642⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(zp true [11,61] [32] 0 1 (by decide)),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1192,(zp true [14,41,61] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2006,(zp false [3,18,27] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u128 (R u120 Z2871 120) 128),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [31,59] [32] 0 1 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1397,(zp true [21,28,38] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u128 (zu 59 1 [63,51,27] (by decide)) 128)⟩,⟨⟨Z991,(zp true [11,21,59] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1575,(zp true [26,41,61] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [6,20,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 53 5 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1122,(zp true [14,21,47] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1837,(zp false [17,39] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨Z2678,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u78 Z496 78),(zp true [14,61] [16] 1 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1229,(zp true [19,21,61] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨(R u8 Z2056 8),(zp false [3,23,30] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨bk49.2.2.2.1.1,(zp false [23,39,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z787 16),(zp true [38,47] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1430,(zp true [21,41,47] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨Z1007,(zp true [11,26,37] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1591,(zp true [31,35,37] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u49 Z2505 49),(zp false [6,33,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 33 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1040,(zp true [11,31,61] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1618,(zp true [31,47,62] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z310 8),(m.conC 7 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1158,(zp true [14,28,37] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1890,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z1890,Z1890⟩,⟨(R u120 Z2763 120),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u16 Z566 16),(zp true [22,38] [32] 0 1 (by decide)),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1306,(zp true [19,31,38] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,30,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u90 Z2990 90),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z921,(zp true [11,14,35] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1464,(zp true [22,31,62] [] 0 0 (by decide)),Z1464,Z1464⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R u128 (zu 63 1 [62,59,47] (by decide)) 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 41 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1088,(zp true [11,41,47] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨(R u16 Z1642 16),(zp true [37,61,62] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u8 Z356 8),(zp true [11,22] [32] 0 1 (by decide)),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1179,(zp true [14,35,62] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1965,(zp false [3,17,20] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u120 Z2817 120),(zp false [20,30,53] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [28,41] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1360,(zp true [21,22,31] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3052,(zp false [30,39,51] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z969,(zp true [11,19,59] [] 0 0 (by decide)),Z969,Z969⟩,⟨(R Z1516 u94 94),(zp true [26,28,61] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 48 0 (by decide)),Z141,Z141⟩,⟨Z1105,(zp true [14,19,41] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1778,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z1778,Z1778⟩,⟨(R Z2651 u56 56),(zp false [18,23,27] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u8 Z372 8),(zp true [14,21] [32] 0 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1197,(zp true [14,47,62] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2021,(zp false [3,18,51] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u120 Z2876 120),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z764,(zp true [35,38] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1408,(zp true [21,31,37] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z995,(zp true [11,22,28] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1579,(zp true [26,47,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,20,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Z194,(zb 54 5 (by decide)),Z194,Z194⟩,⟨(R (R Z1142 u70 70) u94 94),(zp true [14,22,26] [] 0 0 (by decide)),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1853,(zp false [17,57] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.2.1.2.1,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u90 Z501 90),(zp true [19,26] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u120 Z1236 120),(zp true [19,22,31] [] 0 0 (by decide)),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u8 Z2064 8),(zp false [3,23,53] [] 0 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(zp true [38,62] [32] 0 1 (by decide)),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1434 u26 26),(zp true [22,26,28] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨Z1017,(zp true [11,26,61] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1600,(zp true [31,35,59] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,23,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 28 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1025,(zp true [11,28,41] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1606,(zp true [31,37,47] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 57 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R (R Z1147 u70 70) u94 94),(zp true [14,22,47] [] 0 0 (by decide)),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1866,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1866,Z1866⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,51,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [21,26] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1248 u72 72),(zp true [19,26,38] [] 0 0 (by decide)),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2080,(zp false [3,27,33] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2947,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [47,59] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1445,(zp true [22,28,31] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R u128 (zu 61 1 [63,57,53] (by decide)) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 35 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,(zp true [11,35,47] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1623,(zp true [35,47,59] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z344,(m.conC 6 (by decide)),Z344,Z344⟩,⟨Z1163,(zp true [14,31,37] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2774 120),(zp false [20,27,53] [] 0 0 (by decide)),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z579,(zp true [22,62] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R u90 Z1342 90),(zp true [19,35,62] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2178,(zp false [3,39,51] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u90 Z929 90),(zp true [11,14,59] [] 0 0 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1477,(zp true [22,37,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R u128 (R u120 (zu 63 1 [61,59,55] (by decide)) 120) 128)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 42 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1094,(zp true [11,47,61] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [47,59,61] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zp true [11,31] [32] 0 1 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1184,(zp true [14,37,62] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1990,(zp false [3,17,30] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R u120 Z2822 120),(zp false [20,51,57] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [28,62] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1381,(zp true [21,26,38] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z983,(zp true [11,21,28] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1534,(zp true [26,31,62] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [6,17,23] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 51 4 (by decide)),Z176,Z176⟩,⟨Z1110,(zp true [14,21,26] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1784,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z1784,Z1784⟩,⟨Z2662,(zp false [18,23,54] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z455,(zp true [14,31] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u8 Z1207 8),(zp true [19,21,31] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2047,(zp false [3,20,27] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u128 (R u120 Z2881 120) 128),(zp false [23,30,53] [] 0 0 (by decide)),(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [37,38] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1413,(zp true [21,31,61] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,bk109.2.2.1.2.2.2⟩,⟨⟨Z1000,(zp true [11,22,41] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1584,(zp true [28,37,41] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,23,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 30 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1029,(zp true [11,28,62] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1611,(zp true [31,38,47] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 59 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1151,(zp true [14,26,28] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1877,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z1877,Z1877⟩,⟨Z2752,(zp false [20,23,30] [] 0 0 (by decide)),Z2752,Z2752⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [21,37] [16] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1278 u26 26),(zp true [19,28,31] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u120 Z2089 120),(zp false [3,27,54] [] 0 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R Z2971 u26 26),(zp false [27,33,39] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z883,(zp true [61,62] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R u90 Z1450 90),(zp true [22,28,59] [] 0 0 (by decide)),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 37 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1070,(zp true [11,37,41] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1627,(zp true [37,41,47] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z348 u72 72),(zb 62 4 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1167,(zp true [14,31,59] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1943,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1943,Z1943⟩,⟨Z2787,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z613 u80 80),(zp true [26,41] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u90 Z1349 90),(zp true [19,41,47] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2201,(zp false [3,51,54] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z957,(zp true [11,19,22] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1506,(zp true [22,41,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(R u128 (zu 63 1 [61,47,31] (by decide)) 128)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1098,(zp true [11,61,62] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,27] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u8 Z365 8),(zp true [11,47] [16] 1 0 (by decide)),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1189,(zp true [14,38,62] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨(R Z1994 u70 70),(zp false [3,17,54] [] 0 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2867 120),(zp false [23,27,30] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [31,41] [32] 0 1 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1385,(zp true [21,28,31] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R u128 (zu 59 1 [58,63,27] (by decide)) 128)⟩,⟨⟨Z988,(zp true [11,21,38] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1572,(zp true [26,37,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [6,18,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨Z183,(zb 53 2 (by decide)),Z183,Z183⟩,⟨Z1114,(zp true [14,21,37] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨bk107.1.1.2.2.1.1,(zp false [17,23] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2671 120),(zp false [18,27,53] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [14,47] [16] 1 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u8 Z1218 8),(zp true [19,21,41] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2051,(zp false [3,23,24] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u128 (R u120 Z2886 120) 128),(zp false [23,33,51] [] 0 0 (by decide)),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨(R u16 Z784 16),(zp true [37,61] [32] 0 1 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1421,(zp true [21,37,47] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z1004,(zp true [11,22,62] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1588,(zp true [28,47,61] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 31 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1037,(zp true [11,31,41] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1615,(zp true [31,41,59] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z300,(m.conC 1 (by decide)),Z300,Z300⟩,⟨Z1155,(zp true [14,26,59] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1887,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z1887,Z1887⟩,⟨(R Z2757 u56 56),(zp false [20,23,53] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [22,31] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u90 Z1284 90),(zp true [19,28,62] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u90 Z2982 90),(zp false [27,53,54] [] 0 0 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z907 u26 26),(zp true [11,14,26] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u90 Z1454 90),(zp true [22,31,38] [] 0 0 (by decide)),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 38 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1077,(zp true [11,37,62] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨(R u16 Z1633 16),(zp true [37,47,61] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z352,(zp true [11,21] [16] 1 0 (by decide)),Z352,Z352⟩,⟨Z1176,(zp true [14,35,41] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1959,(zp false [3,9,27] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R Z2810 u56 56),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z617 u80 80),(zp true [28,31] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [19,59,62] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2206,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),Z2206,Z2206⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z962,(zp true [11,19,37] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R Z1513 u94 94),(zp true [22,59,62] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R u128 (zl 63 1 [62,61,59,47,31] (by decide)) 128)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 47 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1102,(zp true [14,19,28] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1755,(zp false [3,39] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨Z2648,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z369 8),(zp true [11,62] [16] 1 0 (by decide)),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1193,(zp true [14,41,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2017,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2017,Z2017⟩,⟨(R u120 Z2873 120),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(zp true [31,61] [32] 0 1 (by decide)),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1398,(zp true [21,28,47] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨(R u107 Z2241 107),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 (zu 59 1 [63,43,27] (by decide)) 128)⟩,⟨⟨Z992,(zp true [11,21,61] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1576,(zp true [26,41,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [6,20,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨(R Z190 u72 72),(zb 54 0 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1125,(zp true [14,21,59] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1840,(zp false [17,53] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨Z2681,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [14,61] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u120 Z1231 120),(zp true [19,21,62] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u8 Z2058 8),(zp false [3,23,33] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨bk49.2.2.2.2.2.2,(zp false [23,51,53] [] 0 0 (by decide)),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(zp true [38,59] [32] 0 1 (by decide)),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1431,(zp true [21,47,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z1008,(zp true [11,26,41] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1592,(zp true [31,35,38] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.1.2.1,(zp false [6,53,54] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 33 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1041,(zp true [11,31,62] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1619,(zp true [31,59,62] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk49.1.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z320,(zb 61 2 (by decide)),Z320,Z320⟩,⟨Z1159,(zp true [14,28,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk45.1.1.2.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2764 120),(zp false [20,27,30] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z568,(zp true [22,41] [32] 0 1 (by decide)),Z568,Z568⟩,⟨(R u90 Z1335 90),(zp true [19,31,47] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2155,(zp false [3,30,51] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u90 Z2991 90),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u90 Z923 90),(zp true [11,14,37] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1466,(zp true [22,35,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u128 (zu 63 1 [62,59,31] (by decide)) 128)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1089,(zp true [11,41,59] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨(R Z1647 u64 64),(zp true [38,41,47] [] 0 0 (by decide)),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2575,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z357 8),(zp true [11,26] [32] 0 1 (by decide)),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1180,(zp true [14,37,41] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1966,(zp false [3,17,23] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u120 Z2818 120),(zp false [20,30,57] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [28,47] [16] 1 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1361,(zp true [21,22,37] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3067,(zp false [30,51,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z970,(zp true [11,19,61] [] 0 0 (by decide)),Z970,Z970⟩,⟨(R Z1517 u94 94),(zp true [26,28,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.2.2.1.1.2,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 48 2 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1106,(zp true [14,19,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1779,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z1779,Z1779⟩,⟨Z2652,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2652,Z2652⟩⟩,⟨⟨Z406,(zp true [14,22] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1198,(zp true [14,61,62] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z2038,(zp false [3,18,53] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z767,(zp true [35,41] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1409,(zp true [21,31,38] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z996,(zp true [11,22,31] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1580,(zp true [26,61,62] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨Z2435,(zp false [6,23,27] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(m.conC 9 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1143 u94 94),(zp true [14,22,28] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1856,(zp false [20,23] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.1.1,(zp false [18,30,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [19,35] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1238,(zp true [19,22,47] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R u8 Z2067 8),(zp false [3,23,57] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [41,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u90 Z1440 90),(zp true [22,26,31] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨Z1018,(zp true [11,26,62] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1601,(zp true [31,35,61] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 29 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1026,(zp true [11,28,47] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨Z1608,(zp true [31,37,59] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1148,(zp true [14,22,59] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1870,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1870,Z1870⟩,⟨bk113.2.1.2.2.2.1,(zp false [18,53,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [21,26] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1254,(zp true [19,26,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u120 Z2081 120),(zp false [3,27,39] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2958,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [47,61] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1447,(zp true [22,28,35] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨Z35,(zb 35 2 (by decide)),Z35,Z35⟩,⟨Z1065,(zp true [11,35,59] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1624,(zp true [35,47,61] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z345,(zb 62 1 (by decide)),Z345,Z345⟩,⟨Z1164,(zp true [14,31,38] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2775 120),(zp false [20,27,54] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [26,28] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u90 Z1343 90),(zp true [19,37,61] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2195,(zp false [3,39,53] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z932,(zp true [11,14,61] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1490,(zp true [22,37,61] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R u128 (zu 63 1 [61,59,47] (by decide)) 128)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 42 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1095,(zp true [11,47,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [47,59,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.1.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zp true [11,37] [32] 0 1 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1185,(zp true [14,38,41] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R Z1991 u70 70),(zp false [3,17,39] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 Z2823 120),(zp false [20,53,57] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [31,35] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1382,(zp true [21,26,47] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z984,(zp true [11,21,31] [] 0 0 (by decide)),Z984,Z984⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [26,35,41] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.2.1.2.1.2,(zp false [6,17,27] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨Z177,(zb 51 5 (by decide)),Z177,Z177⟩,⟨Z1111,(zp true [14,21,28] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2663,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z2663,Z2663⟩⟩,⟨⟨Z459,(zp true [14,37] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R u8 Z1209 8),(zp true [19,21,35] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2048,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2048,Z2048⟩,⟨(R u128 (R u120 Z2883 120) 128),(zp false [23,30,54] [] 0 0 (by decide)),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z776,(zp true [37,41] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1418,(zp true [21,31,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z1001,(zp true [11,22,47] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1585,(zp true [28,37,62] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.1.1.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1031,(zp true [11,31,35] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1612,(zp true [31,38,59] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.1.1.1.1,(zp false [17,18,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z244 u70 70),(m.conC 8 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1152,(zp true [14,26,31] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1884,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),Z1884,Z1884⟩,⟨Z2754,(zp false [20,23,33] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [21,37] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1279 u26 26),(zp true [19,28,35] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u120 Z2092 120),(zp false [3,27,57] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R Z2972 u26 26),(zp false [27,33,53] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z899,(zp true [11,14,19] [] 0 0 (by decide)),Z899,Z899⟩,⟨(R u90 Z1451 90),(zp true [22,28,61] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 37 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1071,(zp true [11,37,47] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨(R u16 Z1628 16),(zp true [37,41,59] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z349 u72 72),(zb 62 5 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1168,(zp true [14,31,61] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1949,(zp false [3,6,39] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2807,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2807,Z2807⟩⟩,⟨⟨(R Z614 u80 80),(zp true [26,47] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u90 Z1353 90),(zp true [19,47,59] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2203,(zp false [3,53,54] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.2.1.1,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z958,(zp true [11,19,26] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1507,(zp true [22,47,59] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R u128 (R u120 (zu 63 1 [59,55,47] (by decide)) 120) 128)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 47 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1099,(zp true [14,19,21] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1731,(zp false [3,27] [46] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2626,(zp false [17,53,54] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z366 8),(zp true [11,47] [32] 0 1 (by decide)),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1190,(zp true [14,41,47] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨(R Z1995 u70 70),(zp false [3,17,57] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u128 (R u120 Z2868 120) 128),(zp false [23,27,51] [] 0 0 (by decide)),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [31,47] [16] 1 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1388,(zp true [21,28,35] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u128 (zu 59 1 [57,63,51] (by decide)) 128)⟩,⟨⟨Z989,(zp true [11,21,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1573,(zp true [26,37,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨Z187,(zb 53 3 (by decide)),Z187,Z187⟩,⟨Z1115,(zp true [14,21,38] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2672 120),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [14,47] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1223 u56 56),(zp true [19,21,47] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u8 Z2053 8),(zp false [3,23,27] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u120 Z2889 120),(zp false [23,33,57] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(zp true [37,62] [32] 0 1 (by decide)),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1422,(zp true [21,37,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk109.2.2.1.2.1⟩,⟨⟨Z1005,(zp true [11,26,28] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1589,(zp true [28,47,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 11 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1038,(zp true [11,31,47] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1616,(zp true [31,47,59] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk49.1.2.2.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u8 Z308 8),(zb 61 0 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1156,(zp true [14,26,62] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1888,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),Z1888,Z1888⟩,⟨Z2759,(zp false [20,23,54] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [22,35] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u90 Z1286 90),(zp true [19,31,35] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u90 Z2987 90),(zp false [27,53,57] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z908 u26 26),(zp true [11,14,28] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u90 Z1455 90),(zp true [22,31,47] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk109.2.1.1.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R u128 (R u120 (zu 63 1 [62,61,55] (by decide)) 120) 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 38 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1078,(zp true [11,38,47] [] 0 0 (by decide)),Z1078,Z1078⟩,⟨(R u16 Z1637 16),(zp true [37,47,62] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u8 Z354 8),(zp true [11,21] [32] 0 1 (by decide)),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1177,(zp true [14,35,47] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1962,(zp false [3,9,39] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u120 Z2815 120),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [28,35] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [21,22,26] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [30,33,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z967,(zp true [11,19,41] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R Z1514 u94 94),(zp true [26,28,31] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 47 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1103,(zp true [14,19,31] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1756,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1756,Z1756⟩,⟨(R Z2649 u56 56),(zp false [18,20,53] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zp true [11,62] [32] 0 1 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1194,(zp true [14,47,59] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2018,(zp false [3,18,30] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u128 (R u120 Z2874 120) 128),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z724,(zp true [31,62] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1400,(zp true [21,28,62] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨Z2242,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z2242,Z2242⟩,(zu 59 1 [51,43,27] (by decide))⟩,⟨⟨Z993,(zp true [11,21,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1577,(zp true [26,47,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨(R Z192 u72 72),(zb 54 2 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1128,(zp true [14,21,61] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1849,(zp false [17,53] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z498 78),(zp true [14,62] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1232,(zp true [19,22,26] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z2060,(zp false [3,23,39] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨bk113.2.2.2.1.2.2,(zp false [23,53,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(zp true [38,61] [32] 0 0 (by decide)),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1432,(zp true [21,47,61] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zu 61 0 [53,45,29] (by decide))⟩,⟨⟨Z1009,(zp true [11,26,47] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1593,(zp true [31,35,41] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 33 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1042,(zp true [11,35,37] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1620,(zp true [35,37,41] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z340,(zb 61 3 (by decide)),Z340,Z340⟩,⟨Z1160,(zp true [14,28,61] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨bk109.1.1.2.1.1,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2771 120),(zp false [20,27,33] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u16 Z571 16),(zp true [22,47] [32] 0 1 (by decide)),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u90 Z1336 90),(zp true [19,31,59] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2175,(zp false [3,30,53] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2993,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z2993,Z2993⟩⟩,⟨⟨(R u90 Z924 90),(zp true [11,14,38] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1467,(zp true [22,35,61] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R u128 (R u120 (zu 63 1 [62,55,47] (by decide)) 120) 128)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1090,(zp true [11,41,61] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨(R u128 Z1658 128),(zp true [41,47,59] [] 0 0 (by decide)),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zp true [11,28] [16] 1 0 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1181,(zp true [14,37,47] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1967,(zp false [3,17,24] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u120 Z2819 120),(zp false [20,39,53] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [28,47] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1362,(zp true [21,26,28] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u43 Z2225 43),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3073 u64 64),(zp false [30,53,57] [] 0 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z971,(zp true [11,19,62] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1521,(zp true [26,31,38] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 48 5 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1107,(zp true [14,19,59] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1780,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z1780,Z1780⟩,⟨(R u120 Z2659 120),(zp false [18,23,30] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,26] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1199,(zp true [19,21,22] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z2043,(zp false [3,18,54] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u120 Z2878 120),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [35,47] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1410,(zp true [21,31,41] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,bk45.2.2.2.1.1⟩,⟨⟨Z997,(zp true [11,22,35] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1581,(zp true [28,31,47] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R Z2456 u64 64),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.1,(zb 57 0 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨(R Z1144 u70 70),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1859,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1859,Z1859⟩,⟨bk113.2.2.2.1.1,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z503 78),(zp true [19,47] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u120 Z1240 120),(zp true [19,22,62] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2076,(zp false [3,24,27] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [41,59] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u90 Z1441 90),(zp true [22,26,47] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨Z1021,(zp true [11,28,31] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1602,(zp true [31,35,62] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 26 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
