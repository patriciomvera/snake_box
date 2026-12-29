import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s34258 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17144228196536) (lf 6274243931687944) (lf 3589)) (node (lf 7612489329617032) (lf 11979780283432) (lf 6697697913892906) (lf 7612489329617032)) (node (lf 7126927893) (lf 6415121007530008) (lf 7126927893) (lf 7126927893)) (node (lf 42515) (lf 8738254608165934) (lf 42515) (lf 42515))) (node (node (lf 4757210232804084740) (lf 208165) (lf 6274519346467852) (lf 4757210232804084740)) (node (lf 30645766818) (lf 27700010036) (lf 30645766818) (lf 30645766818)) (node (lf 33334586536) (lf 8458288505067544) (lf 33334586536) (lf 33334586536)) (node (lf 108187) (lf 17072526508084) (lf 108187) (lf 108187))) (node (node (lf 6316367371) (lf 215375) (lf 6203739358644244) (lf 6316367371)) (node (lf 87595) (lf 17069861826636) (lf 87595) (lf 87595)) (node (lf 14112034373) (lf 14589757521950) (lf 14112034373) (lf 14112034373)) (node (lf 61197991) (lf 14596199980096) (lf 61197991) (lf 61197991))) (node (node (lf 47000211) (lf 26210235408) (lf 14318389207096) (lf 47000211)) (node (lf 25681548943) (lf 16512031152144) (lf 25681548943) (lf 25681548943)) (node (lf 6020685853485730830) (lf 14179586563116) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62770895) (lf 28364587050) (lf 62770895) (lf 62770895)))) (node (node (node (lf 83595) (lf 201607) (lf 12662665670664) (lf 83595)) (node (lf 79501) (lf 24470383660) (lf 8386136275182640) (lf 79501)) (node (lf 5588619561984085014) (lf 14588952205336) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 45591) (lf 7895341500241966) (lf 45591) (lf 45591))) (node (node (lf 27022135941) (lf 220463) (lf 6697693887361036) (lf 27022135941)) (node (lf 8104935923207842) (lf 14592999467062) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8740691487) (lf 11978407434270) (lf 8740691487) (lf 8740691487)) (node (lf 59089056) (lf 7895342573983798) (lf 59089056) (lf 59089056))) (node (node (lf 27829019279) (lf 211297) (lf 8174888844025876) (lf 27829019279)) (node (lf 16103756350602) (lf 16522768597027) (lf 16103756350602) (lf 16103756350602)) (node (lf 31327621829) (lf 8458426749328414) (lf 31327621829) (lf 31327621829)) (node (lf 6489413298764681256) (lf 8459669337063496) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 55913107) (lf 13421544225816) (lf 6204153822991396) (lf 55913107)) (node (lf 6589010449) (lf 15412515334160) (lf 6589010449) (lf 6589010449)) (node (lf 13040393805) (lf 13768341875756) (lf 13040393805) (lf 13040393805)) (node (lf 29678129) (lf 28364560426) (lf 29678129) (lf 29678129)))) (node (node (node (lf 37032581) (lf 208141) (lf 6202638773266444) (lf 37032581)) (node (lf 11016497343630) (lf 30089959459) (lf 8175854943239218) (lf 11016497343630)) (node (lf 8668436978558118) (lf 15413589075992) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 111193) (lf 26862449716) (lf 111193) (lf 111193))) (node (node (lf 40704651) (lf 198969) (lf 11703823127566) (lf 40704651)) (node (lf 7661177353) (lf 30115938362) (lf 7661177353) (lf 7661177353)) (node (lf 36419) (lf 7048852832017438) (lf 36419) (lf 36419)) (node (lf 124647) (lf 14045636759610) (lf 124647) (lf 124647))) (node (node (lf 6581132809) (lf 200045) (lf 13491071125540) (lf 6581132809)) (node (lf 8468586027) (lf 7047339124469776) (lf 8468586027) (lf 8468586027)) (node (lf 54368971) (lf 16515252377640) (lf 54368971) (lf 54368971)) (node (lf 8742248285587624) (lf 8741145926484052) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 40185479) (lf 14182424550424) (lf 7331015810904100) (lf 40185479)) (node (lf 5480322201191733288) (lf 14038120562704) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 13040390673) (lf 32241647660) (lf 13040390673) (lf 13040390673)) (node (lf 64874163) (lf 15971286831160) (lf 64874163) (lf 64874163)))) (node (node (node (lf 43848327) (lf 213273) (lf 6203738284902412) (lf 43848327)) (node (lf 18979) (lf 13767291998254) (lf 18979) (lf 18979)) (node (lf 8739121705) (lf 16513104901144) (lf 8739121705) (lf 8739121705)) (node (lf 65389273) (lf 15420031537204) (lf 65389273) (lf 65389273))) (node (node (lf 9434640309819908) (lf 202053) (lf 6697144399978510) (lf 9434640309819908)) (node (lf 24876765861) (lf 32263430208) (lf 24876765861) (lf 24876765861)) (node (lf 8036632798268098) (lf 12528167971870) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 26511909) (lf 16521157978170) (lf 26511909) (lf 26511909))) (node (node (lf 28089588361) (lf 217465) (lf 15965777612842) (lf 28089588361)) (node (lf 5444222897855681574) (lf 8455126335372304) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 5984586550283110412) (lf 13766462832680) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 6561189211801688108) (lf 15971275296780) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 9857679021583368) (lf 26213908510) (lf 8175028698899494) (lf 9857679021583368)) (node (lf 15449483827) (lf 8741136799678480) (lf 15449483827) (lf 15449483827)) (node (lf 28105347729) (lf 16521157978156) (lf 28105347729) (lf 28105347729)) (node (lf 65400503) (lf 11291504691208) (lf 65400503) (lf 65400503))))) (node (node (node (node (lf 9735) (lf 126190) (lf 6485625043702792) (lf 9735)) (node (lf 8140299) (lf 26216526888) (lf 12667229073450) (lf 8140299)) (node (lf 93751) (lf 7259545943953432) (lf 93751) (lf 93751)) (node (lf 108179) (lf 16516057691182) (lf 108179) (lf 108179))) (node (node (lf 4758337233298133510) (lf 207143) (lf 7330050516997132) (lf 4758337233298133510)) (node (lf 7394316839) (lf 30107549748) (lf 7394316839) (lf 7394316839)) (node (lf 33334579352) (lf 8458425944022040) (lf 33334579352) (lf 33334579352)) (node (lf 25475661) (lf 16517131433014) (lf 25475661) (lf 25475661))) (node (node (lf 10611334663) (lf 203089) (lf 6203876797598740) (lf 10611334663)) (node (lf 7930664459) (lf 15420862808142) (lf 7930664459) (lf 7930664459)) (node (lf 10890807817) (lf 7261745772531742) (lf 10890807817) (lf 10890807817)) (node (lf 60657319) (lf 16521157978176) (lf 60657319) (lf 60657319))) (node (node (lf 76309) (lf 14044983498768) (lf 14319999819844) (lf 76309)) (node (lf 32128196263) (lf 11976533105680) (lf 32128196263) (lf 32128196263)) (node (lf 32132931271) (lf 17065815596076) (lf 32132931271) (lf 32132931271)) (node (lf 123505) (lf 55394412) (lf 123505) (lf 123505)))) (node (node (node (lf 6836920372497540) (lf 209815) (lf 8177086256685064) (lf 6836920372497540)) (node (lf 76429) (lf 16799779) (lf 12668034379824) (lf 76429)) (node (lf 33200369331) (lf 11977606847512) (lf 33200369331) (lf 33200369331)) (node (lf 6165082517612825622) (lf 7895891256059950) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 27022144137) (lf 197939) (lf 12663202541580) (lf 27022144137)) (node (lf 86569) (lf 16518894641206) (lf 86569) (lf 86569)) (node (lf 8470158879) (lf 21223200798) (lf 8470158879) (lf 8470158879)) (node (lf 51779) (lf 8458842287417398) (lf 51779) (lf 51779))) (node (node (lf 27824823943) (lf 218465) (lf 12251959419924) (lf 27824823943)) (node (lf 6051088909) (lf 17072537792608) (lf 6051088909) (lf 6051088909)) (node (lf 31325522569) (lf 8459663699918878) (lf 31325522569) (lf 31325522569)) (node (lf 33481412265) (lf 7895895282591820) (lf 33481412265) (lf 33481412265))) (node (node (lf 55913093) (lf 13423691717656) (lf 7330053738222628) (lf 55913093)) (node (lf 15179472401) (lf 7471613176998928) (lf 15179472401) (lf 15179472401)) (node (lf 15187877449) (lf 16806956) (lf 15187877449) (lf 15187877449)) (node (lf 32409244369) (lf 14525357128752) (lf 32409244369) (lf 32409244369)))) (node (node (node (lf 43326085) (lf 208143) (lf 11291505739788) (lf 43326085)) (node (lf 13078081645710) (lf 32255041580) (lf 16379155109938) (lf 13078081645710)) (node (lf 8668436843023510) (lf 7049401782529048) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 23374361) (lf 32241644596) (lf 23374361) (lf 23374361))) (node (node (lf 53288587) (lf 215355) (lf 13078212672526) (lf 53288587)) (node (lf 14107828777) (lf 33337176122) (lf 14107828777) (lf 14107828777)) (node (lf 100933) (lf 8737702704864286) (lf 100933) (lf 100933)) (node (lf 120515) (lf 16519547359290) (lf 120515) (lf 120515))) (node (node (lf 9573450028423176) (lf 197999) (lf 16377289169956) (lf 9573450028423176)) (node (lf 8468585999) (lf 7891764060893200) (lf 8468585999) (lf 8468585999)) (node (lf 54367883) (lf 8737704047041576) (lf 54367883) (lf 54367883)) (node (lf 8742248285049000) (lf 14522662278152) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 41758343) (lf 16514591809560) (lf 14315691221028) (lf 41758343)) (node (lf 32392961705) (lf 16512031162384) (lf 32392961705) (lf 32392961705)) (node (lf 28105874121) (lf 14595394670636) (lf 28105874121) (lf 28105874121)) (node (lf 127701) (lf 28374521936) (lf 127701) (lf 127701)))) (node (node (node (lf 52240007) (lf 220441) (lf 6907425731921932) (lf 52240007)) (node (lf 84643) (lf 15416559452206) (lf 84643) (lf 84643)) (node (lf 16255314473) (lf 14176633782296) (lf 16255314473) (lf 16255314473)) (node (lf 65385113) (lf 14595931543604) (lf 65385113) (lf 65385113))) (node (node (lf 53813901) (lf 206151) (lf 7331837491841038) (lf 53813901)) (node (lf 31321313957) (lf 14183106911304) (lf 31321313957) (lf 31321313957)) (node (lf 8036632797480068) (lf 8456777481874462) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 117445) (lf 17074673999930) (lf 117445) (lf 117445))) (node (node (lf 28093784713) (lf 201607) (lf 12668048011312) (lf 28093784713)) (node (lf 25682075307) (lf 11564216242192) (lf 25682075307) (lf 25682075307)) (node (lf 28105345677) (lf 7191378370007080) (lf 28105345677) (lf 28105345677)) (node (lf 12885191691914286) (lf 28361959444) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 24870465173) (lf 14178131155998) (lf 6274935689863210) (lf 24870465173)) (node (lf 5514450355327091730) (lf 10878092065816) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 32405562057) (lf 17074673999916) (lf 32405562057) (lf 32405562057)) (node (lf 126647) (lf 12253577372680) (lf 126647) (lf 126647))))) (node (node (node (node (lf 75397) (lf 64609470) (lf 7330462296989704) (lf 75397)) (node (lf 79507) (lf 15415754145832) (lf 8177090820087850) (lf 79507)) (node (lf 8470687271) (lf 8737289582694424) (lf 8470687271) (lf 8470687271)) (node (lf 11969020535546900) (lf 14179586572334) (lf 11969020535546900) (lf 11969020535546900))) (node (node (lf 27015844487) (lf 203051) (lf 6486037897437196) (lf 27015844487)) (node (lf 5299825134215644166) (lf 32263430196) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 11056284949046298) (lf 8740313239693336) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 48671) (lf 14180660314166) (lf 48671) (lf 48671))) (node (node (lf 21378702987) (lf 218453) (lf 6485626654315540) (lf 21378702987)) (node (lf 5370334616419582986) (lf 17070130262094) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 5911824443228325896) (lf 8739489411272734) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16270021161) (lf 17074673999936) (lf 16270021161) (lf 16270021161))) (node (node (lf 7120103941) (lf 14587878475280) (lf 27959285840) (lf 7120103941)) (node (lf 8386960926002318) (lf 8737700825816080) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 32132402831) (lf 26862446636) (lf 32132402831) (lf 32132402831)) (node (lf 15195757105) (lf 14522670142502) (lf 15195757105) (lf 15195757105)))) (node (node (node (lf 9703941) (lf 198921) (lf 11014211902476) (lf 9703941)) (node (lf 10069194215795726) (lf 26886311980) (lf 15966569287728) (lf 10069194215795726)) (node (lf 24878337687) (lf 8456226920750104) (lf 24878337687) (lf 24878337687)) (node (lf 111255) (lf 8741140826210350) (lf 111255) (lf 111255))) (node (node (lf 7048439726935172) (lf 212277) (lf 14312469995532) (lf 7048439726935172)) (node (lf 14103629349) (lf 51150906) (lf 14103629349) (lf 14103629349)) (node (lf 50159263) (lf 14589757511710) (lf 50159263) (lf 50159263)) (node (lf 54851) (lf 8742241411588150) (lf 54851) (lf 54851))) (node (node (lf 7259957204161670) (lf 202083) (lf 8389843368857620) (lf 7259957204161670)) (node (lf 14642600485) (lf 5569595485728784) (lf 14642600485) (lf 14642600485)) (node (lf 8177645701663940) (lf 12529507522600) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33481411273) (lf 8741144852742220) (lf 33481411273) (lf 33481411273))) (node (node (lf 14430743) (lf 21917365272) (lf 6486041118662692) (lf 14430743)) (node (lf 8737020433) (lf 19344159760) (lf 8737020433) (lf 8737020433)) (node (lf 15187877393) (lf 30089966636) (lf 15187877393) (lf 15187877393)) (node (lf 32408981712) (lf 12668296261682) (lf 32408981712) (lf 32408981712)))) (node (node (node (lf 51726981) (lf 216337) (lf 12253578421260) (lf 51726981)) (node (lf 21650813585) (lf 33317488172) (lf 15967643029560) (lf 21650813585)) (node (lf 7664855577) (lf 8456776676568088) (lf 7664855577) (lf 7664855577)) (node (lf 31765065) (lf 27669332020) (lf 31765065) (lf 31765065))) (node (node (lf 72205) (lf 213313) (lf 6696319766251534) (lf 72205)) (node (lf 24874667685) (lf 27431573568) (lf 24874667685) (lf 24874667685)) (node (lf 13578312261) (lf 13765120649246) (lf 13578312261) (lf 13578312261)) (node (lf 100003) (lf 15420568410170) (lf 100003) (lf 100003))) (node (node (lf 9575653213214728) (lf 209263) (lf 12666705834022) (lf 9575653213214728)) (node (lf 6319525391) (lf 6132957760207888) (lf 6319525391) (lf 6319525391)) (node (lf 14649955909) (lf 16515252381736) (lf 14649955909) (lf 14649955909)) (node (lf 29152811) (lf 14519710525452) (lf 29152811) (lf 29152811))) (node (node (lf 78361) (lf 26213898270) (lf 6485629070234662) (lf 78361)) (node (lf 32258743464) (lf 7473262444452880) (lf 32258743464) (lf 32258743464)) (node (lf 30253883081) (lf 15420568410156) (lf 30253883081) (lf 30253883081)) (node (lf 126583) (lf 6202088480577544) (lf 126583) (lf 126583)))) (node (node (node (lf 70153) (lf 217375) (lf 5992769489751052) (lf 70153)) (node (lf 84517) (lf 17068648362030) (lf 84517) (lf 84517)) (node (lf 16257413657) (lf 17062862815256) (lf 16257413657) (lf 16257413657)) (node (lf 47643) (lf 14596199980084) (lf 47643) (lf 47643))) (node (node (lf 4165213707) (lf 216393) (lf 11703824700436) (lf 4165213707)) (node (lf 31319216777) (lf 17069316567112) (lf 31319216777) (lf 31319216777)) (node (lf 20745735) (lf 14039999607838) (lf 20745735) (lf 20745735)) (node (lf 29151847) (lf 15420031537216) (lf 29151847) (lf 29151847))) (node (node (lf 7330463521249416) (lf 11221713563664) (lf 15966582919216) (lf 7330463521249416)) (node (lf 23802498703) (lf 19341006864) (lf 23802498703) (lf 23802498703)) (node (lf 27567687820) (lf 8459665042096168) (lf 27567687820) (lf 27567687820)) (node (lf 32409245359) (lf 14524544479252) (lf 32409245359) (lf 32409245359))) (node (node (lf 24872563349) (lf 15415081746462) (lf 7330466860392490) (lf 24872563349)) (node (lf 32662972051) (lf 7188490004479000) (lf 32662972051) (lf 32662972051)) (node (lf 8459670569720008) (lf 14179586566190) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 31773241) (lf 21510543368) (lf 31773241) (lf 31773241))))) (node (node (node (node (lf 75399) (lf 29672001) (lf 7330599735944200) (lf 75399)) (node (lf 42284693) (lf 23396637740) (lf 6697286402335792) (lf 42284693)) (node (lf 15986353703) (lf 20417894424) (lf 15986353703) (lf 15986353703)) (node (lf 14872050501780) (lf 17065815605294) (lf 14872050501780) (lf 14872050501780))) (node (node (lf 20573393541) (lf 210223) (lf 12113446723596) (lf 20573393541)) (node (lf 24606232199) (lf 26220196918) (lf 24606232199) (lf 24606232199)) (node (lf 8740697647) (lf 11566090047518) (lf 8740697647) (lf 8740697647)) (node (lf 30255981217) (lf 7191380249055286) (lf 30255981217) (lf 30255981217))) (node (node (lf 23526186631) (lf 217431) (lf 6486038971179028) (lf 23526186631)) (node (lf 23398794378) (lf 16521157978179) (lf 23398794378) (lf 23398794378)) (node (lf 27030030985) (lf 8458289310373918) (lf 27030030985) (lf 27030030985)) (node (lf 6489413298765219880) (lf 8458432386473032) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 9716662359303172) (lf 16518884679696) (lf 6274247689784356) (lf 9716662359303172)) (node (lf 8737021485) (lf 13763241601040) (lf 8737021485) (lf 8737021485)) (node (lf 16383207115918) (lf 32241641516) (lf 16383207115918) (lf 16383207115918)) (node (lf 29678185) (lf 14523744937002) (lf 29678185) (lf 29678185)))) (node (node (node (lf 18094597) (lf 208137) (lf 11015017211916) (lf 18094597)) (node (lf 5155429569463331854) (lf 27691621420) (lf 8175442626375730) (lf 5155429569463331854)) (node (lf 33201942195) (lf 20417898520) (lf 33201942195) (lf 33201942195)) (node (lf 126663) (lf 15417615608884) (lf 126663) (lf 126663))) (node (node (lf 3938827) (lf 213303) (lf 5991532807596046) (lf 3938827)) (node (lf 14103629321) (lf 27700010042) (lf 14103629321) (lf 14103629321)) (node (lf 17071665) (lf 11978409008158) (lf 17071665) (lf 17071665)) (node (lf 124645) (lf 28476211258) (lf 124645) (lf 124645))) (node (node (lf 74257) (lf 202089) (lf 12116681580580) (lf 74257)) (node (lf 10562739784406052) (lf 10464701460496) (lf 10562739784406052) (lf 10562739784406052)) (node (lf 8177645701663880) (lf 14041341777960) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33483510441) (lf 8459670142369870) (lf 33483510441) (lf 33483510441))) (node (node (lf 14433815) (lf 13770107686936) (lf 6486178557617188) (lf 14433815)) (node (lf 15183667753) (lf 15412515337232) (lf 15183667753) (lf 15183667753)) (node (lf 15192072781) (lf 27400372268) (lf 15192072781) (lf 15192072781)) (node (lf 32407396528) (lf 15971285258290) (lf 32407396528) (lf 32407396528)))) (node (node (node (lf 10228231) (lf 198933) (lf 15964430192652) (lf 10228231)) (node (lf 59064977) (lf 23396643886) (lf 59064977) (lf 59064977)) (node (lf 16257413687) (lf 14039194301464) (lf 16257413687) (lf 16257413687)) (node (lf 56994505) (lf 33317486644) (lf 56994505) (lf 56994505))) (node (node (lf 10346570253) (lf 220481) (lf 6485625849009166) (lf 10346570253)) (node (lf 23800925833) (lf 28505319488) (lf 23800925833) (lf 23800925833)) (node (lf 30789702341) (lf 15414394382366) (lf 30789702341) (lf 30789702341)) (node (lf 27576901) (lf 15420836846650) (lf 27576901) (lf 27576901))) (node (node (lf 23794622089) (lf 211321) (lf 12254925841450) (lf 23794622089)) (node (lf 8468057615) (lf 7047751441333264) (lf 8468057615) (lf 8468057615)) (node (lf 14649952781) (lf 8456778824051752) (lf 14649952781) (lf 14649952781)) (node (lf 32005526698) (lf 14523737072652) (lf 32005526698) (lf 32005526698))) (node (node (lf 9855475836790792) (lf 26213902366) (lf 7330466323521574) (lf 9855475836790792)) (node (lf 32258740368) (lf 7895887229528080) (lf 32258740368) (lf 32258740368)) (node (lf 30253883025) (lf 15420836846636) (lf 30253883025) (lf 30253883025)) (node (lf 31247927) (lf 11014210853896) (lf 31247927) (lf 31247927)))) (node (node (node (lf 5509489161) (lf 199973) (lf 6696456936770572) (lf 5509489161)) (node (lf 5263726380768838660) (lf 42762292) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 33468804777) (lf 8458013627158552) (lf 33468804777) (lf 33468804777)) (node (lf 63051) (lf 15421642156084) (lf 63051) (lf 63051))) (node (node (lf 10607664647) (lf 216397) (lf 14315164835860) (lf 10607664647)) (node (lf 8174891678910600) (lf 14595960645708) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 52792967) (lf 17063668118558) (lf 52792967) (lf 52792967)) (node (lf 29150759) (lf 14595931543616) (lf 29150759) (lf 29150759))) (node (node (lf 75283) (lf 11979104214032) (lf 14317583900722) (lf 75283)) (node (lf 32124526223) (lf 14038120552464) (lf 32124526223) (lf 32124526223)) (node (lf 14919441935) (lf 23369112620) (lf 14919441935) (lf 14919441935)) (node (lf 63299247) (lf 22053692964) (lf 63299247) (lf 63299247))) (node (node (lf 29173822089) (lf 17064349200414) (lf 6486179362923562) (lf 29173822089)) (node (lf 32527697042) (lf 8455127409114136) (lf 32527697042) (lf 32527697042)) (node (lf 8459670569717904) (lf 12530313882670) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 33485083321) (lf 7329637663262728) (lf 33485083321) (lf 33485083321)))))) (node (node (node (node (node (lf 5637) (lf 32302651) (lf 7329775102217224) (lf 5637)) (node (lf 7612490269928584) (lf 22591334440) (lf 6908804147998762) (lf 7612490269928584)) (node (lf 7664323093) (lf 11565288411160) (lf 7664323093) (lf 7664323093)) (node (lf 109267) (lf 23370691630) (lf 109267) (lf 109267))) (node (node (lf 4758336132710927364) (lf 197927) (lf 6485625580573708) (lf 4758336132710927364)) (node (lf 15690632610948) (lf 28496930868) (lf 15690632610948) (lf 15690632610948)) (node (lf 33334586520) (lf 8739763483875352) (lf 33334586520) (lf 33334586520)) (node (lf 104091) (lf 17074673999924) (lf 104091) (lf 104091))) (node (node (lf 10611334667) (lf 216399) (lf 6907426805663764) (lf 10611334667)) (node (lf 7931189803) (lf 14596220692558) (lf 7931189803) (lf 7931189803)) (node (lf 9816541705) (lf 16513910210590) (lf 9816541705) (lf 9816541705)) (node (lf 62770887) (lf 15420836846656) (lf 62770887) (lf 62770887))) (node (node (lf 47001235) (lf 21915271184) (lf 15967656661048) (lf 47001235)) (node (lf 32128196267) (lf 17061789063184) (lf 32128196267) (lf 32128196267)) (node (lf 6020685853350202382) (lf 14591904996396) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62770863) (lf 28366159920) (lf 62770863) (lf 62770863)))) (node (node (node (lf 99979) (lf 201987) (lf 7331424369671176) (lf 99979)) (node (lf 42281613) (lf 26220194860) (lf 6697698719199280) (lf 42281613)) (node (lf 25684176563) (lf 15413589071896) (lf 25684176563) (lf 25684176563)) (node (lf 60999) (lf 7895478939196462) (lf 60999) (lf 60999))) (node (node (lf 22722978441) (lf 201009) (lf 6908800121466892) (lf 22722978441)) (node (lf 8104385361822854) (lf 15417633194038) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8471211567) (lf 21220055070) (lf 8471211567) (lf 8471211567)) (node (lf 30255718560) (lf 7895480012938294) (lf 30255718560) (lf 30255718560))) (node (node (lf 23529856651) (lf 213345) (lf 12114520465428) (lf 23529856651)) (node (lf 6588487205) (lf 16522781974624) (lf 6588487205) (lf 6588487205)) (node (lf 28104297097) (lf 8739901728136222) (lf 28104297097) (lf 28104297097)) (node (lf 33483510503) (lf 8741144315871304) (lf 33483510503) (lf 33483510503))) (node (node (lf 40184453) (lf 21917358104) (lf 6274522567693348) (lf 40184453)) (node (lf 15179472425) (lf 16512031156240) (lf 15179472425) (lf 15179472425)) (node (lf 15187877453) (lf 15417615608876) (lf 15187877453) (lf 15187877453)) (node (lf 29676113) (lf 14523746509872) (lf 29676113) (lf 29676113)))) (node (node (node (lf 39129733) (lf 197903) (lf 6484113752074252) (lf 39129733)) (node (lf 13078217176214) (lf 30107549740) (lf 13080619678770) (lf 13078217176214)) (node (lf 8668436978558102) (lf 16513104898072) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 25473621) (lf 27400369204) (lf 25473621) (lf 25473621))) (node (node (lf 44898955) (lf 205113) (lf 12116139991054) (lf 44898955)) (node (lf 14107824677) (lf 32255041594) (lf 14107824677) (lf 14107824677)) (node (lf 101059) (lf 7189590321421342) (lf 101059) (lf 101059)) (node (lf 118467) (lf 14183076237370) (lf 118467) (lf 118467))) (node (node (lf 10876100105) (lf 203117) (lf 14315704852516) (lf 10876100105)) (node (lf 14911036971) (lf 7188076613873680) (lf 14911036971) (lf 14911036971)) (node (lf 61709003) (lf 17065010288680) (lf 61709003) (lf 61709003)) (node (lf 8460291869348008) (lf 8742245438120020) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 48050839) (lf 14594741413912) (lf 12666423767076) (lf 48050839)) (node (lf 5480322201191733264) (lf 14175560040464) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 15187874321) (lf 33317486636) (lf 15187874321) (lf 15187874321)) (node (lf 127731) (lf 28368230456) (lf 127731) (lf 127731)))) (node (node (node (lf 52236935) (lf 214297) (lf 6274107029604364) (lf 52236935)) (node (lf 20003) (lf 14042169907246) (lf 20003) (lf 20003)) (node (lf 8739121689) (lf 17062862812184) (lf 8739121689) (lf 8739121689)) (node (lf 59093657) (lf 16519547359284) (lf 59093657) (lf 59093657))) (node (node (lf 38083211) (lf 204101) (lf 6486175604827150) (lf 38083211)) (node (lf 23800924809) (lf 33328787520) (lf 23800924809) (lf 23800924809)) (node (lf 7473132551373956) (lf 7049402587835422) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 119525) (lf 17070915889210) (lf 119525) (lf 119525))) (node (node (lf 23798817421) (lf 219513) (lf 22859012138) (lf 23798817421)) (node (lf 5444222897855681550) (lf 8736601314180112) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 28105348805) (lf 15415736565800) (lf 28105348805) (lf 28105348805)) (node (lf 122479) (lf 28356696076) (lf 122479) (lf 122479))) (node (node (lf 9857679021582344) (lf 13770109259806) (lf 7331016079339558) (lf 9857679021582344)) (node (lf 7932765715) (lf 8742236311314448) (lf 7932765715) (lf 7932765715)) (node (lf 32405562061) (lf 17070915889196) (lf 32405562061) (lf 32405562061)) (node (lf 126707) (lf 11428943645704) (lf 126707) (lf 126707))))) (node (node (node (node (lf 4650039322884967428) (lf 126142) (lf 7330049980126216) (lf 4650039322884967428)) (node (lf 15482395) (lf 22591340584) (lf 13079545936938) (lf 15482395)) (node (lf 8470687283) (lf 7470652178059288) (lf 8470687283) (lf 8470687283)) (node (lf 109141) (lf 17065815602222) (lf 109141) (lf 109141))) (node (node (lf 4758337233298133508) (lf 208167) (lf 8174475453420556) (lf 4758337233298133508)) (node (lf 7394315783) (lf 30089971252) (lf 7394315783) (lf 7394315783)) (node (lf 8471209515) (lf 8739900922829848) (lf 8471209515) (lf 8471209515)) (node (lf 24422989) (lf 17066889344054) (lf 24422989) (lf 24422989))) (node (node (lf 10615537167) (lf 211285) (lf 7329776712829972) (lf 10615537167)) (node (lf 14376786475) (lf 16520366055502) (lf 14376786475) (lf 14376786475)) (node (lf 14112033289) (lf 7472852006637598) (lf 14112033289) (lf 14112033289)) (node (lf 119401) (lf 17070915889216) (lf 119401) (lf 119401))) (node (node (lf 7120103955) (lf 14182422453264) (lf 15969267273796) (lf 7120103955)) (node (lf 32123997839) (lf 7471063421180944) (lf 32123997839) (lf 32123997839)) (node (lf 32132931215) (lf 24441808940) (lf 32132931215) (lf 32132931215)) (node (lf 15195757161) (lf 14522669618212) (lf 15195757161) (lf 15195757161)))) (node (node (node (lf 68101) (lf 218023) (lf 14311933124616) (lf 68101)) (node (lf 21515282572) (lf 42762284) (lf 8386548592046128) (lf 21515282572)) (node (lf 25684176551) (lf 7189589516114968) (lf 25684176551) (lf 25684176551)) (node (lf 111315) (lf 8458841213675566) (lf 111315) (lf 111315))) (node (node (lf 5921439234722948) (lf 199987) (lf 8175849842965516) (lf 5921439234722948)) (node (lf 6587436581) (lf 17066900647990) (lf 6587436581) (lf 6587436581)) (node (lf 25683648159) (lf 13765120645150) (lf 25683648159) (lf 25683648159)) (node (lf 54887) (lf 8740317266225206) (lf 54887) (lf 54887))) (node (node (lf 27829026447) (lf 220075) (lf 7331013663420436) (lf 27829026447)) (node (lf 14641550885) (lf 17072546181216) (lf 14641550885) (lf 14641550885)) (node (lf 31329723081) (lf 8741138678726686) (lf 31329723081) (lf 31329723081)) (node (lf 31333388969) (lf 8458845240207436) (lf 31333388969) (lf 31333388969))) (node (node (lf 14588969297028) (lf 21917362200) (lf 8174478674646052) (lf 14588969297028)) (node (lf 8737020457) (lf 7893825645210640) (lf 8737020457) (lf 8737020457)) (node (lf 10892382737) (lf 26862449708) (lf 10892382737) (lf 10892382737)) (node (lf 32409244337) (lf 14527773057072) (lf 32409244337) (lf 32409244337)))) (node (node (node (lf 51714693) (lf 211217) (lf 11428944694284) (lf 51714693)) (node (lf 42286745) (lf 32263430188) (lf 7331430812122168) (lf 42286745)) (node (lf 94777) (lf 7190139271932952) (lf 94777) (lf 94777)) (node (lf 25473609) (lf 33317483572) (lf 25473609) (lf 25473609))) (node (node (lf 44906123) (lf 217403) (lf 14315163262990) (lf 44906123)) (node (lf 14105727497) (lf 26886312000) (lf 14105727497) (lf 14105727497)) (node (lf 11428729413) (lf 12528165349406) (lf 11428729413) (lf 11428729413)) (node (lf 120483) (lf 17069305270330) (lf 120483) (lf 120483))) (node (node (lf 9575649051678728) (lf 201071) (lf 11704633152550) (lf 9575649051678728)) (node (lf 14914708015) (lf 8454714018508816) (lf 14914708015) (lf 14914708015)) (node (lf 61707915) (lf 22565382184) (lf 61707915) (lf 61707915)) (node (lf 120427) (lf 14523736024072) (lf 120427) (lf 120427))) (node (node (lf 48053911) (lf 16518886776856) (lf 15964958674980) (lf 48053911)) (node (lf 32392961681) (lf 17061789073424) (lf 32392961681) (lf 32392961681)) (node (lf 30253883085) (lf 15420031537196) (lf 30253883085) (lf 30253883085)) (node (lf 65391317) (lf 11013942417416) (lf 65391317) (lf 65391317)))) (node (node (node (lf 43855495) (lf 210207) (lf 7329638200133644) (lf 43855495)) (node (lf 85667) (lf 15419380908078) (lf 85667) (lf 85667)) (node (lf 16255314457) (lf 14588952215576) (lf 16255314457) (lf 16255314457)) (node (lf 48733) (lf 15420568410164) (lf 48733) (lf 48733))) (node (node (lf 53811845) (lf 211273) (lf 14312738430990) (lf 53811845)) (node (lf 31317117577) (lf 14595423774792) (lf 31317117577) (lf 31317117577)) (node (lf 101959) (lf 8738252460682270) (lf 101959) (lf 101959)) (node (lf 117413) (lf 14045636759616) (lf 117413) (lf 117413))) (node (node (lf 28097987217) (lf 213919) (lf 13080364874800) (lf 28097987217)) (node (lf 23802500751) (lf 7470651104317456) (lf 23802500751) (lf 23802500751)) (node (lf 27971130564) (lf 7472853348814888) (lf 27971130564) (lf 27971130564)) (node (lf 6597218146260130862) (lf 14522128550932) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 21649239689) (lf 14182426123294) (lf 6486041923969066) (lf 21649239689)) (node (lf 5516420955310679586) (lf 10878093638680) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 30253879953) (lf 23369115694) (lf 30253879953) (lf 30253879953)) (node (lf 64868023) (lf 12665894236168) (lf 64868023) (lf 64868023))))) (node (node (node (node (lf 83589) (lf 31777377) (lf 8174887233413128) (lf 83589)) (node (lf 79499) (lf 15419379335208) (lf 14316496527402) (lf 79499)) (node (lf 15986880039) (lf 11977602127896) (lf 15986880039) (lf 15986880039)) (node (lf 11968745254193172) (lf 14591905005614) (lf 11968745254193172) (lf 11968745254193172))) (node (node (lf 22722974343) (lf 207147) (lf 6697144131543052) (lf 22722974343)) (node (lf 5299825683971458054) (lf 33328787508) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 11056284949042202) (lf 8459662894612504) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 115297) (lf 14592978747446) (lf 115297) (lf 115297))) (node (node (lf 23526186635) (lf 221525) (lf 7330051590738964) (lf 23526186635)) (node (lf 5372024291182269986) (lf 15421659725908) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 5912387943877872648) (lf 7262020650440734) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 15194165801) (lf 7473132521691208) (lf 15194165801) (lf 15194165801))) (node (node (lf 11422413333) (lf 14594739316752) (lf 31180511336) (lf 11422413333)) (node (lf 8386960790473870) (lf 12526286301200) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 16383207118022) (lf 27400366124) (lf 16383207118022) (lf 16383207118022)) (node (lf 29679209) (lf 14523475451942) (lf 29679209) (lf 29679209)))) (node (node (node (lf 18092549) (lf 200969) (lf 5780013988191244) (lf 18092549)) (node (lf 10069198377858070) (lf 26894700588) (lf 6697698987634738) (lf 10069198377858070)) (node (lf 33200369319) (lf 8737701899557912) (lf 33200369319) (lf 33200369319)) (node (lf 108231) (lf 8742240337846318) (lf 108231) (lf 108231))) (node (node (lf 7048439728771718) (lf 214325) (lf 15961737449484) (lf 7048439728771718)) (node (lf 6587436553) (lf 26894700602) (lf 6587436553) (lf 6587436553)) (node (lf 25683385502) (lf 15414394378270) (lf 25683385502) (lf 25683385502)) (node (lf 6381115388755739682) (lf 26862452794) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 7259959083474570) (lf 207203) (lf 16375128578068) (lf 7259959083474570)) (node (lf 14642600461) (lf 5921439209238544) (lf 14642600461) (lf 14642600461)) (node (lf 7614145052117128) (lf 22563805224) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33481411241) (lf 8742244364378188) (lf 33481411241) (lf 33481411241))) (node (node (lf 8138259) (lf 26212332568) (lf 7330466055086116) (lf 8138259)) (node (lf 15183667757) (lf 13763241604112) (lf 15183667757) (lf 15183667757)) (node (lf 13040392777) (lf 32241644588) (lf 13040392777) (lf 13040392777)) (node (lf 32408981680) (lf 14524552343602) (lf 32408981680) (lf 32408981680)))) (node (node (node (lf 6907426824589445) (lf 218385) (lf 12665895284748) (lf 6907426824589445)) (node (lf 30241275537) (lf 33337176108) (lf 8389848200695864) (lf 30241275537)) (node (lf 16255315509) (lf 8738251655375896) (lf 16255315509) (lf 16255315509)) (node (lf 23368217) (lf 28476211252) (lf 23368217) (lf 23368217))) (node (node (lf 6044260875) (lf 215361) (lf 11289081432078) (lf 6044260875)) (node (lf 22726658697) (lf 27691621440) (lf 22726658697) (lf 22726658697)) (node (lf 5840188786643076100) (lf 14039999604766) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8530729332999330) (lf 16520084232250) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 19499129481) (lf 211313) (lf 13491339560998) (lf 19499129481)) (node (lf 14910510631) (lf 10877018323984) (lf 14910510631) (lf 14910510631)) (node (lf 14651005509) (lf 17065010292776) (lf 14651005509) (lf 14651005509)) (node (lf 62772939) (lf 14521858017292) (lf 62772939) (lf 62772939))) (node (node (lf 3361483273) (lf 11979107884062) (lf 11704619521062) (lf 3361483273)) (node (lf 16516476653712) (lf 7895474912664592) (lf 16516476653712) (lf 16516476653712)) (node (lf 32401366729) (lf 16520084232236) (lf 32401366729) (lf 32401366729)) (node (lf 31780467) (lf 6483563459385352) (lf 31780467) (lf 31780467)))) (node (node (node (lf 3359904263) (lf 218399) (lf 6203875723856908) (lf 3359904263)) (node (lf 7125357093) (lf 24470383668) (lf 7125357093) (lf 7125357093)) (node (lf 16255308313) (lf 7191376222523416) (lf 16255308313) (lf 16255308313)) (node (lf 48667) (lf 15420836846644) (lf 48667) (lf 48667))) (node (node (lf 6312697355) (lf 221513) (lf 12116141563924) (lf 6312697355)) (node (lf 31321313929) (lf 17069324955720) (lf 31321313929) (lf 31321313929)) (node (lf 5876288089845695494) (lf 14589757518878) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 31248999) (lf 16519547359296) (lf 31248999) (lf 31248999))) (node (node (lf 7330465535302796) (lf 13420736819216) (lf 23664318512) (lf 7330465535302796)) (node (lf 32124526247) (lf 12526286297104) (lf 32124526247) (lf 32124526247)) (node (lf 27971127436) (lf 8741140020903976) (lf 27971127436) (lf 27971127436)) (node (lf 63299303) (lf 14526155098132) (lf 63299303) (lf 63299303))) (node (node (lf 24870464137) (lf 15419376713758) (lf 8174891796815914) (lf 24870464137)) (node (lf 24474633362) (lf 7258858749180952) (lf 24474633362) (lf 24474633362)) (node (lf 7895689420968080) (lf 15416541866030) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 13237654827085880) (lf 5851894024521736) (lf 13237654827085880) (lf 13237654827085880))))) (node (node (node (node (lf 83591) (lf 197891) (lf 8175024672367624) (lf 83591)) (node (lf 82587) (lf 26218093612) (lf 7330605104653360) (lf 82587)) (node (lf 5586648824694721558) (lf 13764315338776) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 48729) (lf 7191379175313454) (lf 48729) (lf 48729))) (node (node (lf 22720877189) (lf 213295) (lf 6486175336391692) (lf 22720877189)) (node (lf 31052354215) (lf 24470388790) (lf 31052354215) (lf 31052354215)) (node (lf 8740697631) (lf 11566095290398) (lf 8740697631) (lf 8740697631)) (node (lf 59093200) (lf 7895067696074806) (lf 59093200) (lf 59093200))) (node (node (lf 27821153927) (lf 218455) (lf 6697145205284884) (lf 27821153927)) (node (lf 31452649122) (lf 16521179750484) (lf 31452649122) (lf 31452649122)) (node (lf 31327621831) (lf 8739764289181726) (lf 31327621831) (lf 31327621831)) (node (lf 6489131342348980264) (lf 8739907365280840) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 4974933052512019460) (lf 17064345530384) (lf 7329778860313636) (lf 4974933052512019460)) (node (lf 6589012497) (lf 14038120556560) (lf 6589012497) (lf 6589012497)) (node (lf 16383071587470) (lf 33317480492) (lf 16383071587470) (lf 16383071587470)) (node (lf 15195230801) (lf 14524550246442) (lf 15195230801) (lf 15195230801)))) (node (node (node (lf 9710085) (lf 198925) (lf 5780426305054732) (lf 9710085)) (node (lf 25677872791) (lf 27700010028) (lf 12668302815282) (lf 25677872791)) (node (lf 25683644055) (lf 13764315342872) (lf 25683644055) (lf 25683644055)) (node (lf 102039) (lf 16517131430964) (lf 102039) (lf 102039))) (node (node (lf 11278859) (lf 214327) (lf 6202639041701902) (lf 11278859)) (node (lf 7663276581) (lf 28496930874) (lf 7663276581) (lf 7663276581)) (node (lf 17068593) (lf 6415534129699870) (lf 17068593) (lf 17068593)) (node (lf 117443) (lf 30089969722) (lf 117443) (lf 117443))) (node (node (lf 2285640201) (lf 207209) (lf 12254120535076) (lf 2285640201)) (node (lf 10562739784402956) (lf 6414020422152208) (lf 10562739784402956) (lf 10562739784402956)) (node (lf 8177645701662856) (lf 14178781255720) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32407655081) (lf 8741145121177678) (lf 32407655081) (lf 32407655081))) (node (node (lf 14429703) (lf 14040690628632) (lf 6697284791723044) (lf 14429703)) (node (lf 15179469329) (lf 16512031159312) (lf 15179469329) (lf 15179469329)) (node (lf 13040392721) (lf 27669332012) (lf 13040392721) (lf 13040392721)) (node (lf 124531) (lf 28366657586) (lf 124531) (lf 124531)))) (node (node (node (lf 10231303) (lf 199957) (lf 21511591948) (lf 10231303)) (node (lf 30241272465) (lf 26218099758) (lf 30241272465) (lf 30241272465)) (node (lf 7664849433) (lf 14176633779224) (lf 7664849433) (lf 7664849433)) (node (lf 65385173) (lf 14045636759604) (lf 65385173) (lf 65385173))) (node (node (lf 9432437527680004) (lf 222127) (lf 7330050785432590) (lf 9432437527680004)) (node (lf 31319216807) (lf 30107549760) (lf 31319216807) (lf 31319216807)) (node (lf 27567426181) (lf 16513910204446) (lf 27567426181) (lf 27567426181)) (node (lf 27576869) (lf 16520352668730) (lf 27576869) (lf 27576869))) (node (node (lf 28089589385) (lf 213369) (lf 12667242704938) (lf 28089589385)) (node (lf 14914706983) (lf 7188488930737168) (lf 14914706983) (lf 14914706983)) (node (lf 5984586550283113540) (lf 8738253802859560) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 15195216429) (lf 14524542382092) (lf 15195216429) (lf 15195216429))) (node (node (lf 9857674860046344) (lf 21918938142) (lf 8174891259944998) (lf 9857674860046344)) (node (lf 91699) (lf 8458837187143696) (lf 91699) (lf 91699)) (node (lf 32401366673) (lf 16520352668716) (lf 32401366673) (lf 32401366673)) (node (lf 65400563) (lf 7328125834763272) (lf 65400563) (lf 65400563)))) (node (node (node (lf 9804456457) (lf 202021) (lf 8174200575511564) (lf 9804456457)) (node (lf 5263726381305709572) (lf 51150900) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 33468804761) (lf 8739488605966360) (lf 33468804761) (lf 33468804761)) (node (lf 38427) (lf 16521157978164) (lf 38427) (lf 38427))) (node (node (lf 6316368399) (lf 221517) (lf 21513689108) (lf 6316368399)) (node (lf 8175441434724488) (lf 15420594372684) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 54365831) (lf 13765120655390) (lf 54365831) (lf 54365831)) (node (lf 62771943) (lf 15420568410176) (lf 62771943) (lf 62771943))) (node (node (lf 6040083) (lf 21915265040) (lf 15966851354674) (lf 6040083)) (node (lf 25681548967) (lf 14175560030224) (lf 25681548967) (lf 25681548967)) (node (lf 6020685853485732934) (lf 23370685484) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32409231023) (lf 28363014180) (lf 32409231023) (lf 32409231023))) (node (node (lf 6484940155332744) (lf 17068644167710) (lf 6697285597029418) (lf 6484940155332744)) (node (lf 16654588003474) (lf 8736602387921944) (lf 16654588003474) (lf 16654588003474)) (node (lf 8459670569193616) (lf 12530315455534) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 65393337) (lf 8174062599686152) (lf 65393337) (lf 65393337)))))) (node (node (node (node (node (lf 9733) (lf 32298555) (lf 8174200038640648) (lf 9733)) (node (lf 7612490269927560) (lf 12529536101416) (lf 7331016616210474) (lf 7612490269927560)) (node (lf 21173128946724) (lf 11565289984024) (lf 21173128946724) (lf 21173128946724)) (node (lf 108227) (lf 13767268135982) (lf 108227) (lf 108227))) (node (node (lf 4758337232222555140) (lf 200999) (lf 6696731814679564) (lf 4758337232222555140)) (node (lf 30644978820) (lf 28505319476) (lf 30644978820) (lf 30644978820)) (node (lf 17067308306584) (lf 7473263518194712) (lf 17067308306584) (lf 17067308306584)) (node (lf 55153818) (lf 24444433462) (lf 55153818) (lf 55153818))) (node (node (lf 10615528971) (lf 218447) (lf 7329639273875476) (lf 10615528971)) (node (lf 6320051723) (lf 14596229081166) (lf 6320051723) (lf 6320051723)) (node (lf 14112034313) (lf 17063668121630) (lf 14112034313) (lf 14112034313)) (node (lf 62770855) (lf 16520352668736) (lf 62770855) (lf 62770855))) (node (node (lf 47003283) (lf 26210238480) (lf 24738060344) (lf 47003283)) (node (lf 32123999887) (lf 11976529959952) (lf 32123999887) (lf 32123999887)) (node (lf 32132931275) (lf 15416541862956) (lf 32132931275) (lf 32132931275)) (node (lf 62758575) (lf 28366684210) (lf 62758575) (lf 62758575)))) (node (node (node (lf 83603) (lf 203659) (lf 7331836686534664) (lf 83603)) (node (lf 82581) (lf 42759212) (lf 7331017421516848) (lf 82581)) (node (lf 24878343847) (lf 16513104893976) (lf 24878343847) (lf 24878343847)) (node (lf 36375) (lf 8458428896812078) (lf 36375) (lf 36375))) (node (node (lf 27017945737) (lf 203057) (lf 7331012589678604) (lf 27017945737)) (node (lf 8104935117636742) (lf 15419383005238) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8471211551) (lf 12528165345310) (lf 8471211551) (lf 8471211551)) (node (lf 52837) (lf 8739904949361718) (lf 52837) (lf 52837))) (node (node (lf 27824823947) (lf 215393) (lf 8385995078131732) (lf 27824823947)) (node (lf 6588487181) (lf 16522768597059) (lf 6588487181) (lf 6588487181)) (node (lf 31329718981) (lf 8458839066191902) (lf 31329718981) (lf 31329718981)) (node (lf 32407670473) (lf 8742243827507272) (lf 32407670473) (lf 32407670473))) (node (node (lf 55915157) (lf 26212325400) (lf 6485628801799204) (lf 55915157)) (node (lf 8737021457) (lf 17061789067280) (lf 8737021457) (lf 8737021457)) (node (lf 10892384785) (lf 16517131430956) (lf 10892384785) (lf 10892384785)) (node (lf 29676081) (lf 12668027826224) (lf 29676081) (lf 29676081)))) (node (node (node (lf 43324037) (lf 203023) (lf 6906326220285964) (lf 43324037)) (node (lf 13078217176206) (lf 30089971244) (lf 15966837723186) (lf 13078217176206)) (node (lf 8668024526163094) (lf 17062862809112) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 23374409) (lf 27669328948) (lf 23374409) (lf 23374409))) (node (node (lf 53287563) (lf 210235) (lf 12253578945550) (lf 53287563)) (node (lf 14103628297) (lf 32263430202) (lf 14103628297) (lf 14103628297)) (node (lf 102083) (lf 7471065300229150) (lf 102083) (lf 102083)) (node (lf 118435) (lf 14595394670650) (lf 118435) (lf 118435))) (node (node (lf 6581131785) (lf 207213) (lf 15964972306468) (lf 6581131785)) (node (lf 6589009423) (lf 7258445358575632) (lf 6589009423) (lf 6589009423)) (node (lf 53843595) (lf 11979751185448) (lf 53843595) (lf 53843595)) (node (lf 8741766846058664) (lf 8742247048732768) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 41758355) (lf 15415080173592) (lf 13078740630564) (lf 41758355)) (node (lf 5480322201191206928) (lf 14587878473744) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 15192072721) (lf 14045636759596) (lf 15192072721) (lf 15192072721)) (node (lf 124629) (lf 14527778299972) (lf 124629) (lf 124629)))) (node (node (node (lf 39657095) (lf 217369) (lf 6485213263710220) (lf 39657095)) (node (lf 22051) (lf 14179608861742) (lf 22051) (lf 22051)) (node (lf 16257413685) (lf 13764315349016) (lf 16257413685) (lf 16257413685)) (node (lf 65385161) (lf 17069305270324) (lf 65385161) (lf 65385161))) (node (node (lf 53811851) (lf 206149) (lf 6697694155796494) (lf 53811851)) (node (lf 31319216805) (lf 33337176128) (lf 31319216805) (lf 31319216805)) (node (lf 8036082504795268) (lf 7190140077239326) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196997) (lf 16522768597050) (lf 61196997) (lf 61196997))) (node (node (lf 28097979021) (lf 221561) (lf 16378094476330) (lf 28097979021)) (node (lf 5444222897855679502) (lf 11564210999312) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 28105348749) (lf 16515252387880) (lf 28105348749) (lf 28105348749)) (node (lf 15195741743) (lf 14523469160462) (lf 15195741743) (lf 15195741743))) (node (node (lf 21649239701) (lf 14040692201502) (lf 8175441015762982) (lf 21649239701)) (node (lf 7933290003) (lf 10878089968664) (lf 7933290003) (lf 7933290003)) (node (lf 30253882001) (lf 16522768597036) (lf 30253882001) (lf 30253882001)) (node (lf 64874167) (lf 11703821554696) (lf 64874167) (lf 64874167))))) (node (node (node (node (lf 69253) (lf 122046) (lf 11700592989192) (lf 69253)) (node (lf 15480331) (lf 26216529960) (lf 7331841249937450) (lf 15480331)) (node (lf 7664854567) (lf 7892864646271000) (lf 7664854567) (lf 7664854567)) (node (lf 11969020535546948) (lf 13767268139054) (lf 11969020535546948) (lf 11969020535546948))) (node (node (lf 20573393543) (lf 197931) (lf 11701129860108) (lf 20573393543)) (node (lf 5298136284355380230) (lf 30115938356) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 11052161375425562) (lf 7895888303269912) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 49759) (lf 13768341880886) (lf 49759) (lf 49759))) (node (node (lf 4865508142411944966) (lf 212309) (lf 6204151675507732) (lf 4865508142411944966)) (node (lf 7931188747) (lf 16520374444110) (lf 7931188747) (lf 7931188747)) (node (lf 14114132489) (lf 7895064474849310) (lf 14114132489) (lf 14114132489)) (node (lf 16267921993) (lf 16522768597056) (lf 16267921993) (lf 16267921993))) (node (node (lf 11415071251) (lf 14587878458896) (lf 26348673092) (lf 11415071251)) (node (lf 32128196239) (lf 7893275889392656) (lf 32128196239) (lf 32128196239)) (node (lf 32132404935) (lf 15231020) (lf 32132404935) (lf 32132404935)) (node (lf 29679213) (lf 14523474927652) (lf 29679213) (lf 29679213)))) (node (node (node (lf 3412485) (lf 220075) (lf 8388192490790920) (lf 3412485)) (node (lf 81439) (lf 17596460) (lf 13492668106800) (lf 81439)) (node (lf 25684176535) (lf 7259958260816920) (lf 25684176535) (lf 25684176535)) (node (lf 111303) (lf 8740316192483374) (lf 111303) (lf 111303))) (node (node (lf 7047339141565572) (lf 202035) (lf 13075519405068) (lf 7047339141565572)) (node (lf 7661178405) (lf 17068650459190) (lf 7661178405) (lf 7661178405)) (node (lf 50163375) (lf 14039999600670) (lf 50163375) (lf 50163375)) (node (lf 58983) (lf 8459666921144374) (lf 58983) (lf 58983))) (node (node (lf 6132957785691270) (lf 221537) (lf 12664276283412) (lf 6132957785691270)) (node (lf 14641550861) (lf 17074685276272) (lf 14641550861) (lf 14641550861)) (node (lf 31327621769) (lf 8742238190362654) (lf 31327621769) (lf 31327621769)) (node (lf 32407669449) (lf 8740320219015244) (lf 32407669449) (lf 32407669449))) (node (node (lf 77335) (lf 12528862129176) (lf 11704351085604) (lf 77335)) (node (lf 6588486161) (lf 8456775602826256) (lf 6588486161) (lf 6588486161)) (node (lf 15192072783) (lf 27669328940) (lf 15192072783) (lf 15192072783)) (node (lf 32409232049) (lf 15971284734000) (lf 32409232049) (lf 32409232049)))) (node (node (node (lf 43330181) (lf 213265) (lf 11703822603276) (lf 43330181)) (node (lf 42286737) (lf 33317476387) (lf 13493741848632) (lf 42286737)) (node (lf 8739122741) (lf 7260508016634904) (lf 8739122741) (lf 8739122741)) (node (lf 31769177) (lf 26862452788) (lf 31769177) (lf 31769177))) (node (node (lf 53302923) (lf 209815) (lf 21512116238) (lf 53302923)) (node (lf 14107824649) (lf 26894700608) (lf 14107824649) (lf 14107824649)) (node (lf 13576213061) (lf 21221632030) (lf 13576213061) (lf 13576213061)) (node (lf 124611) (lf 14183613110330) (lf 124611) (lf 124611))) (node (node (lf 9575653213215756) (lf 203119) (lf 12116950016038) (lf 9575653213215756)) (node (lf 14911036943) (lf 8736188997316624) (lf 14911036943) (lf 14911036943)) (node (lf 8247326714725514) (lf 14178781259816) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29153899) (lf 14524541333512) (lf 29153899) (lf 29153899))) (node (node (lf 48049799) (lf 17068642594840) (lf 6204154091426854) (lf 48049799)) (node (lf 32392958609) (lf 7472850127589392) (lf 32392958609) (lf 32392958609)) (node (lf 32401366733) (lf 16519547359276) (lf 32401366733) (lf 32401366733)) (node (lf 117461) (lf 5779876012365832) (lf 117461) (lf 117461)))) (node (node (node (lf 52252295) (lf 213279) (lf 8174063136557068) (lf 52252295)) (node (lf 87715) (lf 16516071088174) (lf 87715) (lf 87715)) (node (lf 8739115545) (lf 15413589082136) (lf 8739115545) (lf 8739115545)) (node (lf 47691) (lf 16520084232244) (lf 47691) (lf 47691))) (node (node (lf 14038137640068) (lf 213321) (lf 11291507836948) (lf 14038137640068)) (node (lf 24876765833) (lf 15420057501768) (lf 24876765833) (lf 24876765833)) (node (lf 20746823) (lf 21223207966) (lf 20746823) (lf 20746823)) (node (lf 60132005) (lf 14183076237376) (lf 60132005) (lf 60132005))) (node (node (lf 6203464102779016) (lf 211867) (lf 13492681738288) (lf 6203464102779016)) (node (lf 32124526251) (lf 8455813530144784) (lf 32124526251) (lf 32124526251)) (node (lf 14321218848908) (lf 8458428091505704) (lf 14321218848908) (lf 14321218848908)) (node (lf 63299307) (lf 14522665423892) (lf 63299307) (lf 63299307))) (node (node (lf 24872563351) (lf 14590448019486) (lf 6697148158074922) (lf 24872563351)) (node (lf 5516420680164066322) (lf 10878095211544) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32401363601) (lf 23370688558) (lf 32401363601) (lf 32401363601)) (node (lf 127609) (lf 14315161690120) (lf 127609) (lf 127609))))) (node (node (node (node (lf 99973) (lf 31777345) (lf 12112909852680) (lf 99973)) (node (lf 41760403) (lf 16515265781800) (lf 15965763981354) (lf 41760403)) (node (lf 8470160935) (lf 12527360038936) (lf 8470160935) (lf 8470160935)) (node (lf 56994501) (lf 15416541872174) (lf 56994501) (lf 56994501))) (node (node (lf 27017941639) (lf 208171) (lf 6908250365648908) (lf 27017941639)) (node (lf 5299825684776764422) (lf 33337176116) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 97855) (lf 8741137873420312) (lf 97855) (lf 97855)) (node (lf 25475665) (lf 16517131436086) (lf 25475665) (lf 25475665))) (node (node (lf 27821153931) (lf 210263) (lf 11702203601940) (lf 27821153931)) (node (lf 5372023466279846922) (lf 15421668114516) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5912387943877871624) (lf 7473126884546590) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16267907625) (lf 8458294947518536) (lf 16267907625) (lf 16267907625))) (node (node (lf 11422411269) (lf 15415078076432) (lf 5992772710976548) (lf 11422411269)) (node (lf 90673) (lf 19342583824) (lf 90673) (lf 90673)) (node (lf 14321487285390) (lf 27669325868) (lf 14321487285390) (lf 14321487285390)) (node (lf 15195755057) (lf 14527770435622) (lf 15195755057) (lf 15195755057)))) (node (node (node (lf 5511685) (lf 201993) (lf 6272595201104908) (lf 5511685)) (node (lf 10069198377858062) (lf 27400362019) (lf 6908805221740594) (lf 10069198377858062)) (node (lf 25683650215) (lf 12527360043032) (lf 25683650215) (lf 25683650215)) (node (lf 126675) (lf 24442858548) (lf 126675) (lf 126675))) (node (node (lf 7048439728771716) (lf 219445) (lf 8389842295115788) (lf 7048439728771716)) (node (lf 14105727527) (lf 27431573562) (lf 14105727527) (lf 14105727527)) (node (lf 8740696625) (lf 16513910200350) (lf 8740696625) (lf 8740696625)) (node (lf 118501) (lf 27400372282) (lf 118501) (lf 118501))) (node (node (lf 7259959083474566) (lf 199017) (lf 11429486808100) (lf 7259959083474566)) (node (lf 14641547789) (lf 10464699363344) (lf 14641547789) (lf 14641547789)) (node (lf 8177095005538440) (lf 22565378088) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31332864681) (lf 8458845508642894) (lf 31332864681) (lf 31332864681))) (node (node (lf 14429715) (lf 21917368344) (lf 8174890991509540) (lf 14429715)) (node (lf 15179471377) (lf 14038120559632) (lf 15179471377) (lf 15179471377)) (node (lf 15187876425) (lf 33317483564) (lf 15187876425) (lf 15187876425)) (node (lf 32408969392) (lf 14526162962482) (lf 32408969392) (lf 32408969392)))) (node (node (node (lf 69127) (lf 220433) (lf 13490529011724) (lf 69127)) (node (lf 42283665) (lf 23396640814) (lf 16379960416312) (lf 42283665)) (node (lf 8739122729) (lf 20417901592) (lf 8739122729) (lf 8739122729)) (node (lf 31765017) (lf 30089969716) (lf 31765017) (lf 31765017))) (node (node (lf 10339228171) (lf 217409) (lf 6696457205206030) (lf 10339228171)) (node (lf 31317118629) (lf 27700010048) (lf 31317118629) (lf 31317118629)) (node (lf 5840189336398889988) (lf 14177439082526) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 117349) (lf 17069842143290) (lf 117349) (lf 117349))) (node (node (lf 23794622093) (lf 218023) (lf 22322141222) (lf 23794622093)) (node (lf 8468059663) (lf 6414432739015696) (lf 8468059663) (lf 8468059663)) (node (lf 10891856397) (lf 12529510149160) (lf 10891856397) (lf 10891856397)) (node (lf 62772907) (lf 14522663326732) (lf 62772907) (lf 62772907))) (node (node (lf 7656974857) (lf 13423693290526) (lf 6274935152992294) (lf 7656974857)) (node (lf 32258743440) (lf 8458424870280208) (lf 32258743440) (lf 32258743440)) (node (lf 28105872017) (lf 17069842143276) (lf 28105872017) (lf 28105872017)) (node (lf 31780407) (lf 7327988395808776) (lf 31780407) (lf 31780407)))) (node (node (node (lf 9804452359) (lf 220447) (lf 6274244468558860) (lf 9804452359)) (node (lf 5263726381306497570) (lf 42759220) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 5624718383880622104) (lf 7261744967225368) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 42571) (lf 16520352668724) (lf 42571) (lf 42571))) (node (node (lf 10607664651) (lf 211277) (lf 12253580518420) (lf 10607664651)) (node (lf 6486041818646664) (lf 14183643782220) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 54366919) (lf 15414394385438) (lf 54366919) (lf 54366919)) (node (lf 27577927) (lf 17069305270336) (lf 27577927) (lf 27577927))) (node (node (lf 7330465535302792) (lf 11222518873104) (lf 12668316446770) (lf 7330465535302792)) (node (lf 25682075279) (lf 19342579728) (lf 25682075279) (lf 25682075279)) (node (lf 106063) (lf 8742239532539944) (lf 106063) (lf 106063)) (node (lf 32409243311) (lf 15971277393940) (lf 32409243311) (lf 32409243311))) (node (node (lf 29173822101) (lf 16514593382430) (lf 12117473255466) (lf 29173822101)) (node (lf 32528492194) (lf 7469964983286808) (lf 32528492194) (lf 32528492194)) (node (lf 8458639374389392) (lf 16516057688110) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 65400553) (lf 5992631513925640) (lf 65400553) (lf 65400553))))) (node (node (node (node (lf 99975) (lf 199555) (lf 7331012052807688) (lf 99975)) (node (lf 40708749) (lf 42756140) (lf 8175030041076784) (lf 40708749)) (node (lf 5588619561984091174) (lf 14039194294296) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 45639) (lf 7895066622332974) (lf 45639) (lf 45639))) (node (node (lf 22722974341) (lf 216367) (lf 6697281570497548) (lf 22722974341)) (node (lf 24607805063) (lf 26220199990) (lf 24607805063) (lf 24607805063)) (node (lf 8740695599) (lf 7892865451577374) (lf 8740695599) (lf 8740695599)) (node (lf 30255718560) (lf 8458017653690422) (lf 30255718560) (lf 30255718560))) (node (node (lf 23529857679) (lf 221527) (lf 6908251439390740) (lf 23529857679)) (node (lf 16103756350602) (lf 17070927179860) (lf 16103756350602) (lf 16103756350602)) (node (lf 28104298121) (lf 7473264323501086) (lf 28104298121) (lf 28104298121)) (node (lf 6489412817325690920) (lf 8458844703336520) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 9716666118187524) (lf 17068640497680) (lf 8174203796737060) (lf 9716666118187524)) (node (lf 15179472429) (lf 14175560034320) (lf 15179472429) (lf 15179472429)) (node (lf 107089) (lf 24442858540) (lf 107089) (lf 107089)) (node (lf 15195230769) (lf 14526160865322) (lf 15195230769) (lf 15195230769)))) (node (node (node (lf 18098693) (lf 199949) (lf 5850795049756684) (lf 18098693)) (node (lf 25677872783) (lf 28496930860) (lf 8386548860481586) (lf 25677872783)) (node (lf 33201942183) (lf 14039194298392) (lf 33201942183) (lf 33201942183)) (node (lf 126615) (lf 17066889342004) (lf 126615) (lf 126615))) (node (node (lf 11279883) (lf 217399) (lf 7328538956933134) (lf 11279883)) (node (lf 6587435529) (lf 28505319482) (lf 6587435529) (lf 6587435529)) (node (lf 21998972989488) (lf 11978410581022) (lf 21998972989488) (lf 21998972989488)) (node (lf 117411) (lf 32241647674) (lf 117411) (lf 117411))) (node (node (lf 6581132813) (lf 209257) (lf 12666437398564) (lf 6581132813)) (node (lf 89647) (lf 10464703033360) (lf 89647) (lf 89647)) (node (lf 104011) (lf 14591099689000) (lf 104011) (lf 104011)) (node (lf 33481396905) (lf 8742244632813646) (lf 33481396905) (lf 33481396905))) (node (node (lf 40185491) (lf 14044985595928) (lf 7330603494040612) (lf 40185491)) (node (lf 15183667729) (lf 17061789070352) (lf 15183667729) (lf 15183667729)) (node (lf 15187876369) (lf 28476211244) (lf 15187876369) (lf 15187876369)) (node (lf 126707) (lf 14526164535352) (lf 126707) (lf 126707)))) (node (node (node (lf 37556871) (lf 205077) (lf 5851894561392652) (lf 37556871)) (node (lf 15414813339792) (lf 23396646958) (lf 15414813339792) (lf 15414813339792)) (node (lf 16255315497) (lf 14588952212504) (lf 16255315497) (lf 16255315497)) (node (lf 56994457) (lf 14183076237364) (lf 56994457) (lf 56994457))) (node (node (lf 9434636550935556) (lf 198981) (lf 8174475721856014) (lf 9434636550935556)) (node (lf 31321313959) (lf 30115938368) (lf 31321313959) (lf 31321313959)) (node (lf 28641168005) (lf 17063668115486) (lf 28641168005) (lf 28641168005)) (node (lf 28625477) (lf 17070110579770) (lf 28625477) (lf 28625477))) (node (node (lf 23798817423) (lf 214393) (lf 13491876431914) (lf 23798817423)) (node (lf 14910508559) (lf 7258857675439120) (lf 14910508559) (lf 14910508559)) (node (lf 5984022775292528652) (lf 22565385256) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 12814822679300172) (lf 14526153000972) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 9857679021583380) (lf 26213905438) (lf 12116936384550) (lf 9857679021583380)) (node (lf 7933291059) (lf 8740312165951504) (lf 7933291059) (lf 7933291059)) (node (lf 30253882057) (lf 17070110579756) (lf 30253882057) (lf 30253882057)) (node (lf 127735) (lf 11015016163336) (lf 127735) (lf 127735)))) (node (node (node (lf 9808650761) (lf 204069) (lf 11426251951116) (lf 9808650761)) (node (lf 30780246661) (lf 27423184948) (lf 30780246661) (lf 30780246661)) (node (lf 33468797593) (lf 7262019845134360) (lf 33468797593) (lf 33468797593)) (node (lf 63003) (lf 17070915889204) (lf 63003) (lf 63003))) (node (node (lf 10611335695) (lf 210255) (lf 16376749153300) (lf 10611335695)) (node (lf 8175442375036040) (lf 16520106008652) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 8106588688450694) (lf 14039999610910) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64869095) (lf 16520084232256) (lf 64869095) (lf 64869095))) (node (node (lf 13380115) (lf 26210232336) (lf 23932753970) (lf 13380115)) (node (lf 23533014671) (lf 14587878463504) (lf 23533014671) (lf 23533014671)) (node (lf 6020121941324106766) (lf 13767268129836) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62772943) (lf 22053699108) (lf 62772943) (lf 62772943))) (node (node (lf 7610840062175368) (lf 22591330344) (lf 7330604299346986) (lf 7610840062175368)) (node (lf 7664330277) (lf 11565284741144) (lf 7664330277) (lf 7664330277)) (node (lf 43603) (lf 7893829671742510) (lf 43603) (lf 43603)) (node (lf 65385145) (lf 11288276125704) (lf 65385145) (lf 65385145)))))) (node (node (node (node (node (lf 5639) (lf 64872127) (lf 6204150064894984) (lf 5639)) (node (lf 79387) (lf 22591337512) (lf 8175441552633898) (lf 79387)) (node (lf 21173128946708) (lf 7189177199251480) (lf 21173128946708) (lf 21173128946708)) (node (lf 124627) (lf 15416541869102) (lf 124627) (lf 124627))) (node (node (lf 4758337233296296964) (lf 202023) (lf 6907838048785420) (lf 4758337233296296964)) (node (lf 85543) (lf 30089963555) (lf 85543) (lf 85543)) (node (lf 17067308306584) (lf 7895475986406424) (lf 17067308306584) (lf 17067308306584)) (node (lf 25475669) (lf 15417615610934) (lf 25475669) (lf 25475669))) (node (node (lf 6316367367) (lf 221519) (lf 11289886738452) (lf 6316367367)) (node (lf 14373640747) (lf 15420854419534) (lf 14373640747) (lf 14373640747)) (node (lf 14114132549) (lf 7191377027829790) (lf 14114132549) (lf 14114132549)) (node (lf 64868007) (lf 17070110579776) (lf 64868007) (lf 64868007))) (node (node (lf 7400970914441363) (lf 13770105589776) (lf 25543366718) (lf 7400970914441363)) (node (lf 25681546895) (lf 6415532250651664) (lf 25681546895) (lf 25681546895)) (node (lf 28105873039) (lf 16516057685036) (lf 28105873039) (lf 28105873039)) (node (lf 8460704723606702) (lf 28368257080) (lf 8460704723606702) (lf 8460704723606702)))) (node (node (node (lf 99987) (lf 206083) (lf 8176261622958088) (lf 99987)) (node (lf 82573) (lf 51147820) (lf 8175442357940272) (lf 82573)) (node (lf 24878343831) (lf 17062862805016) (lf 24878343831) (lf 24878343831)) (node (lf 60951) (lf 8739903875619886) (lf 60951) (lf 60951))) (node (node (lf 27022140041) (lf 207153) (lf 8175437526102028) (lf 27022140041)) (node (lf 8104935922943110) (lf 16517144830006) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8471207455) (lf 21221627934) (lf 8471207455) (lf 8471207455)) (node (lf 54885) (lf 7895892329801782) (lf 54885) (lf 54885))) (node (node (lf 23529856647) (lf 217441) (lf 7330601346556948) (lf 23529856647)) (node (lf 14642600491) (lf 16522790363232) (lf 14642600491) (lf 14642600491)) (node (lf 29178038921) (lf 8740314044999710) (lf 29178038921) (lf 29178038921)) (node (lf 33481412297) (lf 7473270497516620) (lf 33481412297) (lf 33481412297))) (node (node (lf 28628560517) (lf 11979106311192) (lf 6696735035905060) (lf 28628560517)) (node (lf 15183667759) (lf 12526288923664) (lf 15183667759) (lf 15183667759)) (node (lf 13040393801) (lf 17066889341996) (lf 13040393801) (lf 13040393801)) (node (lf 6633282059200667696) (lf 14524551819312) (lf 6633282059200667696) (lf 6633282059200667696)))) (node (node (node (lf 51712645) (lf 206095) (lf 10189301360652) (lf 51712645)) (node (lf 13078217174158) (lf 30115938348) (lf 8389847395389490) (lf 13078217174158)) (node (lf 8668436978551958) (lf 12527362665496) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 31765077) (lf 30089966644) (lf 31765077) (lf 31765077))) (node (node (lf 44899979) (lf 212283) (lf 12665895809038) (lf 44899979)) (node (lf 7663276553) (lf 33328787514) (lf 7663276553) (lf 7663276553)) (node (lf 104131) (lf 8456227726056478) (lf 104131) (lf 104131)) (node (lf 124651) (lf 15420031537210) (lf 124651) (lf 124651))) (node (node (lf 10876099081) (lf 209261) (lf 22053705764) (lf 10876099081)) (node (lf 14911036967) (lf 7469551592681488) (lf 14911036967) (lf 14911036967)) (node (lf 61710027) (lf 7893279110618152) (lf 61710027) (lf 61710027)) (node (lf 8742248285573288) (lf 14519709476872) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 48049811) (lf 15419375140888) (lf 13491057494052) (lf 48049811)) (node (lf 23802499729) (lf 15412515340304) (lf 23802499729) (lf 23802499729)) (node (lf 6056784125626454032) (lf 14183076237356) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 127717) (lf 28371376196) (lf 127717) (lf 127717)))) (node (node (node (lf 43851399) (lf 218393) (lf 6696319497816076) (lf 43851399)) (node (lf 26147) (lf 14591925725230) (lf 26147) (lf 26147)) (node (lf 7664325145) (lf 14039194304536) (lf 7664325145) (lf 7664325145)) (node (lf 56988313) (lf 14183613110324) (lf 56988313) (lf 56988313))) (node (node (lf 38083205) (lf 209221) (lf 8175850111400974) (lf 38083205)) (node (lf 24874666633) (lf 14045667956808) (lf 24874666633) (lf 24874666633)) (node (lf 8036632260609156) (lf 7471615056047134) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196965) (lf 17072526508090) (lf 61196965) (lf 61196965))) (node (node (lf 23798817417) (lf 199555) (lf 12255731147824) (lf 23798817417)) (node (lf 23802500775) (lf 6133644954980368) (lf 23802500775) (lf 23802500775)) (node (lf 27567950477) (lf 17065010298920) (lf 27567950477) (lf 27567950477)) (node (lf 12885191691914318) (lf 14524542906382) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 20574972553) (lf 14044987168798) (lf 12666692202534) (lf 20574972553)) (node (lf 15449482771) (lf 6132958833949720) (lf 15449482771) (lf 15449482771)) (node (lf 32401365649) (lf 17072526508076) (lf 32401365649) (lf 32401365649)) (node (lf 126695) (lf 12116138418184) (lf 126695) (lf 126695))))) (node (node (node (node (lf 71301) (lf 64609470) (lf 6486037360566280) (lf 71301)) (node (lf 81563) (lf 14044989790248) (lf 13491862800426) (lf 81563)) (node (lf 15986880051) (lf 8455814603886616) (lf 15986880051) (lf 15986880051)) (node (lf 6128138514200037396) (lf 14042147094574) (lf 6128138514200037396) (lf 6128138514200037396))) (node (node (lf 22720877191) (lf 199979) (lf 6274931663331340) (lf 22720877191)) (node (lf 5299825684777029154) (lf 32255041588) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 11056284949046314) (lf 8458838260885528) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 48719) (lf 14043220836406) (lf 48719) (lf 48719))) (node (node (lf 4866635141830415366) (lf 217429) (lf 6274520420209684) (lf 4866635141830415366)) (node (lf 14376787499) (lf 17070121873486) (lf 14376787499) (lf 14376787499)) (node (lf 5912387943877872708) (lf 8458014432464926) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16270021193) (lf 17072526508096) (lf 16270021193) (lf 16270021193))) (node (node (lf 11422411283) (lf 14590444349456) (lf 15970877886544) (lf 11422411283)) (node (lf 8385998717799566) (lf 8456225847008272) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 32132404879) (lf 16803884) (lf 32132404879) (lf 32132404879)) (node (lf 15195757137) (lf 28362987556) (lf 15195757137) (lf 15195757137)))) (node (node (node (lf 5509637) (lf 222127) (lf 5217064030575628) (lf 5509637)) (node (lf 8463855119) (lf 51150892) (lf 8177091625394224) (lf 8463855119)) (node (lf 33201943223) (lf 7893276963134488) (lf 33201943223) (lf 33201943223)) (node (lf 126681) (lf 8459665847402542) (lf 126681) (lf 126681))) (node (node (lf 7048438653193348) (lf 211253) (lf 13487836268556) (lf 7048438653193348)) (node (lf 5513169417) (lf 42762298) (lf 5513169417) (lf 5513169417)) (node (lf 50163359) (lf 14177439078430) (lf 50163359) (lf 50163359)) (node (lf 58987) (lf 8741141899952182) (lf 58987) (lf 58987))) (node (node (lf 7258857692533894) (lf 197987) (lf 15962811191316) (lf 7258857692533894)) (node (lf 6588484109) (lf 17074693664880) (lf 6588484109) (lf 6588484109)) (node (lf 31329718921) (lf 22562232360) (lf 31329718921) (lf 31329718921)) (node (lf 32407669417) (lf 8459669873934412) (lf 32407669417) (lf 32407669417))) (node (node (lf 8139287) (lf 13424765463576) (lf 6274934884556836) (lf 8139287)) (node (lf 15179471401) (lf 8738250581634064) (lf 15179471401) (lf 15179471401)) (node (lf 13040393745) (lf 28476208172) (lf 13040393745) (lf 13040393745)) (node (lf 32407659185) (lf 28366133296) (lf 32407659185) (lf 32407659185)))) (node (node (node (lf 51718789) (lf 215313) (lf 12116139466764) (lf 51718789)) (node (lf 59064991) (lf 33328787500) (lf 14318375575608) (lf 59064991)) (node (lf 7664855593) (lf 7893826718952472) (lf 7664855593) (lf 7664855593)) (node (lf 25473561) (lf 27400372276) (lf 25473561) (lf 25473561))) (node (node (lf 7118946179815563) (lf 211265) (lf 5992632319232014) (lf 7118946179815563)) (node (lf 23800925861) (lf 27423184960) (lf 23800925861) (lf 23800925861)) (node (lf 11427678725) (lf 21223204894) (lf 11427678725) (lf 11427678725)) (node (lf 124579) (lf 14595931543610) (lf 124579) (lf 124579))) (node (node (lf 9575653213215752) (lf 205711) (lf 12254388970534) (lf 9575653213215752)) (node (lf 8468059687) (lf 10877016226832) (lf 8468059687) (lf 8468059687)) (node (lf 105037) (lf 15415736559656) (lf 105037) (lf 105037)) (node (lf 28628523) (lf 14527762571272) (lf 28628523) (lf 28628523))) (node (node (lf 6414433838244998) (lf 21918930974) (lf 6274522836128806) (lf 6414433838244998)) (node (lf 23802237072) (lf 7473125005498384) (lf 23802237072) (lf 23802237072)) (node (lf 28105874065) (lf 17069305270316) (lf 28105874065) (lf 28105874065)) (node (lf 33349552340) (lf 5990982246471688) (lf 33349552340) (lf 33349552340)))) (node (node (node (lf 6977933276680327) (lf 215327) (lf 11288812996620) (lf 6977933276680327)) (node (lf 91811) (lf 17065826906158) (lf 91811) (lf 91811)) (node (lf 16257413673) (lf 16513104904216) (lf 16257413673) (lf 16257413673)) (node (lf 63069) (lf 17069842143284) (lf 63069) (lf 63069))) (node (node (lf 73231) (lf 214345) (lf 11428946791444) (lf 73231)) (node (lf 31321318057) (lf 16519569137736) (lf 31321318057) (lf 31321318057)) (node (lf 27041351) (lf 13765120652318) (lf 27041351) (lf 27041351)) (node (lf 118375) (lf 14595394670656) (lf 118375) (lf 118375))) (node (node (lf 7329364009621640) (lf 42763828) (lf 14317315465264) (lf 7329364009621640)) (node (lf 25682075303) (lf 11976528386064) (lf 25682075303) (lf 25682075303)) (node (lf 27971130508) (lf 7895890450753576) (lf 27971130508) (lf 27971130508)) (node (lf 32409245391) (lf 14523470733332) (lf 32409245391) (lf 32409245391))) (node (node (lf 24870465161) (lf 14594742986782) (lf 6908254392180778) (lf 24870465161)) (node (lf 5516420955310408722) (lf 7047752515075096) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 32405562001) (lf 14042147088430) (lf 32405562001) (lf 32405562001)) (node (lf 31780457) (lf 15964429144072) (lf 31780457) (lf 31780457))))) (node (node (node (node (lf 71303) (lf 31769153) (lf 8385993467518984) (lf 71303)) (node (lf 41760395) (lf 17065021599784) (lf 6486180168229936) (lf 41760395)) (node (lf 7395364375) (lf 20416321560) (lf 7395364375) (lf 7395364375)) (node (lf 55937685) (lf 16516057694254) (lf 55937685) (lf 55937685))) (node (node (lf 27022135943) (lf 212269) (lf 8174887770284044) (lf 27022135943)) (node (lf 24607806119) (lf 24470385718) (lf 24607806119) (lf 24607806119)) (node (lf 8740697655) (lf 8742237385056280) (lf 8740697655) (lf 8740697655)) (node (lf 12391577405141072) (lf 17066889347126) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 21378702983) (lf 214359) (lf 6274932737073172) (lf 21378702983)) (node (lf 5372024291182003210) (lf 16521171361876) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 31325523653) (lf 7895339352758302) (lf 31325523653) (lf 31325523653)) (node (lf 6489413298765219912) (lf 7473269960645704) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 9714463336047620) (lf 15419373043728) (lf 6203878945082404) (lf 9714463336047620)) (node (lf 6589012521) (lf 19344156688) (lf 6589012521) (lf 6589012521)) (node (lf 16383207117966) (lf 30089963564) (lf 16383207117966) (lf 16383207117966)) (node (lf 29679153) (lf 14523476500522) (lf 29679153) (lf 29679153)))) (node (node (node (lf 9705989) (lf 206089) (lf 7328126371634188) (lf 9705989)) (node (lf 10069198377856014) (lf 27423184940) (lf 7331017689952306) (lf 10069198377856014)) (node (lf 25683650199) (lf 20416325656) (lf 25683650199) (lf 25683650199)) (node (lf 108183) (lf 24444431412) (lf 108183) (lf 108183))) (node (node (lf 71179) (lf 210231) (lf 11015017736206) (lf 71179)) (node (lf 7661178377) (lf 27691621434) (lf 7661178377) (lf 7661178377)) (node (lf 17071673) (lf 17063668111390) (lf 17071673) (lf 17071673)) (node (lf 120549) (lf 27669332026) (lf 120549) (lf 120549))) (node (node (lf 7259959083209862) (lf 201065) (lf 11704364717092) (lf 7259959083209862)) (node (lf 10558616212359180) (lf 6132545443344400) (lf 10558616212359180) (lf 10558616212359180)) (node (lf 8177644761352328) (lf 13766462822440) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33483510473) (lf 8740320487450702) (lf 33483510473) (lf 33483510473))) (node (node (lf 8138247) (lf 26212335640) (lf 12116667949092) (lf 8138247)) (node (lf 8737018385) (lf 14587878470672) (lf 8737018385) (lf 8737018385)) (node (lf 10891858449) (lf 26862452780) (lf 10891858449) (lf 10891858449)) (node (lf 16593398636720) (lf 14527773581362) (lf 16593398636720) (lf 16593398636720)))) (node (node (node (lf 3936775) (lf 210195) (lf 14315162738700) (lf 3936775)) (node (lf 59064985) (lf 12530341407790) (lf 59064985) (lf 59064985)) (node (lf 8739122713) (lf 13764315345944) (lf 8739122713) (lf 8739122713)) (node (lf 59093717) (lf 32241647668) (lf 59093717) (lf 59093717))) (node (node (lf 10339228165) (lf 219457) (lf 6204150870201358) (lf 10339228165)) (node (lf 24876765863) (lf 28496930880) (lf 24876765863) (lf 24876765863)) (node (lf 28642218693) (lf 14589757515806) (lf 28642218693) (lf 28642218693)) (node (lf 28627557) (lf 14596199980090) (lf 28627557) (lf 28627557))) (node (node (lf 28089589389) (lf 203659) (lf 12117486886954) (lf 28089589389)) (node (lf 14910510607) (lf 10877021469712) (lf 14910510607) (lf 14910510607)) (node (lf 14651005453) (lf 7893828866436136) (lf 14651005453) (lf 14651005453)) (node (lf 61707947) (lf 14523468636172) (lf 61707947) (lf 61707947))) (node (node (lf 11960332809) (lf 21918935070) (lf 6486041387098150) (lf 11960332809)) (node (lf 16516476653712) (lf 8739899849088016) (lf 16516476653712) (lf 16516476653712)) (node (lf 32405562063) (lf 14596199980076) (lf 32405562063) (lf 32405562063)) (node (lf 31254071) (lf 9639008671752) (lf 31254071) (lf 31254071)))) (node (node (node (lf 3359904261) (lf 198949) (lf 6485350702664716) (lf 3359904261)) (node (lf 5263725831013024772) (lf 51147828) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 24878338713) (lf 7472851201331224) (lf 24878338713) (lf 24878338713)) (node (lf 63059) (lf 17070110579764) (lf 63059) (lf 63059))) (node (node (lf 4165213703) (lf 212301) (lf 12665897381908) (lf 4165213703)) (node (lf 8175442375036068) (lf 14595952257100) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 60658375) (lf 16513910207518) (lf 60658375) (lf 60658375)) (node (lf 27577895) (lf 14183613110336) (lf 27577895) (lf 27577895))) (node (node (lf 7330465535301768) (lf 13421542128656) (lf 13492950173746) (lf 7330465535301768)) (node (lf 32128197295) (lf 19344152592) (lf 32128197295) (lf 32128197295)) (node (lf 10892381711) (lf 23367539756) (lf 10892381711) (lf 10892381711)) (node (lf 63299279) (lf 28358793236) (lf 63299279) (lf 63299279))) (node (node (lf 24872563337) (lf 16518888349726) (lf 8385998030921770) (lf 24872563337)) (node (lf 16654588003474) (lf 7892177451498520) (lf 16654588003474) (lf 16654588003474)) (node (lf 8459670569719952) (lf 17065815599150) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 65400505) (lf 6203737748031496) (lf 65400505) (lf 65400505))))) (node (node (node (node (lf 75403) (lf 199939) (lf 8175436989231112) (lf 75403)) (node (lf 79509) (lf 51144748) (lf 12255717516336) (lf 79509)) (node (lf 5588619561984091158) (lf 14176633772056) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 61017) (lf 7473129032030254) (lf 61017) (lf 61017))) (node (node (lf 27017941637) (lf 219439) (lf 12250885678092) (lf 27017941637)) (node (lf 6415535501558918) (lf 14180682603574) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8740695583) (lf 8737290388000798) (lf 8740695583) (lf 8740695583)) (node (lf 59093152) (lf 7473130105772086) (lf 59093152) (lf 59093152))) (node (node (lf 27824824975) (lf 207763) (lf 7330463907602452) (lf 27824824975)) (node (lf 31451858058) (lf 17070935568468) (lf 31451858058) (lf 31451858058)) (node (lf 31325523593) (lf 7895476791712798) (lf 31325523593) (lf 31325523593)) (node (lf 6489413298765205544) (lf 8740319682144328) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 40184467) (lf 11222520970264) (lf 11429473176612) (lf 40184467)) (node (lf 8737021481) (lf 14587878467600) (lf 8737021481) (lf 8737021481)) (node (lf 10892384841) (lf 24444431404) (lf 10892384841) (lf 10892384841)) (node (lf 29678161) (lf 15971283161130) (lf 29678161) (lf 29678161)))) (node (node (node (lf 18106885) (lf 203021) (lf 5991532539160588) (lf 18106885)) (node (lf 25677346447) (lf 28505319468) (lf 6909217538604082) (lf 25677346447)) (node (lf 6697699689188502) (lf 14176633776152) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 16934037458070) (lf 16806964) (lf 16934037458070) (lf 16934037458070))) (node (node (lf 37558923) (lf 219447) (lf 11291506264078) (lf 37558923)) (node (lf 14105727525) (lf 30107549754) (lf 14105727525) (lf 14105727525)) (node (lf 35395) (lf 11978412153886) (lf 35395) (lf 35395)) (node (lf 120551) (lf 33317486650) (lf 120551) (lf 120551))) (node (node (lf 10876100109) (lf 199021) (lf 13078754262052) (lf 10876100109)) (node (lf 6589011495) (lf 10464704606224) (lf 6589011495) (lf 6589011495)) (node (lf 20748875) (lf 15415736555560) (lf 20748875) (lf 20748875)) (node (lf 8742248285587656) (lf 8459670947676244) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 41759383) (lf 14178129583128) (lf 12254106903588) (lf 41759383)) (node (lf 5478632320136138768) (lf 13763241607184) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 15192072777) (lf 30089969708) (lf 15192072777) (lf 15192072777)) (node (lf 124595) (lf 14318369022008) (lf 124595) (lf 124595)))) (node (node (node (lf 39654023) (lf 211225) (lf 5992632050796556) (lf 39654023)) (node (lf 83491) (lf 26218102830) (lf 83491) (lf 83491)) (node (lf 16255315481) (lf 15413589079064) (lf 16255315481) (lf 16255315481)) (node (lf 59093705) (lf 14595394670644) (lf 59093705) (lf 59093705))) (node (node (lf 9434640309031940) (lf 200005) (lf 6486038165872654) (lf 9434640309031940)) (node (lf 31317118601) (lf 32255041600) (lf 31317118601) (lf 31317118601)) (node (lf 28642216581) (lf 12528166399006) (lf 28642216581) (lf 28642216581)) (node (lf 28625445) (lf 15421642156090) (lf 28625445) (lf 28625445))) (node (node (lf 23794621065) (lf 215971) (lf 14316510158890) (lf 23794621065)) (node (lf 5442533085787212814) (lf 7469963909544976) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 5984586550283113484) (lf 16515252384808) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 12814822679300140) (lf 14527763619852) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 5047131659050690568) (lf 21918941214) (lf 6486178826052646) (lf 5047131659050690568)) (node (lf 7395894803) (lf 8459661820870672) (lf 7395894803) (lf 7395894803)) (node (lf 32401365705) (lf 15421642156076) (lf 32401365705) (lf 32401365705)) (node (lf 65400551) (lf 7328538151626760) (lf 65400551) (lf 65400551)))) (node (node (node (lf 9808654857) (lf 207141) (lf 6204150601765900) (lf 9808654857)) (node (lf 22591915140) (lf 27691621428) (lf 22591915140) (lf 22591915140)) (node (lf 24878076056) (lf 7473126079240216) (lf 24878076056) (lf 24878076056)) (node (lf 108235) (lf 16522768597044) (lf 108235) (lf 108235))) (node (node (lf 10615529999) (lf 213327) (lf 5992633124538388) (lf 10615529999)) (node (lf 8175442375035016) (lf 17069853438028) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 102985) (lf 14177439088670) (lf 102985) (lf 102985)) (node (lf 61198023) (lf 17069842143296) (lf 61198023) (lf 61198023))) (node (node (lf 4938833749578622995) (lf 12528860032016) (lf 13081438616632) (lf 4938833749578622995)) (node (lf 32123999911) (lf 15412515330064) (lf 32123999911) (lf 32123999911)) (node (lf 6020685853485732878) (lf 14042147085356) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62772911) (lf 28363538470) (lf 62772911) (lf 62772911))) (node (node (lf 7612490269928596) (lf 26216519720) (lf 12254912209962) (lf 7612490269928596)) (node (lf 7664330261) (lf 11565286838296) (lf 7664330261) (lf 7664330261)) (node (lf 58963) (lf 8456779629358126) (lf 58963) (lf 58963)) (node (lf 33481405113) (lf 6203875186985992) (lf 33481405113) (lf 33481405113)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x99a8812211884a811a00699b86268148db637b856213b90ee4b39106149851e02d867a1a786b67eda58a805462799a885221386261379e9e1778f7e9668ff637183023e7891232ea65a30c666f13ea66e7fc668f2b38d099a1c4fa7fc84de9a1a0169a2c652981668713e9ff27a7a5a299fa6837ea866a815667f1108d0999ec9f2014462780884fa7fc8626155a006154884a137857e8148e0215280d603680327a787ee35c8f8231f8ffe2428cce3a2665f997854d1fdc4de35f8d8e15380321fd667724d892e6654627189884a99a468f00b803e1538d821fd462780884de801862619e868d189e02213e9ff213086264b390ee99da64a99b84ed99dc4fa7fca673198a05599bc07601ba5d27ef4627801a022189a669998e056816a4b6985ce9a3af661305c827a06d4627446910613784fa7fc84c2204a6621468d5637c800e02da05a7ed862618aa616805462713784fa7fc865e1919faa8058186984462344691061898622355800e148666b1378f7e1fa666713e9ff2191863e805666313e9ff21308812212a006155851d997c0321f9665b28b8c7e37f8e89995ccb231f66533fda039993cdc63a1664b13e9ff2991cdbe815663b98ea049990c0da152663f3848c7d98ec4fa7fc88027efa637027a53d98cd2ae49c662f3d2878198ac4ca441911a148800e18a66271e08f428156623816871a7ed661f3a8a05940dd036005660b19e882202da0469828521986d03e0056617063a6131c2a501983c4c619e851e148882a02da0461c09fb5982cdf21c1a059208c67a1318822147851a37c80b6816870a7ed66077eaa6031139fd992cc4d292c51534b39151434c3c2417d05e434658f963891197fc0d231f49d326189d197ec0da31f44ff134809213f65f7033854541dd2d245145031348501414c9fe273503b414928d142d2ce44144fb965850a455a032972809202884fa0269fbe8129faa8158ae62ac9039412d04a443450b134850a41d658f0f89fd91a5c98a0348b2238189f91a4c6961a4a58d97bce9e18965932638d09960c39a223450b0249faa142a022199a055455c4d2960450b134a5b680ea5ce7efa59214250434b4911d142c50a1acc59e965450b9739fbe96da03a134a0061318dd697ba04620885021428552172801e0088092028a05237ba5f61ac851e4429042455a5fa966a03197ec2fa1f446b31a786b280565f78129faa966a032245a01618f86323aa87928158ae68168ab23c59cd91acc67a1ad86b296365f3134850997be05637584d2142801e02480a27eaa04a2b98ab26c9865a96ca01597adaf61e49a69961c4d296165e726180a237689cd978c67a09c87a9977c4d23738501976d2ce44665d74b49155974dfaa1119fd9973c09a972c4d241d65c726189d2014a5c32a28add96fc03227c83563338a7196ed07e470d2ae47065b7170a597134a59596cc6d218c65af13484fd96ac4d20288dda14165a74a1946b4ab90f513dcdbe01d84f540edb2651b87fe200a03a7fc946a142850280885d2168903a81465a33ab819a18f659f0c0a59b3df87f151ad46a7efa59280e85c2965cdd614065931ffa032960cdd63df87f2008850951ac09a41dcdd6142503b964a006385872a15a9b2637b867a51a946e00880560249faa960903a805870a965503b05d81be40e9106446851e18888121ee87e680c41bf41d81bd965e05a3ca8f6e6e9526341292623596593801946e1ca9afe1a3e55a1a2868e963dfb6962e05a063a501961c7e61fa802235c8509960dfaa1ca9fb60b8827a5bc657f13280b61a8852195ed09695dd2da435657311b826b31490de4af922d099c26600b826995bcf7e3e7656b137a56710887f1958c0b237b85214b1ddea63d88c673252c30668d09416d8266bb83266c150574b092c6415905a47890ce2898c4a0ef655f4aa91e1956e006808867e8054e9332f8bd634e422f08b8a753a3ce9235a8e8d955c77a1d29861954c7521cd9b81953cc0632b8c7d7fdc56a1559ff5952ccc234f65472e5a5432a08b2929dc41e1204a2f2928a2e31f4a6b29d8c5a29a653f2618c2e37489d194ec67a07da52994dcea634265332a38d0994bccce100652b5f381fe5f96527108842601465233338405390d2d64864e3f3908d4a38f4abb29f8ab9947e282170a2d9946e092170a09d17dc4d213585f5482d05a482651732f8ba234d651327a8a822e48b29943c9ea2cc650b2ee8d35941ca822b55fd37f59fc62069fd1940ceaa19064ff0f0a4fb43592da42f440b23d8cd210143f71028c620fd64f7065863d93cce9e3af64ef3788ea23b564eb1c5854d939cdc639f64e3226892e937c7ba20f64db31c8c5e935c15229b64d31ee880d933d52a5498da5932c93e92e64c70d284aa335c3fa0ff81462404c372fe8c363358c21930c41e12164bf930a4be74b88a272c64c363898a6226988992fc8c622b9c7992ec37211964b7816a0563c8a021060c1820628d0992cc09a14264af13084ed) (ReplayFast.packedGroup 6 0x3a58dbe19884ea43d92ae4a18ebd13ac62a001a04605ba032245a0161a38d7e35b800e1bf868280884fa7fc857e814857680e85523fd84e91a0c62a80884fa7fca0561988dbe13084ee01da691003c006811816e80c8916805862a808867a13e9ff2130a00620a85561a09fb61c2a05a37c851e44192ce49f90ee1a49faa1a3a0563a58dbe198800d1a4c4fa7fc8556130865e01b88211a0c62a80884fa7fca006155816e80c8006811882a245a01619e84c207780b61c8851a3aa910644292ce4b490ee40f868297687c61a39faa01b817213b8d52005468f136818618f468313684fa7fc865e99981867ea462b18a8d561a3a05a1a0a0551a3ce9a815462b001a04605ba03218a868e204882a205a00680e86e616ba05a3788622814468f3778006811867a05ba03213e9ff2130868e81686da1b986f2805a0067ed891637b80b605ea05218b8dc63d591224ab910e1468552156a6523a0468f3568006811867a05ba03213e9ff21308df2378a00681486ce1b885b68059fb6245817a18b91224ab915a1f787d60be87fa7efa03a3fda58d18ae0561a0862a8164683001a04619e816e80c84fa7fc84c21b686e61bca0168019fb61a3882a02d9122412852918ae056001a04619e816e80c84fa7fc84c21a092d2447868e80586d61b39fb680180b620a852a44392ae4a686291a3c4c2245865697b4683815867a4a5862b3c68ed117fcf263b4400713e9ff2001a0169a285fd001c00613e9ff21b486f6808855680145ff00184fa7fc84c217f92ae448a61e808855680187121c3a6a917fc006154867a13e9ff2130910e17f86de1ba86ee8019fb6816855a15880b637ca03a814852a20486233fd890117fe64a00184fa7fc84c2808855680187121c3a05a7eda6a644a919a4a3a66113acf6a3a0400713e9ff2130800680186de1bd87121c3a022805a05a7ed86463a8a6a6448912a4ab919a43d928e991800f05ba03213e9ff297688027ef84c213b805601fa04a815a4b694f8a9e3b0400719e816e80c84fa7fc84c213aa0168158dbe3a7865617f88027ef86221ee86424ab912218a800600384ee9628519190c4c243d910e13b8002146462313e9ff21958dbe13086224b390ee189c4ee01ba5d117fc4ea80584fa7fca5da35390ee7ed92ce1c6a62a81644eb05ba03213e9ff21b48706808a05a37ca60e44192ce49f90ee99ca05a05ba03213e9ff2130a5da815a4b636f8e9a3b084ee2a7807e98e416f13e9ff2130862680e816e80885769ada68698090ee4b3910613aa00617f896e811864280587029829fb5190c96e81185fe13aa0069ada68698090ee4b3862680e84fa7fc816e808857698a8d4e98845ff189a03a13e9ff205ba02215d84ea17a85fe956a6b66a245ff17fa65e7ed45ff13aa0069ada68698090ee4b39106189a03a13e9ff205ba02215d84de130868a35380b6805852237ca05a94081867ea89761c544eb9ada68698090ee4b3911a05b862613784fa7fc84c213aa04621a86821fd868e17f86427eda0169a9a6591a0c4ea811a6b69a1a60243b92ce44684fa7fc84c21bd87121c3a6aa80545ff033918217f853d13ac62680e816e808896a9ad84fa7fc8576130868219e869280586fe815a4b636f86621e0907613a47179ad862680e84fa7fc816e80885769ac46931a0867a189a03a05ba02225aa6b613e9ff215d864698090f24b491461e0877e92d87167ed827a9814683189a03a13e9ff205ba02215d8692805868225a86469ada60243c92d2451a6251a4c62680e816e808896a9ad84fa7fc85761a4a65e7eda6820619faa9acc65e09ea60241d877d9a0c4de18c665f137818e18c507741d90f11a4c16e80884de1a451833809181980c62680e84fa7fc816e8088576976416f9ada6ae05b51870658d0905bdfbe81584fa7fca6027ea806e46184de1308dbe19a84f669790ee43d92ce4ab9106446928641f816e3c487923afa4f23a5863680565b3061a5b1987c6ee987a65d1a3c4de1a3665f13e9ff2130867a1ba862a05e9fb5996e05a382a65d461d186189a03a13e9ff21568586801a6b281465e33328c7d208e64613b416f13e9ff2130816e8058e9e05d862a97881b505bc62680e84de20886321ea816e9965187811896f9ad862680e84fa7fc896e7f69b1e113a681460c0ce1534d4b130918246192ce4a7910643e851e1468d4a00084f19adc62680e84fa7fc88069ab9fbd9acc4de21a8e0216d86de15066af137a59d98acea298a66ab8169fb69a9cea21ab817a18a669f1b88e0216da5f5976c4fa7fc84c29a94d4f02d86a21308d4e1488d4a35584ea976a69d353c4c2441910a4b392d243b911e13a8d4e9a766a799184e99a8cc5e404669f05e86a218a662b1a98df298a669b11e89659a5c0da151482313e9ff21b386d2801a04615688219a4c4527ef65db97690ed99bc4de3df87ed472d23e472665b09c81b5962c50a43b5e9f16b86de1e846b716b8549189e68613784fa7fc84c2)) (q (ReplayFast.packedGroup 6 0x5923e41366db0d783b998acb3a2d78b766dda62a6dc66cf348a6ce92e9af624a9a619b5c3f69b4c3fa0e189019b3cd22254a4b99b2c9ea816522395790c946dd25648850ab46d90a99b1e4b642766c33428c7e2c3819203482619afd1fa2be5a874b691f969fc7721db97010f1c86a059a01e03c80fa60d43b30f18c420ec5a732ef8ae569be4b6469477f301877d69ace2a32880fa2768b562895a674099b81698cef240659331dc873e6c3514346d91415fec0e229c56cb2e9a50d481d2aa44e486b69f9a6221a9a8669a9a6612784b212b99325b297fa0d7905243590e24b692aa42f92061c580f669b8cbe69c66bb2a08d099adcd062b866b329e8d09220cf8a369487f21f8c7a22066970d78e95987c34a0e18cba0ff5a639a597fa21a9a8632a9a6264c835e69a88e2699905243592da42f83c269fa6b232f9a6e03da61e5b266b334f9a7d698da629aac396257a4c1987da6a21a9a8640aa61d9a5e65269fda6a21a9a8640b9a7d9a4c14a948668b94984559a1ce424ad668304c811a0144223107848208b82220ad8d520fe6667105a66599cccce0ff666720f892245c918f4b5918d998cbfa2658c19997d2da45b665b1eea465994ccc634f664b3bf9a8198ec9da48ad2da48a8c516a0cfc63f38da5698e63a698886a6a19a6a22c902a40b9a8269f84b212b849e5b297fa64c836232aa64669b80f60f090be4b690d68119a65991cbd232f8d3546cd1b646c66434aa920598fc1d22f38add98eda6221a9a8669a88b240a902e6a09a7e34f8d4232f8cc62f79a6e05997fa24396ca03d9fd598bc0f60f05a73348886a6a1902a69c9a8198aceee27aa6272a08b25988cfaa229a4dd987da82984cbde350660f0c983b5982ce023a166070918051980cbb62cc65ef2f18d35976c0f60ed65d3265a311963c42a01465673258b8234b50eb46d90e9956cd6e3a151774af917594fd24a92dd2be4315a773ef8fb63695a7334d8b3a2f78bc62eb8bd25b29a7269d9a6e29f81fa2768af9816ceee2c960570d8894a814511b346841634b92424b6835e2539119447d11e43560533278d1a1059fb6119604b0748b9e2a08ad9811c372414603b46b882211a60070e59a89494d2564945fbf12c8d3d1f9c3021f95fb793e83b97eac35e4145a8b126a4c169ec962697cef2407416b27c8c7d059c16600681694ffce164fec89640052973bf8f06369528f03d8a2149cc32630851db3ee9015452ceda3b98da5451ccd20ff4e0f3218bfa0d783261198e0e308512b228883d447d2da490511b4358465353ccd2353422f0e4822d10bc42e088848141ec8c641e4e973248bfa3a5510f494910749591ad43dc4ae952507b2fe8c920d783260ee90be43092da4b590d648684663388c2125bccca39b900121ac86a3e49a7921ad07a25b8869354c3460cf805125bcd0e354486b697907a2fe886a4b5921a4418c220c997fa334896e43d51073208c8643dcd3e69f486b41e924621a8d539529a7d21ada6a4fe93fe3468c8634b90322ce9a823e18f8e354886a3d8507b69a8bfa41e9932126849612796ca5fe9a7e3248d1a3439a5e2318326308921a4b590c249183c61f180e203d90322ce8b5e69b9a8269d8cca39b90cf27a8a7141ed07a5fe84ae25b9a7d41eda6a0d79a6641490d64b690be41e8326697507b32483ba2319a5d414cd2224d8416119503f28a8ec34868ebf4b591d93a8c7ba2484e9730883ba384d21a4b590c1383d21a4b590d9377c37e0ff4d7f37d9011354cfba3918da63b69011353c3860ff496f69a93fa4ff90326a0896b3ee901221acee63b6882b3e18f8e369482349590e5205c7ba8ba47f743592da46747d72a58d091f1cc9e34b44ef01f84ed1e1ccb230c477f26b8c311c5c8e232a83c11bec10a44192ce41846933848e0e31f46433f4901518ae66e3df804e36946271358e12990462313586222198c7e384a695188c4d615089023efa63d155cd8e365a5650f8cd9635f80c2151400713e9ff218aa02299c8005003d25643340070f8800e18aa022001a04625c9c7d0f8c16e80c84fa7fc87fa80e855680183e2204862616e8621189c16e80c84fa7fc88027ef862a8088006811867a130a05215f8db6190914a4ab90f6189464325ca62d0f8c556801816e80c84fa7fc87fa80e864216e8ff60f89fd9190c4fa7fca05636f816e80c88027ef800e18aa022130a05215f8f3a19092ae43d915a49c84ee015800a01f87de8128d5a2618dd230b905238d464318aa022815a0523ce84fa7fc857e001a04619e914a25c8781155c16e80c8006811882a13e9ff218aa02219e8972815855636f8f4219087824ab91490f8c16e80c84fa7fc880224483e27ef44eb3718e81003c006811816e80c8916805800e1bf86fa18a84ea80884fa7fc9faa1979fb609ea4b601b867a1a4878645192d241ea6111a4c006811862a25ca0211a0cdca28b8e8913ac006811816e80c8916805800e1bf862a80884fa7fc868e815a4b6) (ReplayFast.packedGroup 6 0x4b490f148fd2d24a051f34aa91f1428d2aa42850af4af90ad48ed2be4ae51674af916547bd2d647b51634b5916144bd2d644b42ff4b682fd462d2da46251334b69131466d19a4a852374669279473d19a47349e748f89e5423d23e423506f48f906d42ed29e42e4d674b38d6540dd2ce40d52334b39291421d2ce4214d674978d6548bd2663594c5348c8c51474d23a31450af48b8c51411d23631449e747489e50bfd0ae0bf40174118015968cdee149c4c6149659b0dc8467348846595bcc9e34bcd1a34b484f3df830621387ed942c41e125837e12164cb348a4c9940ccd29cb64f7333a735353c8f635347e713787e51e1cc061e1644b132a6a58cdc4d697d6033375a56d807c4de9665ff3136a501270c98627049cf26189cd486c4da93d430f304830d141c4d2141454b1358549153c4d615346331368631151c4d61514543135854114fc4d614f4c333018c312a6c98e2a649c726189c5272c98627249fb26289f918dc4da18d463f136863d18ec4da18e44fb13e9ff105bc16e80c47f313787f11fbc4de1fb47eb13787e9102c3861024d3b32f8d3947ec4d69a751e3136a5a1388ccbe94247c712a81ce07186b70148d520de83f908cccd2385859a15c858a1658a6a29ca5aa31d89f227ba3828d9a33610286b5089c14a12a81d20b782ee1e8822608c8d529f18d0694989b62b643c721a98321f183c66e18e229919b6e38996ee4788d3e3508c622cea6f62eb8bc69af91d66dd9b7265492da34789da29f8a7647e81de2be51e338996ee9919b6e03f8caa239849e4319952432a6be4aa8d364788c5a32b9a6a6de9b764359b7245bcb6e9c650d72a0a059389c4b29844e2360c83c66e18caa21a9b823888e265bb87b203c877645b8cbe34f8d3612799520d790d5389c4b23a49fbe3509b6e3178cae2ce8bb22f280fe4049b7a6dd9b723b1899634789da29f8af69c28a290f1d83221a8cc27ef8d3e34d96ee1278b3a03c995234883c6991a5ee2eb9b6e6dc9b7632989da29f81fa2be91fa4b691d642590be289829e16490c50f1d83221aa7f221a8cc27ef96ee6e0877660c80f21ec8d3634f849e654835e43581666db8e268098ff60f150d73488b3a2e89b7607e829e42592da4358462477c4166d4516f0598e8e80950c7127a7e20f047c79e8916e60c886a9f9a7f26dfa01e60c886a5bb80f24869b6e2e087c63f09b3e0d8a7ed1f1d21a6db8c9e346a7ea9e987c6312924a4af91de4318a260ec8e164008cb69f49b79486cc9e3328e6e4008fc26cf83620f090c24b59b1e4869271807d83221a96ee03c9b821ec87762e29b1e3ee88ce0f1a44a8078cca29690019fdc9920688ab269c9b719f9db7e21aa7e69fcc8ce6c767e79f7a7e59fbe7a69facd0e9ca67e76c78f929e79b7a3438e959f8c35e65467639d883b99e8d16e9e89b7d9f7c35e0d899528019b3d9f6c9ee31f67d72258e969f4c3266c767cf014a7cb0e28a759f1c1d211567c31188cf62be67bf27a8baa29c67bb29f8ab59edd2469ecd2d64868c1b2fe8c199ebc0320d567ab0d8a7a73278d1a0f0a53e1f167a322598326c788fe9e791da9c59b5224a9952814c35e814679f0c9a72949ccc9e3e49b7a2fe8d0e49c6007257a0059e6c0820556797515945e9e490110b4c2d2059516f60c916e6df5a6727597f945bdb8645b9a659d9c3622104d7f3f38d7d45be7666de886a6c788e6327a796404901a3e88fd224a9b3e0d89b5298887ba45b92da45792b242f83c2202858a3f96797515945e9e4cf9a3e291499d9e76621a678f3eaa7166cf678b144a3c59e1c3263a5676734388e66c783263a5a7669e0c35e6cfa716654677f0738352115677b6999b859ddc1c6014677327a8c7d9dbcb5e6dd676b28f8c7d9d9c8b60d88e9534ecbba34e67630d89b3d3afc9da2ae8a223af91ed9d7cec228766879a18fe59d6cbda05283fa31d8a719d5cd220d784659d4d032612674f0c483b19d2e4b60f051074af91dd439d0e644189799d1c73e80ecd1e80e67439c599659cfe70a287673b46789799cdc37e128814a0fe603b085a039956c96269851832d596fd456d2ae456474721a9b3e6bd85126e087461e894566db8b7e389a3b24608c7e3818b121898f0e956a3b5460cd027d69f2646084818ecdf568eca7331898c7d9cbcfc223d90019cacf926de67234b6a722435a71e6dd67272569af59c8ceee27a8ba6404901a9438b263f489662a386ea6a08e5a3db671f348a6ce6cf8fd2405892a256846a0859af5980ceee404901a31c8fd22598242980671b38a80fa2658a299c5c95e19067133bb823e9c3d01231ca6019c2da864754c1f2fe8c1d9c1c0fa0a8670347792be427603b80e89799bfc9da289513b4aa913a1b266fb6a190959afcb3a348a6462eb8bc69bd9b6e6dd9b7247581fa2768a7e4b6a6bd9bde6462eb9b6e69a9b759bcc9da6dd66ef07e9b759bad47e51e896992ecd2292ea6e724a91d99b8cb722df8b5a6dc9b6e9b7e5126dd504f))) (q (q (ReplayFast.packedGroup 6 0x5bd8326c7816e13e878a20083b1050c77e050812e111a5f5985c9da2be65d39f09b75808c35a0e583c22289b3d001d6ee0019af61ea927a80865c707f9af5967c99230662f39f48c2103ac0ea2cea2f29678d410e3c39a0e3659f12ca2f1960ccc234d62f303a8b3a0f19b7e8bc879a9609b722d9a5666db658303a9b7e9609b6e2d39b762cea58f2a081d22b765830f1a2f21e680ea2cea56739d8f718bce2f29de631f074a04a11589b694962f36df80ea2ce83c68bca5c66e062f32df8b5a6db9b760538cca39ea7bd47cc9963078ab6432d1f2487499b9889b510abc96247640eb0ab9b8660ca7ea03a41c334589969d78c1d03ac99a60c81c203a8bd66db8ca60aba31e2f29b722f79b822ec9b766e18e1e432a7de0ee50cb27690ca9578a1e265a2f18c7e7d28bcdb7a0adccae34f42af03a81b73309fbd03ac1c226698326dfa2f206d92426a180ea0d68c4a0d8835e6cf99522578fd212381de08f9b76959902103ad8328bc9b7e32781c206d924a92d80ea9fa83b903ae2f2070899a0f19832515945e03a80e204781360ada31e6df8c9e06d924a92da61503ad8329f78312070899a515945e9589b7a03a995208b841e9df84560ab81c69f3653f0e2805103ad8326df81c28bc81b64909a8695d899a0f19456517a53e6dc8d1203a9b5244684166bd8466118878e24a894a0779b3e0b68fd214b81c6073a5820e3888d03adb7e0f1899a07098328bc81b6490a5766a1a53e6dc8d1222580ea9e9631f0d6835e654842e96384818bcdb7e6e1a2f28c765673b18b0194fcbc22e781d26db9b7627692d2077821695982d98c7e80e9ca62f36e1a5629ca4f976db82eb32f8d45070c99a350983207082ea9fa9b850bae31e266a1f20ba9b7a07094560d49b1e3e5a5f28a187fa967a2f18c7d832070a7ea0f1899a60c81c20ea83127f6814e04d811e0ba9b7a515945e6e18cb69498c329f1907737489c90bac2ea6df478b05b87fa13e42eba038c16070899a0f19832515945e0c483aa7f6811e04d814e9499b6e9f182e90e9ceca2c042eb6dc89c697441c32668d422669b7e94f81c20ba9952515945e8c0a1f2a0383a66de41c3070a53e6e1899a0f18272154a3027f685e617385da053a31e8a1a2de6db8e1a01d8e1e92b90761e267c329f8af9070c99a6dfa53e07082ea654a8126de9456517a3020e9a1f19c6ccf62be43a708b83520d08052241839610b42eb60c8c9e0d7a3029f083b9070e8126dea53e266945651783128c081c2654841e08ba77e11581c624180520e5830e2118485070c99a60ca30201783a60389b7e26682720f185526d482ea3449b72074a0ae0bb81c217085de41fa2869c6a31d0bad8323278d2e490a57626683c6105911a1189af6077878e0ba68139849b7da03cd0e60c8c9ea02cd2e4918e42308653f94f9b7da01c38a0c368033b08a219ffe5363c3671b36d946a92b653f266a3029ca9b1e60c8c9e343832634ba53e9c667fb413922d9fccdca272673714b888d960c532960669f32b8d35266d8329a79b8632a849a12c99526df835e9cd81b6492a4b6266a6179fa83c1266d8329a79b869fa98329a79b8612c9b7e9cd81b6126995203ac0ea6c741b795b8d124099b722f39b8103ac35e32a827251694524909246492a5766a191ee92d83ba01783164099b822f68bb62f39b6e6dd9b7203a89da29f8d124b48af608180164a1907e06d8aba2af899a98567ef40d90b19fac8d66c767379cd84b26dfa69e6e183c6515945e4099b821e6a7e79e48f699dee77a6df67e30288dda97c67c360c835e42fa4b695d924a95b8ce224184669eac92a19067a33118a1d9d8ceee404675b29f8af59cdd83212c9b7e9a79b8632a9b7a3438d2e4918e42308a72f9589b799c6c3c660c889623ca7619bdc3b69b2ce1230766bf14b887d9a9ce7a29a669f12c9b7e986cf929849b7996fc99296f661360c8d0e95b92463908c9e980e56230865f72b683422a28051971c79a39c8f7196fe7d230765671e39af5958e7d260c6553017831a042925e41964eb27a8a61931c8b69ea5ff72ca9b7569fc0860238c3164cc39a4b6c0c631f438f0e3805147acab62bd9a8647a52d7027a5c54b4cd1e9f04e0f3438e0d088c4a208852cf32ea4c54afe712980505732990554aec01a96f52af333a75945bcc8a45b511b327911941ecd2241e462b137862917fcde217f52ab226a4d14a8cba69b2529f1d59a7d4a4cd1a95952831d5993113bcdc213b45671599ff549ec74a954526715ca56113dc4c213d446b3488469146c4c61465257135a4e91f7c4ce1f747db13387d91f4c4ce1f44523131852114ac4c614a451f131851d18bc4ca18b49a725f89a526ac97e26a4c272fe8c252becd1e2be4c232fe8c2111ccd2211c4463348846111bcd2211b4b073478b052c0cd1e2c04af73478af52bfcd1e2bf44f313084f1411d25641150a749590a5005d2ae005506b4ab9069497d2d298651bf4b491bd42dd2d242d50f3) (ReplayFast.packedGroup 6 0x34f67270508999435db826dfa2f2435661b1e1845626ea821435db7a6df98326e08f963438d2e4918e4240990d66e166033c29af597ac0962724f972ce814203a96ee2e28b863e59b7d0edc35e07e83b6808e4b680865bf0948a755fec17e07652732f18bae6dc9b7626589daa008c19475cba69f742eb2f482e92e8c9da07ea0224418a25266ccbe34f4783027845505bccca31da59e29b414360c899a6db8ca603a96ee03d8ba20508b3a05b9b861e09b7e2eb849e6dd99526c789da07e835e235914f9d2a0211e0c7826de8c062669b6e2e880ea5bb94565178d2612e841e4539292344a7ce6dc514f05b9b8603a8d2612e841e1e09b7a60c899a6db8ca65bb80f62e881422ce9456517924a441a4b61119b3e97a847a6c788d60ec83c20c48c4a288899230c8c5e9e4901d1e0d8322669b6e32980ea5bb80f62e881422ce87826df8bc62eb849e6dc9b76654899627681fa0d78a22441a0211e0c16e6e198322669b6e32980ea5bb80f62e881422ce8d263438d2ea0384ba490924a4969b721079a86441a4b642a878105be72a2e881422ce97fa6df8bc605b8d166dc50c70e58fd2257888534ccc4a0f0416f2e883c639c8bfa60c899a6db8ca60508b3a03a96ee34c8bae127816e6dd99523e88d1e27681fa0d7a5bd266cba20508b3a03a98322f48bbe6df84ba6dc8c9e3448d2e490a65e4319b864539b7a6c79456517a7929c5901a6cf892a0d88999453cba20508bd26df98323278b3a2ef9b723448d2e4918e4298050c72e881422f492726df47831118b9a6cf9b7697a89da0778a222be82962648a7a0688ae107ccfd2257902107ac2960a881f207a81fe1e0904e4534ba3986849e60ca7266e18caa4759b72050a61a6e08b3a03a96ee654835e6d49b1e10588d69e79b762e89b6e03d90c642fa576118846607d894a6bd9b3ea0ccf0aa0bcfd2404679f0d78caa29f81fa11890de438923a9908afe2be8c463c98fe59c9e61a127a79d05bc3c660ca726400836205b679f9ca99524759b729868d169e79b6e2658fba60c80ea5bb80f632499520d7814234c8b3a9c98e16a05679f4759b7234598320d781429868d320f18e7a3eea725475c1429869b822ce80ea5bb98322ee8b966db9b7603d8ca6276a79e6e18e1e28991d695d9a86a06849e654679f986849e050a61a2ee9b6e2e59b76276983232980ea5bb80f62ce99520d781fa808a4b60eda79e6c7681b0d781fa4b467d7405901224a8ec611b8afe9cbe642438416b03281699c9d8329f590019bdcc56342661b6df9b8269992730508b3a98650d749c9b1d050c1429c9a69e6de90d66dc8d169919b6e26580ea60c96ee03da5826e18caa12799520d7a72e9bd50d7050849e60c81429c9a5826e1a6466db80ea5bb80f69a79b7a2fe8d3631699524359b3ea0b8c5ea069016404844a2568eee6c782660c9a179a0be69e9919b6e5bb8b6e2d59b726dd8a822b78ad6025a82b37489cd384ce120ec68272a18da59c9db8260c81429609b8632a80ea5bba7266dc8b7a9a78d366de8cbe3459b6e03d8e1e265a815a08c182076672760c814212799520d79b829609b8632a80ea5bb8e2234d9b6e317a81a03d8b86405892a11b90de438a4b642884460a79b3e1d4a7259bccc529578a259b7c1de07ea6dd3b7ca8e3b78b25435ccaa0d78d223ea844642f922a435a6f1a06c1dea06681f0218159a06c1f607e9af66dd8a823c28b2da05ca2a3b0cec230644fb07284f996fd0ae808d0de48092d105bc8f26cf414303a96ee60c9b7e12e8c9e10781426db80f62e0a02296f9b723449292492925a92d90aaa039b7a05b8c063e49b861119b3e97a81de02e829e056872a0078d0a2c78f69a03c0ea5bb8d124a492463909832327a66196fe0226df80ea0509b6e12e841e515945e96f9b7a301a7cf342a77b2a18f9a9e4a75f6a0901196fc0ea5bb8b8260c80f61078c9e3439292492925a441a4b642a97fa6e184466cfa5ea077a80e0a58e16068a77a28a62f33e49a657dfcc4a2885a674099b855fee75e6c7414303a84ba10798326df8c9e5bb83c69f3a02239d81426dc8b763448d2e490924a6a1a4b68bc9b7a3018cb26c797fa699a5be3f48c7d699d8326e19b1e2358c9e3469b3e24183623eaa5d27df9a6648a62f36df81426dc8d1260c8c9e03a96ee2dda2f197ac396257849196fc39627a878a6dd81de07f84922559af5050c3c68088e7603a9b7e5bb8552515945e0509b7a96f81de9449b7607fa5ea3dc65bf3439832327a81234b924639083c639da80e038a5be29a681303aa62a5bb680f34398323278d2e49690aa03a96ee0a7a7eb1ca8f719dec9922b960239f3a7795fecc765fea0212c7e5362c78a999f7c9ea2ca67cf03a9b7e5bb9b1e3e49b7a9d78b762d79b726dda7bf2a0844e2b7675f60c8c9e3438d2e4918e4249c65f73ee90018bccd2e4918e428bc65d30d888a20f0478b27589ea974414339d89ae32c814229a44fb2a28ad9111c36222f83c1)) (q (ReplayFast.packedGroup 6 0x5bb80ea115878a6dc81da2dd817e1dd9b523438c86515945e654841634ba722490478b515945e949845603a8cce07280520de830e0ff8902211a50a49c47770df8a750a5c0ea04f812a054886a05296ee0388d0e32184960fb995227b9b8649c9b722dd8d2e4909246496a5766a18e4242a87763e582966c788d2306a14a9fda49d0a5d6ee06881da0a5818a05f878949cd9525bb8bbe9b792722d79b7627aa5122a08b262b78ef6072825949ccd0e3218d2e491925a39090aa0a581a23ede59e2b949ef515945e25a42536de8d0e321825239d89ee0c4a366517945603a825239d9b7a27b8fb66dc83123338d0e3218a7229a89d627a89926dd8c1e2d08a7e4859a862bd8ec63d84fb72ef92b927bc0ea33389ee0fe92ae31d837e5bb8a726548bbe3ed49ef03a8cce3438c86515945e12584aa65496ee27b9b722efa6de29c89ea6dd8b5e34b9272493e64249350d70df8405094c0ea6de8d0e321886a09492d643583120d19b1e60ca3672cea8097fdcc4a2be58330c49b7203a8cce6de8d0e3219ff66e188d230892163909a864ad98323858e5a3f989d23e88c4629989ea4049b763b1a31f2d0a7597fdce6e60ce63629a50d76de8c8634382524b59b7203a8cce0fe837e65490d62f689ee5bb52d721a9b7a03a94565178bbe60c83126c792ba3858e6e6e188d23089216390a5764ad8fe63e88c4e9e390124058ef26548eee6d4892a6bd9b76105821611c52bb0cf8a6a4ae89b24b581ca35458332ef90d733383fa31d8a7239ba6d5094c0ea6de849612a99525bb82523eddb7227bcb763218d0e34b92426a1a57627b8f972e99b7629f81fa2be8c4a477846127bcb763218d0e34b92426a1877649180ea3338a66264a7b11e2c1fa7fd425303a84aa5bb9b7a2ef825203a84aa5bb8496654a6de98a8bbe03a8cce3438c8634b92424919a86390878a9678a651e2c0ea33394565178c7631c89d631989ea27b9b762be8a7a2b5868249c425303a8cce3438c8639b825229c8d2e27aa76d1ddc9ea9bb8789094ce6e29a89929ed40076e09b7e6de90d60019a6508cc0ea0e1837e6cf9952050c94a105a599001db7e6e081425bb8b8a03a94565178232001813e054812a949886a1ec877609499520df84823e58bee0928d5207684553e5d456517a52603a9f5660c8a473548192342425305088165bb40076df82326e081425bb8b8a03a8cce515945e2059952107837e120a5220fe88fa0d1a5ae0018bee092825235448176e08b8a3438c8634b924295d8f9508cdb8205096ee2e280ea33394565178816654841e0df848208c80ba04f815221a87b21dda31e2918a3a3ed8d520728a8a2b84fb735384560728052304830e31f8fb61fa631f03a945651798323549f47072a5c160cc0ea3539b3e6d49b1e1eea4363e187e908cc0ea0508816654837e10784829429b825bb8b8a333840a6cfa5220fe88fa0d1886a1ec9b1e96b87760018fba258a6c26d487e61ee9f45001db825bb80ea94888fa21a87761ec840a3339456001a36608c855e9178ff28ec48176e096ee2e28d0e3218d2e490a57620546b70e086b5435db7e6e09b7a4359a6549cca6a29c89b62758c6627ca5269ac8af9435db7e6e081425bb8b8a3218d0e34b924295d80ea12599523e5d4565178fba08890120f181f66bd48175bba6de088422733d8461088d1da24a91de11a416f05ba52d050db826999b8205080ea05284aa3338d0e3219456517840a0899b724768fba4048ec60f19af6205831298d8c224859a863e58baa6dd8a7e2bf8216654837e0884f973338a6629a8c763fda521205e4f625943c73c18efe20a422703a8cce515945e2f0822623e8e7a97d414303a84aa515945e2d6a6e22dc9b766dc823608a8d528c740eb05080ea5bb98324358f960f1a6466db8d3e35080f632b8b3a2f19b7a6dc8d1649c43c795883c631790d69e58f950f1e6126e1a56260c9b7e4358f9605094565179b1e23583c698684226d4a79280790123f49b3e24188150f1c0ea5bb83c62ce8b822dd8b5e6db9b726dd8e7626ba4e9986d83203a96ee9869b6e03da6126e1a5626c788d63019b7e4358f9605094565178d0a9c983120eca4b6492a56e344a77a6dc67273018d0a30c84560258acea08661b4358f960f18e7660ca6126e1a5626c788d603a9b7e0509456517a61a0c4a7266dc8d1234b924a92d83ba0d8a7819c9cbbe9e48f61986cc061dfa619984cf92958db7e6de80ea5bb90d63e5a6122e0a8126db50d705098323278caa6dfa54a6e14f974358f9605082b53e5db7a6e08142435a54a6e1a7266db8e1e60c80ea5bb80f63e5a5626dca7d240f656360ca56210799520d7840e6e08142435a54a6e1a7266db8e1e03a96ee03d8f969ca8c5e3508b964059b7624a89da1198a2695790e1958db8205090d69529b869c99b6e387983203a96ee03d8f96958903e6dca72a3158c5e3508b964049b763428ec62768a7a289a70a2bd503f2658d1640f8c1d9cac142) (ReplayFast.packedGroup 6 0x4068eda6a0685f438a6424378d2207e89da42b8cea2be660732a83b90e4c7ea3e090150e2c38aa17a4c2107848a0d4839298168672fc877e2fb6863735877f32c877d26eccb226e8c31a17e4c20e2841e3188392122845630c817e0258051a16c17e098664b405a64a4064f6f2e98eee3db68579f885f1a14d236440684f2658ab9a12cc6231d8a6da11c9f608d8b29a10cd8e3e75fb70539fb59ddc1ce9dd683f2f682eda01c42aa01671f25283729e5841645f882211c438b0e2a4c1934cc229c7a4d1a0ec65e19aa245a0dce36042a81341b9275a03ca7e2bf68039e5a79e050653f0e4a53d9fdc23a12267df3238ca263b67d33b190119f3cef23d966f334789da9bc6687323a68630867b72f28d419ecc0e229967970dca79537acdea9fe67af1088a9a342679f208917d9e6c21698de63611c4ac334589962b06797252a6210edc9da0ed480f308a71e203669725186068fd5fb739d8bda29a591b006a7ad4b2dbea72486066cc52b7007803e0d54dff343a695282cc9a37f4a032fe8a024859226390922a41792b60ef8a0a3f94c370d79fb69d54a032fe8c36309991a0ef90be417922a4b28a01646ca06285922a4ac8fe50edc0f60ed4dff3238caa6464a573458c2128dca5628d8c7d37ecdfe37e8c7d9e3cd0e30867832da903d9ded9223279e819dbcdd63e750cb3458abe4328c2190dc75290d674b0d883b99cac99630767232eb8d419c7d1b645a60632f18d417ece0627ec828a86166ef05488ee0e1a5210b8cbc207482e19b8c9ba0d487859b7d11e93166cf3328e6e29864af41390fe92b66c3007815947ccc8a47c66b31d4829d1bfceaa1bf863998de72e2c0662b2e68f69986c32622883b9984c18618e660399790bd971cef6970cb9a2cb659f030a799963d48625a4a032808fe5941c0fa0a764c73438d2d92ee4ba05062f31d481f60a75ff737d8dc63695b8725481f611b5b8325384696dfc09297c4e573958e6a3695b7b48b91ca26941bf40d81bd089c1fa0898afd6ddce7a4005b7307e8461331ccc66108c9e6ef4cc73248c8661140eb03ca4c5001c00603a8cc634f80ea12b80056dbcf023be8da56d4cfaa2298fe56bdd0124058ec624a9af62c05b3f27e8c7d6c7c1fa9854ac330690ca2b04abb3458aba4328c196bdd20e43a8469654c9922b8545f7fd8461515c9929ec90d9514e57611a49c337489c145bccba9e4901231e83fa0ff85e61768f65001c00603a99525148cba515945e0d28f929e4901231e8fd20fe83fe4b39a7e240a72645ba525699d24234b595303a80066c79452515945e1258f926549b869e490124068fd224a9b3e0dc9b52988841645f88229b356ef31c8a71516c3861014b2727a8b25514c0066e0a2f26df516f04989ef0e083f9088c1260e0829507ac4aa05283f5001c1ea0019b7e6de8d0e0c48c863088e424918d2e6db8b3a2e08b4e2d996ee6dda58e6dc41eb08880066df9af607a499f3178c7a0fe42332f38f7107adb6e6de8d0e32180ea6d481ea6dc8b6626582329679b863069216487a65e6a1a55e69990124068c5e31e8fd224a83fa6c79b3e0389f7e98842336de9b6e07a9b722658b663438c8621a8c1a487a55e27b9b8638a916e28796ee27692be6dd41eb6d4a5066c7a49e5bb8b823c48d0e32180ea5169456514945e34b9242491925a95d9a8639090aa08c8c1a3088992267831e1d19b7627681ea0fe8c5e4048ec63bca5c62c041eb15480e2049813a07aa5260688455967ccd223e91de958cc7a0ff650792796ee2e08d0e321886a03e89ee6e18e2aa0589921d19b7669a91064928d2d927e7c62f381d28d9cd062b75af76de80066db9b7e0889af66dc89963438c862d9a7b634b5af76db9b7a3438c8603a849612a99525bb8b824a49242491a5766a18e4230689921d19b7627681fa2be8cf69c75a673b18eee6dd9257276a759477ccd239c88fa400424f091824e014477703392551d1cb9a94142236df9b8269987766df80066db9b822df9b7a3438c8603a94565178cd24768fba404a3665bb91de08899520dfa71625887466d49b3e6bd87aa23e927a97da6ae3949b1e20a87ba3be8bf290d42233438c8634b924295d822207e81f69809b75477d1da6db9b822dfa49e65491de92ed11e34b649f03a8d4e3ee8cd20df89620ff88fa1d163671dd80068d98fba40491da03a945651792ba927814610292d5927cfba40491da03a94565178f8e0f189669408d7e3a163673ee901247680ea3349b7e515945e353a45e8d9837e2588745917c8fa8ecc1460fd63673539f473ee983340491da4b5c3c625952bb0df842e08b8d514abcfba40451df03a8d4e6cf91de92e477703a84aa125877665452733998da5205cfba3c290111ddd6ee6df9b826de8816699429733488fa100425337689d1001c0066df9b7a3438c8603a94565178252038813e052815204a96ee0a589ee1dd83123548c2239092461e29b723e5cb7634b478b2ef9f451ddd456517a526)))) (q (q (q (ReplayFast.packedGroup 6 0xa5ca96da68ca722998dca2744ec302e80820574a1f3bc9011045ccce0fe83fe0548901044cec228740030448002045434f7f9834e41d699f0e1814623b84059cdc95a3f4838623ba735a66c38204a83f9a65cd3e317a9932589015a3bcd0a2a6a84335ba841943cef694368a33f48fc61fb680b0c981c19e5c2423c28b319cacd169ca6783135a8ed272c4aa272677b1eea7958bdcc8a9e052bb12692b940fcc8a40f41c332281c16e1cd0ea024c5b316a2f5300ca0a9de49e70dc9b85111ccaa11142ff30082fd260c982279491f374891d967c5b296767df022a8a113bccaa9f744c313084ed96cc4da96c698f0c98c9e3438c22485a5769d5698b32b8c31a61c4ae994422f126822d995cc069954b1f2d389da2bd419334281922c7698312c8e91377c49637751eb29f91e99acc0f69ac697f29fa379a5ecc0a2628cd23ee8c7d9fdc49a107a7f5a5dcc9e3249629a5ccd8635d8e8a15a8e818dac9862628d8635d8cbe2f58a62299814e3a0633b2f08ad9802c60686d456b2f6a941159c56a8da85668ce857a802696f261898a3338a6da5acc0a2628ffa3fb8c7da59cbcea5369630dc9549a57e95a90486628f5695b191865691464d733389862628e769356957302898a383cfd238369532e6a94d57acb3a984a94e57a8b422d995d157ad5ea2d395cda53c9862638ad57f9ccba7f9694b2638c0aa51c41e3426943261898a0528cce29969272eda6cda24c9862638ae19b7e122854864e84166cf263898a81663b700a803a0588bda055636b15aa0268da855e8ed6613261898a9b3645f172a92510ee89240c8da6a4d8439895ccb630c618b3348c0a2628fc2383c38631f443b2638c0a262803a5728fba4768f924ab892a56c8e0e3348c7e0d6a6120dfa2564f0843a12a8d0a4c2840e2e284679b7846510ecc0a3ee898a3348c7e0df93c20e1953a47694f600a843a0c4956225987ba1bb871a3c295aa862930a917941a14180061d784e68d7618b07ea18910ecc0a3ee898a3348c7e0df93c20e1835a3e495b23438c86476892a263a9420f38d0a103843a308896648586ee1c68f0a95d82da56a847207e9309a50cc0a3ee898a3348c7e53da94200aa1ee87788fa0f7941a1419fba157a1d9a50cc0a3ee898a3348c7e0e1953a3e495b23438c86225889e0fd941a8ec8152308930a5668e424919291383cf9256c91da24a94f6346936ea50953a9c595624f0841638369430c9892a228898e3029562342a052a4fc41e4f0659b439a599a24cda6a4d9656a4f8f924ab91da3ee95ba302898a560951aa508cd231f83860df954a25987ba1bb870600a898e3028d0a97c948e1108766a24a3d1a50d51a24a962a2638c0a4e38d0a107907a4f9693f01387f1a4ec73a8fa6937409902a56e4b2b568899656c422b08a8a922ca64eb2ec8cfb12c8d4130bcba693a491f30b89cd246c91e33e891949cce5249c4eeb3ba9b0207d96f53bac21607e96dd1c2c18e3aa87093b8ceea3b88da5499c4c6499659f0afa59da4cc4da18f8d92014692f40c9dd1a4ac18618c6927373809214169230ae86ea099691f2158e02150691b105a755165cca216545d737385d60228505a43c5bea435b8b2ac9b89a45ce021526913680899667d690f38080c2152690b3828541a41c0ce14f690370881fa5c468ff2bca4ed021c08605768fb0308545a3dc0c214f68f33808545a39c0ae042658b962a8e5a3bc54600e8da5a3ac0b214968e702d86baa3768e30308051a37cdf21485adb2d78b8a6b668db490a4c7321a4c5a35caa66b468d3148a8cf38da8cb48d911520eccd2400483720e8c4e20d65bb01c89a696e81b91c2c70a18e68c7042a46f47390718dec9da2d38af9895cc7a4049016382871221d854d882e20a895a382200a46d893c8061ffa35d882e20a89388068de620b1fe87fe88268c3a3088061ffa37da30e386200a475984c30621b87ed8f0ca52372808e273632f12b82e98bdcc7628f83f92b0cc8a2b05fff30e8c4a34b911e119434f32e81320d383f9272c34a32e8c32374a77e115a7c607189ca05286b60fe5fe70d28c31165cb66a13456b7ff857e15a85967f95fff8bd858a1589ffd8bde32e7fb608b3aaa61180de036162856280060378f0855e80d407f89da29e158a2f501bc07601f806e822680b321a809a2fe8be50e66df321a6dda2fd4421ee9449a2edb361ee9b691cbc6061cb68b71b6a8a9a2cd1e23aa921a34268af6f9860672368ab3aa8635a29c65687d632f15ca32d1cbc72e8d068a3171a5ada27dd0277387ba757688f139a2759e5c4169e5894aa23689ba26a89e195865284f689f8df865a831689b8ffa34619aa101a25e896a26a43e191a37da26c64e195a35da25e3fe8f486628d16893a24a0c6191a11da24c652192a35da23d17246389191ddce0a1dd688b2bfa8873368d2da20cf9aa1b4ceb33a90ada1fd27638d687b02680a230c68773618d923c345f304d85f202482eda1ccbbe3dc686f405a86b) (ReplayFast.packedGroup 6 0x24aa20a2f692be404902e409844eab6ab129658006a2aa6562d0a14a90286528e06657780ab4a634620b40b9026ab6ab46ad0486f17d8fd2405895a40484aa40b9026326a6560d6885a21b8f9aac4ab528828f8aacc620b3e6a6e214184aaab68eda2f6844a8828f8a2d0ab4dad4cd1212aab5277998de6b28b6603fa7a5ad4cc0612a8eda10dab5634245f73f49016256892a40484aa40b9026326aada17d8896216a656ad1ab429599e12637ab4b0d7a9c1995d0123b184aa301a65610d8d0a94dab5632c8f9a9dc8f8aad39e09995cd122d08d2e4909a86ad4a31e275a65517dc4aa40b902610d85f6ad1ab42ad2a5671e68bda95945f73018d0a94d898ead5814e3e68f8aacc914a39d85f5ad5cd122a7ab5677998de75e9c2e2d99119ad5c98e4af8a9a010a791acceb326376b4f4af8ee6ad36b53a0392560859c19ad3d5a656a8da5ad2de12ace98ddad1cd123268b6634b9242491a576390aaa2635a91a75c6b43632ab3f777ab3b0d7ab37235a9c1ab6cd1261c9cae71f9bda4afaada4466b3334495c256f9d7a70b9b6ea7a9119ac6cb7eac669b3256a9b22236b2f74a9cae9c79d79acadca6749a71e75c6b272d69dd9a7acb72a7a6b2374a814275e423708d9d1aa6f9c19565d59656f8b4e4af95a5ac7e9665706b1b2d39e09ac5cec6a0b6b13ac4980a2349871ac4c8d62399a95ac3c06236f84f1ac2c3122676b0735fa4e5247c8b2238989d027c09e2476b0319aa2e5a75e9d661887326126aff07482d96fcc93e6fc6afb17e85ea397a5f1abdc09a96b6af323288de23897fd447d11ea466aef0dc893e11b6aeb1e58ef22f38f69ab9cd3e3179015ab8c7721d59ae1ab7c9ea9e566ff2159015488c9da2cf8a210efc3be488a6fd118d20e43a8461ab4cb522768216ab465433b192552e7cb9e9506ad7051aad5ab6cb427286ad71e682edab4c94e3b2a635ab3e6de19686668f543a727683a5ab2c35e93f8461ab1d0da438918e481891a1af87b61438889ab0d18e39089263378c21a96ea5a11a69cf1d2829d6fcc9426fc56db4a7a9ce1dc96d9a90c1822a66557265aa42495cb3e49549ef955966e1d3969526fc9ae7f944272728cba0d29fe6109842226f80529a089edaafcc66342412326b8cb299e81222996abb2388c35aade3c22b96ab30d29fe62b38455aabc74e1d29745514d4524676aabaaa8b622e198e9aaad6822d496895c3c77a5c3586b22c88ca238986971ac93624f9c69aa9c93e744408f7f990760d2808e0fd6a43a90aa99aa8c996aa66a9f46d913daa6cc8e3458c19aa5dbe69cd9a9d711ea963bb8ef27116a9779c8f0a7176a6f07e8a7ea9b6a9382388028376a8f0e188ee1006a7f33384aa0d2a6e2a669fe6261aa7daa2ca1e2599015aa1c38605488ee94b6a8323ba3b1a9fe5262726a7b62aaa77a00988d47dc2166bd4abf2de81b247d8abda9bc46e9cbaa6da9cc74a0a641ef07b9035a9bcb4a2be5b1f2db8a7e6c76a6b31a901199ec98a99e42a32db82a147dc29a42a91f5a99c8d622f9c6da98d0960a7668b4ad81c69a26a5f3f4895a4084abf2de81b23ad8abda96e57a0a66a573bb8bae9a88d351c8c52e1e487212add1ee2ad52c34b08631a94ea521d387666c26a5371787326f25a8f6a3873221a6a4f07e84629cba80d047c11e01469d3413911127dc95a69842372d18216a74411f0e38532047823627d80dda92cb4608584729cba9d1a91dff206684263426a43990921da8fc2ee2c582d9a8ec94224d9c0da8dc6921526a3335d8d8639f4a932638a923546a2f0908be1a8ac17e02e82593f2c88e21f8fca1fc683f052a83d605d81603e968d094c0a2094693b1818eb6a4e6a270c087f114fc53e15080d61a46a233adaa1f1da81b284c419b06686399fccc5e3188889290ca429fc4b0f2c38d0927ccc5e318888504bc9f204b8a6da86c0ba0556a178c2a1f60ea9fe192ae4529288f2a92a49d337480962746a130d79b71a83e8c2896a20e894c7fa894487321c886e31f6a0b3f4901da81d1e23426a0306181d9a7fcc4a2c169fb93ea9193dbceee3db687f3769b7d260c982a1f4f6f4a88f6e2a38e5a9d769f7253a919a7cc326295650f2e9a50da7bd2ba93d69eb2d09e09a79c4aa9bb81e908ac9ea08a69e3030815d2cbcb2e2cd89ea2fd69df07d8469a68c9f2a6869db181892569fc34a41d9a7e0fe587723288e261d69d71d3876660969d33b2a80da73d29e1d88869a72ca7e07e8462a71e72e2be47731dc876621a69c3345a7850d4c3420d480511c5c9360d7a91a93e8715a6fc95a19047233bc895a1c869bb18f8d6e97c69b72628c0a31f67af00f8c129eb69b31b986de408507741d9fe51adcc621ad40a71748a420294cd73178c7a3f48cd5907cc5631b83f98f7e3de199864a90763df916865a8f769af0de830d9b4cc5631b83fd958cc5e95841eb333814a9b481e9067c4262a4819da6ae08e81d866282069a713784d6222697331a8c0e1fc8889a5bc14a)) (q (ReplayFast.packedGroup 5 0x34985f612e8d2a40b84361138d0a3eda14a7274fb72638a7a07e8b5e2a18fb654d8da63e68dd2aca8ae69318bbe4909d1a882da868de4fb71058b5e3268372a0081422528466a179ca626f9c9934ac5f640b8d2a5d897865cb8eeea0090123f4974d34ac5f640b8c9a5d8930a4c184165cba8025d389f63f49712404894e0858ec611a90da4a88e422ce8b4234a97829e4844e3ed97893e5cd123e5605b3388d2d814ca7e517c1fa5175b831cd959718186c54a8d0e295da642490a889447ca822e6a0592edc1f66e04ab72a092a128bcbb681645f717d902e4098ab644785f628b8f9a40b9026116aa8a814a14aaba95962599019852dd1ea009d69814dc9e53c94f698f94572a19a81447d02e28b84aa17d845aaa28c6a10d844e3428006478911e62aaa7661c511f116aa8a3f18c9a3f6aa6644787ea3e7886e3759456a26511f71fa14a2529c6d28bc5f640b902628b8ab774a9caea009d7928bc5f612a902e32692be814aa7a326902e17d8a2e4afa052116aa8a3178f9a12a8fda2418c06344aa6611284361138c323428006261899229e91e2447955e75ba86e2d0896634b8796491aace2ad511f344902e326a80254d9d22a1b8b4224a911e34b60533449ca271f9c6e2d0a4b928bc5f612a902e4098a2e78498de74a835e22fa20928bc5f62a784aa40b90263f6845aaa292be31a8fc63f387ea10d844e342a8ee001898e2a591e20108da63718dd6a268a2eab6945681498aa1ee988d814ea6621b545775c87ba7494a2f1e5a7cd17dc4aa17d8fd240b9026405901224a8ec628b8c0651598de75e9dfaa4690e29909cae235a0520c4877e77984363428a7a2a08b1e782545728b85f63f49016256901240b902651595973018edaa9192be116ab1e2f3a63e9e4844a2a28036569955e52e877e001826e08595968025457568959e9e44a2f12a8fd2405892a40b902628b9e126379d7a105a98e72b4a2f12a85f63f49016256892a40b8c9a4af8a2e62a98d261498ce635841608581d22f38ae6343945611a4a2f40b85f64af8fd24048ec6405895a24a8c9a0d7844e85288d628b886e7779d727099e022d3a38327684169e64a2f2f6800621b9df256c95ae75c9c26780a63e1e28ae6a4686060858cfe26d90e20e3920628ba7ea1b1614b7279ca671f8bce343a91a5158ae537fc416a63486f0c98dfd17dcfd212a902e409901625685f621ba14a78498de6b2835e239a20ba709cad852c4aa3f6891212a9016) (ReplayFast.packedGroup 4 0xa779c2d6e0cb3217d902640b97928529e0a2d79b81852dd7a5e48a8210d8d0a0018c6a4048f0aa2a9c2e1ea927a1819f2d746c6069fa5b8332681fa9958fd2acb4fb703d829d34ad0e295da642490a8862be4c2f2539b812cccd2a40b8c9a3ed8b32557956275b8eee71f901210d8c5e31a8c723f48d0a447a14a2a38d122dd9a8234b8f9a3748dc64919d7230b8e42aa89d652cccfb634a902e326841698e8d122dd8d2e490924695d8e420508b3228790124058eee24aa9de7084b3331a8c723f48fc63f3953a54d9d223bb901a10d892a342846a2a381de3698b323e68ba6749aaa2746663b105800698ea7ce28790123b18eee70881f61cd8606253a7eb11a86c648190e19f3cc723f4911e748a802728663b77b9c9e3bba82e8524fb73268d2a2d781fa9958fd240b8fb698e665740490163b1892a4a8846a3388cf634b924e2bf663b07e8b5e348845aaa29d0a31a8fa23f18fce0dc84361138d0a98e9d6a3448d2e490a57611b89e624a9a62701663b558955e2a18da63e68dd275c8ae62fea4c62ef924298e9d653edcd2a07e8b5e32684168148fb63f490124058ec624a92a211a60532d78d1234b924295d9a868144fb7116aa8a3f38fc63e88c6a))) (q (ReplayFast.packedGroup 1 0x9ac4b331058bb52c9ca822e48b2517dcb3240b902617d97923269d7a1059b8277e8d122dda05234b9e0a490a576ac88fd240490163c2892a) (ReplayFast.packedGroup 0 0x2e4c1f6))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,32812),(3,219929),(5,7154040715702963204),(27,13488918383109),(31,4185614701918446633),(33,7048439326118534),(35,7508316920037529),(39,52529813),(41,1102242702679172717809797),(58,1750639122602799633),(68,960891118572424956996),(69,4474655417601174676),(71,979322498721404693058692),(72,515986545802140491084009092),(75,8177644760814215),(80,38401764895),(89,13766483845257),(90,8670227179314823),(91,421502755861439226683640033365),(96,55122571),(100,16452194219151),(102,31460252843),(103,14247785994379),(109,65389201),(111,359509389083567217708036),(112,1876493624525753364),(122,4474654455528499345),(123,1837609917972228496692228),(124,62484127),(136,17133872687239),(137,3085762254072306215953),(138,14321486996107),(139,41755271),(140,16592586236049),(141,1579117118097730503207967),(147,3500961729889246852),(148,28507736741),(153,14179607584911),(154,5174290599591316502),(165,8772542816397448),(168,4902630614198654984),(171,65363615),(173,59091616),(180,7367300252774537),(184,7226632553438344),(186,32405557920),(191,14534585141962771),(195,12252775786643),(211,3844258259836152977),(212,7507624615810182),(226,3843905730936127647),(227,6838365632402564),(228,49900723),(233,6020790444393520654),(236,19248976242696),(237,813100675710062962705),(239,251872878025808138563233800),(241,17143278689954),(248,16172475043465),(253,12665898739848),(258,17135753573000),(265,3844293032161653393),(267,11016496292491),(270,4367733418503521393),(273,19257708261896),(280,23025192283150),(281,1750392832935080982),(282,19662099985422),(283,19662099983374),(284,10066995192540174),(304,20075359784997),(314,17074703682728),(315,14595412521561),(316,10280715587439108),(317,10281334063778325),(318,27971127435),(319,44124813),(320,59855013),(321,30645766788),(322,199463),(326,10347922430381574),(327,10351222040580135),(328,10351220965264902),(329,10351222039006726),(330,10351222040579590),(335,7614279934628007),(336,15829952975015),(337,15828877659782),(338,15829951401606),(339,15829952974470),(341,61695643),(345,8174891275718697),(346,16588422853265),(357,2183160955518882316),(373,61164169),(380,2143575511525681603205),(381,21640823327),(383,25166254494254),(392,3898511532687969942),(393,26757124263),(394,16111287495859),(395,10492234943714826),(396,45700746),(397,61430955),(398,31452649098),(399,61429386),(400,97463),(416,2291836020965730766998),(419,61429389),(420,15903245291158),(421,32130567823),(428,46485157),(429,1792258147742279864452),(446,5316783586016496644),(447,32122949258),(450,62740111),(453,4261783715721736),(456,16586001699470),(459,1626381700530844226084),(465,32400841412),(476,22578233905),(477,32125832847),(479,28642218644),(480,13559252195461),(481,28641167508),(482,32400315019),(497,1995748863673328013446),(500,10770410850248210),(501,31596295307),(502,10774259140945426),(503,10774259678340626),(505,47802005),(506,63532211),(507,32528492178),(508,63530642),(509,164639),(515,1660426736301794324),(517,65380015),(520,219935),(522,17142617048226),(525,10911423485731878),(526,17144228180121),(531,48588439),(538,44062760),(539,3418732778241561),(540,7614282086575795),(543,13081444705446),(544,8248979206014114),(582,21586252686378),(583,4041639283470139961),(602,33483490466),(603,17144230548152),(608,529875341137724992933894),(614,59085472),(615,16995225774216),(617,11406618723912196),(618,11406619797654020),(622,28641142917),(623,28642218649),(624,28507738309),(625,14595962014340),(626,7507624617128593),(627,15696547383940),(628,28507736717),(633,19661164658193),(635,4329588187724014104),(636,14937676148402),(637,63270575),(638,15833181032070),(640,293118156176953107269561364),(642,15421656855129),(647,64610991),(651,16589230017681),(653,8671395412546198),(656,16039743163012),(657,1940408631521994677894),(661,23376455571988),(666,15970888681608),(669,21516594318),(676,7297136859622022),(678,16108059989642),(685,32400841417),(686,1588263248643524620),(687,1043901079115808383502),(688,3805764098757132),(701,11759150178276422),(702,11757088458443790),(703,11759150178276366),(704,11759150178274318),(705,11759150042745870),(707,14459195962511),(711,11759152459977801),(713,31998188233),(714,7473131847715392),(715,2217904611242115932302),(716,19661701529105),(740,2510795640828675764753),(743,14252498297486),(744,491939214894153164399112),(768,8741145934869076),(774,23376993233476),(775,11969020535539732),(776,23376993233428),(777,23376455567380),(779,2787442018080001892878),(780,29046966420),(781,1587452352362197524),(788,7642263195390348310),(790,8211798062871188),(817,15421656838700),(821,8742719503804561),(826,7588219999860067350),(830,59089041),(842,5173551314386062350),(843,24202299093072),(844,9857681042977288),(846,30252831392),(850,5640410269157969445),(851,17135753573012),(852,6836921314907270),(857,7011619336587609122),(863,119527),(887,14868144796308),(890,141381953524390904523374726148),(894,16042699105430),(895,1750391595587616281),(899,14871644696217),(900,23440864323592),(904,59087561),(905,63292049),(911,12674635349135400),(912,213845),(917,4367733621030212258),(931,17074703667368),(932,30251761809),(933,3242810910452756),(936,5660817893913029146),(943,435270817099997948942344),(944,7048438654769801),(951,16592989691590),(952,4367980327575576226),(954,7259957178154511),(987,8493685633802402),(997,24202298038801),(1005,4902736167317021198),(1010,6697699686034578),(1037,7009925527627107332),(1038,208749),(1039,1876493624525727752),(1040,201515),(1041,7732335187937758230),(1042,203559),(1043,7298155903778819076),(1044,19662509981206),(1045,3479087575113048270856),(1046,7471064484960277),(1047,221977),(1050,203529),(1051,207625),(1053,14664681468548),(1054,2995146728947225),(1057,199439),(1059,207631),(1064,217873),(1065,219921),(1066,221969),(1067,7588219999861902358),(1069,201493),(1070,204565),(1073,24744125599),(1074,997712443228690065420),(1075,8177645703238280),(1076,15240887951174664),(1077,7612490271502984),(1081,19731230257200),(1082,221983),(1084,201509),(1085,65389209),(1089,215881),(1091,181057),(1094,1750639123141246489),(1095,32400841414),(1098,2861373215666866762262),(1099,213805),(1100,211759),(1102,7659993914521963534),(1104,221999),(1105,8773574548860052),(1106,8531211577296034),(1107,213149463480175572058381320),(1108,199475),(1109,91813),(1110,203571),(1112,213813),(1113,215861),(1115,2226676565168082727572),(1117,215863),(1120,4040298423666905644),(1121,28238763659),(1122,211771),(1123,213819),(1126,208751),(1132,222017),(1133,219989),(1135,201541),(1136,203589),(1138,207685),(1139,208709),(1140,7786378383466204182),(1141,16589230019214),(1142,127678),(1143,17144230531737),(1144,104107),(1146,1016519721563463126084),(1147,213837),(1148,997784500822728020500),(1149,4434362221345914394),(1150,31319215759),(1153,217903),(1154,219983),(1158,61429403),(1160,5911824375046506504),(1162,7444104811786046486),(1163,7281835314229838882),(1164,199535),(1165,208745),(1166,215929),(1167,201581),(1171,181071),(1172,220001),(1173,22967089928777),(1175,7081983121665035268),(1176,7155734524663464994),(1177,20217631100425),(1180,4494115958587740834),(1182,32225123857),(1184,16516045365801),(1187,3026854114932902867473),(1188,24202299085329),(1189,8531072653024930),(1191,16512018833961),(1192,5174009330772516366),(1194,10841261302639124),(1195,127726),(1197,28494080651),(1198,6836922121267857),(1199,63282833),(1200,28231423642),(1201,8739488605966393),(1202,16516057688107),(1203,8740385994386577),(1204,3085761198471216114702),(1205,4494007651052111006),(1206,8670227165942407),(1278,17144228196409),(1279,17144223945273),(1300,22067281671182),(1301,8706235514586274),(1302,7612493358772872),(1303,3085761198471752987665),(1306,203557),(1381,2787442124458158742030),(1402,8777497744032337),(1458,16593392079502),(1462,16515260777009),(1467,8706511870202504),(1475,1681793290371839058478),(1534,14038138165892),(1541,1958386648694261035017),(1548,8777839727428766),(1562,12527377613369),(1565,7047336037483065),(1606,28494080647),(1612,8670227174593159),(1620,27567659077),(1687,33080835247),(1688,63274159),(1689,28325467697232),(1690,11548799724179985),(1691,164633),(1692,16588961319052),(1693,8777913827689634),(1694,33080827551),(1695,3898618394961851030),(1696,17005177570466),(1697,211791),(1698,25543126161),(1699,4041358904641479208),(1718,4330715180838440977),(1725,4434362221341717518),(1735,11757019470249489),(1743,2273100447006618365062),(1748,13237652943826485),(1755,8531072656442530),(1756,10068163423644689),(1757,8777842685210793),(1758,276136600307386213720409092),(1759,59853453),(1761,13041442836),(1762,3681981670456842253),(1788,6415521649816607),(1809,8424473149611054),(1818,12515685459999),(1862,520033226723543752651790),(1959,16518358590119),(2001,17137235739806),(2015,5911824443227778568),(2026,19662509981209),(2028,3176173414194881038),(2029,16588423123601),(2031,59093137),(2036,3320923572920151560),(2041,55937177),(2044,32123737738),(2045,8531073468564642),(2047,1750639124755791386),(2049,48053905),(2050,1921528833098731248142),(2055,91794),(2056,5064866169173584910),(2060,33341662885),(2061,4185614698131509797),(2062,729819512100458610202),(2065,19662509993503),(2066,27836909713),(2068,1750498319345136657),(2069,1749476389053805076),(2070,24202298040347),(2072,32405559968),(2082,32123737741),(2146,33471426201),(2178,14537822084567566),(2195,3212766661833941013),(2196,3211777651124750868),(2197,33476151444),(2236,4903897732499644936),(2237,2039292057778137096),(2247,11759152459979334),(2251,32405557913),(2253,15828877659791),(2254,7226704641729164),(2265,27971106444),(2266,8742247204226705),(2270,11758256689549838),(2272,520199608588819305872918),(2284,6485559570933905),(2285,8493822260621449),(2288,31328406153),(2295,6908254392179213),(2311,14521324611720),(2317,1921674146826020216337),(2322,20493313791503),(2327,31319214733),(2331,166665),(2343,16588950546577),(2346,4295602287617038392),(2347,242097246661044954162793476),(2348,59853461),(2349,215833),(2350,1750639675718790687),(2351,17066897764409),(2352,25543392918),(2353,47270111824),(2354,19662508932634),(2355,4476101559684493364),(2356,850138489193081104916),(2357,16588422861465),(2358,8706509853774489),(2359,2861373215942148647446),(2360,5588619768545176086),(2361,17074703682760),(2362,59088529),(2363,6597218146119605291),(2364,12814822677698603),(2365,13833995626641),(2366,147225),(2367,10103969626205192),(2368,33481125529),(2369,4902736167321215502),(2370,49888921),(2371,16589229743758),(2372,27836912270),(2373,59088585),(2374,3338620897056540684),(2375,3537342851779158052),(2376,7084724688596104),(2377,13353362459780),(2378,1903154714512917013007),(2379,7084723748284552),(2380,31596322458),(2381,32139748506),(2382,3716535675418321423),(2383,6836922120737924),(2384,22984404015689),(2385,15489719176334),(2386,65389216),(2387,16935246204054),(2388,105399300703017951442242114054),(2389,4264879594445385),(2390,63266463),(2391,217929),(2392,16998448837268),(2393,32399250065),(2394,63530651),(2395,24202299088921),(2396,558107830107088522849294),(2397,211743),(2398,147217),(2399,10351220562611727),(2400,65389264),(2401,47802021),(2402,20149715357199),(2403,8777500159688748),(2404,55150234),(2405,86181),(2406,1173121189871107610),(2407,12185801661065),(2408,10351428197436934),(2409,187173),(2410,51728549),(2411,44124804),(2412,25682073229),(2413,48587429),(2414,1804118820294498826),(2415,14246448278663),(2416,8495816745784462),(2417,8493686172769934),(2418,84612),(2419,84629),(2420,9857678894707208),(2421,201523),(2422,5047132827281795089),(2423,61165733),(2424,8777841879911574),(2425,28506688165),(2426,15695473642125),(2427,32405565645),(2428,59853444),(2429,33481142456),(2430,8670227170405511),(2431,8670227165945479),(2432,159513),(2433,9859946764315668),(2434,8460291593556135),(2435,5047133655674399752),(2436,17143550808771),(2437,11757088458445326),(2438,5047133655950176790),(2439,14661992661145),(2440,5588725115503012374),(2441,16383207119558),(2442,16593392081584),(2443,5047132831443332113),(2444,203625),(2445,520199608483262426000398),(2447,32400315537),(2448,217935),(2449,63292105),(2450,15694128832162),(2451,16524007542952),(2452,59064473),(2453,4434960975497281038),(2454,1755761603414925012533),(2455,211767),(2456,11969020535544393),(2457,577218187782886806535702),(2458,93363),(2459,47802002),(2460,7084724688596116),(2461,6414422138189364),(2462,7085755747341444),(2463,55153805),(2464,3500503712831706249),(2465,2183901134749724692),(2466,1002933952516037540646020),(2467,14458656470157),(2468,7084724688596113),(2469,1755653235342194531885),(2470,13149893378703),(2471,59091664),(2472,122073),(2473,8775229330510472),(2474,48054431),(2475,91797),(2476,2510795640828674187790),(2477,27566093964),(2478,28240091802),(2479,6697699689193129),(2480,7047339142091398),(2481,144145),(2482,9893142582298644),(2483,32401104579),(2484,14524547674772),(2485,4475182221109831816),(2486,9857679023157780),(2487,3320853476348549644),(2488,55939717),(2489,127551),(2490,17143551797292),(2491,13837221052569),(2492,558200063828146558086152),(2493,56988826),(2494,171793),(2495,33066151591),(2496,168721),(2497,4902736167321215500),(2498,171849),(2499,16593392050830),(2500,32400817809),(2501,93855),(2502,11757088457373198),(2503,4261370867760654),(2504,32405560992),(2505,7614483135015056),(2506,11968745252885012),(2507,171807),(2508,4439156313265622678),(2509,24607806105),(2510,28321164849200),(2511,6038488733444246596),(2512,15417749821470),(2513,729819512100322819610),(2514,9857679029449236),(2515,19261466620424),(2516,8454707697965080),(2517,19662099985433),(2518,11759150178277958),(2519,16386702279842),(2520,64611023),(2521,5588619561984085017),(2522,4439754863674731657),(2523,33349544101),(2524,8670227180917398),(2525,6836920374336134),(2526,4261370867766303),(2527,14658763825797),(2528,4367733418490417319),(2529,3242810917794326),(2530,1921781879102393572905),(2531,23377664322068),(2532,16593527866530),(2533,14321486225041),(2534,520199608483264574796822),(2535,159519),(2536,5912916810046411332),(2537,1750639122732821512),(2538,93759),(2539,31461054611),(2540,7614145052117001),(2541,30252810385),(2542,5984586550283639364),(2543,27971656353),(2544,11757088459230222),(2545,14109008013457),(2546,21516592782),(2548,126063),(2549,4434362221878586382),(2550,8671258779161238),(2551,46484105),(2552,101029),(2553,8494098890186914),(2554,1015689508846934176782),(2555,4992312894565125124),(2556,14936870577318),(2557,25547325073),(2558,276136600307031751799606276),(2559,4331880540924370074),(2560,8322989976095),(2561,23932512403),(2562,960764735757185739289),(2563,11759150178277902),(2564,185097),(2565,960891118572424955912),(2566,3085761198471216116241),(2567,7047339814490758),(2568,14458508352132),(2569,4367592540483716258),(2570,28506688132),(2571,122039),(2572,54357679),(2573,271296174662301883736263684),(2574,6202626019698701),(2575,4348554215717937804),(2576,65132244),(2577,14321487258247),(2578,15969947823752),(2579,1588263248643527180),(2580,185125),(2581,8176335728233608),(2582,7259957204163206),(2583,1356409126571194286091281),(2584,4042733369883138100),(2585,4331351606977702032),(2586,8707131952430242),(2587,16592046488738),(2588,16592586248880),(2589,16524806555310),(2590,29046950533),(2591,51726989),(2592,16590033222818),(2595,3212344173953309225),(2596,53839500),(2597,6274935719748653),(2598,6274522591290413),(2599,8741141899952179),(2600,64841362),(2601,5639676067858964),(2602,62741675),(2603,7893269435406891),(2604,62760107),(2605,62743211),(2606,17058550801964),(2607,24470382124),(2608,6486178571250197),(2609,5857215541300956164),(2610,185127),(2611,5318195439232651304),(2612,529875341137309178285574),(2613,1885176693696095095336),(2614,55323175504),(2615,10351839440555526),(2616,3500680253165605508),(2617,4758337232224129540),(2618,10351222039006729),(2619,4475044376026887306),(2620,16035036089990),(2621,12530342776457),(2622,15828877659785),(2623,3377775690813640562191),(2624,3717098077903404559),(2625,12530342776463),(2626,16448428265639),(2627,31320526473),(2628,3826100226458157086),(2629,16036109831814),(2630,19662107328025),(2631,8211108992733351),(2632,7261129869180047),(2633,32400836241),(2634,45700749),(2635,8742233084035642),(2636,11770662554756),(2637,30115951217),(2638,3176523256575057453),(2639,26213122078),(2640,14320680120977),(2641,55153823),(2642,99999),(2643,54631107),(2644,32400841411),(2645,29042241177),(2646,6486026620261925),(2647,6486041923967525),(2648,7894724098670103),(2649,32400311953),(2650,33471427222),(2651,8739563109429905),(2652,7436571499900050),(2653,15421668110873),(2654,33471410838),(2655,11758256690336270),(2656,59085457),(2657,115353),(2658,30254925972),(2659,1750391594776540185),(2660,64577183),(2661,30244946079),(2662,7613658501032071),(2663,7612422760247953),(2664,1996074744839822970500),(2665,16929735394966),(2666,3176314563976243212),(2667,12252776573075),(2668,8668024525905558),(2669,33074284182),(2670,22994556036),(2671,93871),(2673,10103422970268686),(2674,739295614441812929553),(2675,4902735617424890888),(2676,5316572067735800836),(2677,8456226908430872),(2678,5660817893910927898),(2679,10066997341336593),(2680,7048441742037636),(2681,8739561494882449),(2682,8458418553920064),(2683,7085412153373329),(2684,11968745252874777),(2685,19661701529113),(2686,19318509944345),(2687,11759150042721806),(2688,14041762306692),(2689,55137946),(2690,62487735),(2691,6486178581764149),(2692,10068163423646225),(2693,6484939480553497),(2694,5921439236297348),(2695,3175467729577859601),(2696,6202085401188881),(2697,63530645),(2698,6132957785692809),(2699,2217651881690699473551),(2700,17074703667395),(2701,3898511325723962502),(2702,7893269438823967),(2703,4312736524929407112),(2704,8247601861334669),(2705,16455417027755),(2706,1043666891110413513750),(2707,1016014860795746200593),(2708,8459665843192369),(2709,63292111),(2710,738988346639628114956),(2711,62484143),(2712,14501465305652232),(2713,12523201917465),(2714,122067),(2715,1425851497592925201),(2716,4902735617424890892),(2719,14664268853905),(2720,6450375198845073),(2721,13837221048980),(2722,33080831134),(2723,7612422758410376),(2724,2959578277860369932),(2725,4041674533194718248),(2726,23380884757060),(2727,174895),(2728,23380884757065),(2729,4329866903317935135),(2730,3718013432088535576),(2731,8454153643778607),(2732,7508386035872921),(2733,8212555196864649),(2734,1117615574777223197204),(2735,53055130),(2736,3847734401377440904212),(2737,355884453384168812477543109646),(2738,1587239527471389704),(2739,3320853476362448941),(2740,1043666750166766728214),(2741,4348800025286222476),(2743,14321487011473),(2744,4331348499397632557),(2745,59079840),(2746,32400301713),(2747,19662508932622),(2748,11565304939065),(2749,44124821),(2750,4347956082603790468),(2751,7224912419036296),(2752,6203451058178573),(2753,33349030600),(2754,16995225767957),(2755,10281334062729737),(2756,11565304938553),(2757,93807),(2758,8458418553918016),(2759,14113703256128),(2761,3718010745712316480),(2765,4263160526942742),(2766,4263160526945817),(2767,1002988551232108444794393)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34258,get4 s34258 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34258 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x942825d9d2c3f229781650cdc2fa0cd644b05ea44a087908e44966e336d84f191bc81a91b662f15684f13a4c8ae9d249af1298e9112dc4b69944343329a62d048cbc29b8877e26b84fa0d081220d46bdb1268a75af5c41e12469c7384a7297ffc216250846a7ffa9c50d3ea7e12a84260d36bd30649011af3c84699b6bcb374a5e9af1ca8e2cd6bc396a85063738a6d063c18e18e457f73fa71e772457715d857d6a3da8e1cf87566c2646f1429152a3a8d5a1f6400336c8a16000a46e2696bbf3238c9a73c6bbba5e9529aeddc726f9abb31449a9daebc18e18c459706c8595aeac41e18c842e31b92c1ae9c4160dc894a11c6ba312c82b5109c4aa10948833e68881ae7cdae37b8a1a3cd8e35ae6cdb249989a646f91099cfcdc243c91be9cf84f1ae2c0ba056801e098570f5c39bfdae1cc423128a25adfd2d66c46b2b0fd84060d18c6e0e0ab29881cb3a11960d322785121eea3bd1a2c5121b245933bb92ad01cc0b61a2852101bc06e01ca07601ea0d101cc06a01ca20515fe27289e85928a2448b107848915deb7e15f85768c16b7f8b885868b46b5f1a49b3dab6d86a92f692f3b88f659fbe7ee0cc545f6a1a57651766b32e1a6b13edcb823ed52a32d7ab7a4a895e349095e1941c49e9305e333758502024a09e026a1e61ffa2d2375a5068ab8176028a2da0229fce015855217485a278ca2e28a6906246e8a1636c80b29d3c10e9cfc32626a6507026a1e60be84ce028a2da024a09e0229fce015801e140855217485a28b8a29a2858db237b80b27a18522816c67a18c5e8725f910a44491be497906e26981aa0425e37008801e18f8d8e1fc5e33028a2da25f808a7f3809a879805613387fe0bea2d240d85a202ca299708c05a36b8ab26b6ca16269563f09caa767788b867864bb39d3845513bdb0e6bfa65234f82b63a484ee3178d426c19afa4048b3a2ec8e1e2658ec66c09256276a73d585cec695556073ee91dd4b5d02e0014c2f105893611a49bf00887f10f2c3863f09c2105bc2721168c2eae683ca2d78b822e2816e47689be78c9cea4b588f6940895a39e826671287ae6b6874a07d88c286f52d72e28b5e585961a4ab91da11692d526fcfba78d8386aa243d7226897905bc45a75b9dda78289be39baada3218d0e0f5921605b9e350f5e576050a50274843cb30b83ca58f83d693190323e4960a581896a79a43d70f5963e0f28c2eae6845a490a5760508b32414835aa5e90324769e367a1895a7125e874ab91da259953e0f15e37a5e8fbaaa2896a708c8f6a69563f0f583ca30b9c22490a4c658f5c2395d81422cc9d2270883db25691d90f5c3ca55b957275b8c2e40c896a76d43cb07e8c2e3ee83ca9c69242578a7d24a843cb9b98c2d05bc3da0f583ca05b563f3e49e01578c46e11a8c428164bb76a1a5762ed54571dba5054a8d0e24a8a64230e8b01089c1fa95d9a869c6892a4078ec60894c2f09c85f6ae6a92e5158b3a2d78b82ad796225879e3626f844e79b9bba2b79a723218d0e2a1899226c9a82306901228792163b1ab8a713913230b545717d95e2588961e58fa4c679b8c063e69456ae3563fa4b85f6490a5760508b327529c4e27dab8d578e92e105ab9a17d81faae7a71a11a924243881ee931a642ae1903257889be58e963e7a18bbe1138ade69c8a7a2a189b22bf9a829f455e3adf95e25799e4a3018f9a515e79210d90125158d09ae7c5f624a894a24d864274b692fae685f675f9dba2d781faa4ba71a490a4c677189be765929207b8ce211a692f24a89427059a62a4b6b9b09c8d2611684b9ae5c1f630b678f321a78da22cc86a22672b322a7293b0c2a63b0699b333a999066ceae0664a033298a01a17cb56a176817322a8153afcb3e3af5e332e28b8278c41ef32581edadfde3e78d8b5e93141ef2e081faadf41e307881edae4d79640c97c5ae3de0e40c9e79ae2c1fa07d9c4da36cb5eadea8d9ae1de1626f9de9118c1fa1188afdae0d01624a81fa2d7a6563108c3a9f58cf698d6b7f2768d29adecb5e9c66b772ef8addadcc2169956b6f0c99b854b4cb5e07e8c964a489da4908d2a6a192d1adacef24ab6b6739c90016b5cfbe40056d75b580f66b56b63373a4b1ad7de7a2e297adad6cc1230387edad5cefa3c08829ad4dcee0859bedaccc216acc413704da5c9ac9e5121bc8b25ac6eb26ac69de5ac9cb7eac948b703c88b60f0671b6a1a57607e846e11a8c4a9c66b4f0d7846dad2c74a5d66a67a999872229988dab7cbaaab76a7307daa71ad1cccea55422b2ea8229ad0c14254e4e4b3968e49a80c092a806b33250846d742c94e7424e4b3928da5964cc0a9646b2f1d88299acae5263426b232d79dd9ab6eada5e26a77a9d977e2e29de5ab6cb5e7806abf2b88ae62a08bf1a9ecd763668f9da9dcb822df9791a70cbbe2b5688b3438c19a21ca82aaf8b359f3c77a1d89b4998eca822e68add971ce7629865c32a0a5c1852ca829715b8346f926d2edc1fa089c2263128b01) (ReplayFast.packedGroup 6 0x42991ad1adcc62357411b33481c607386b6046a682354837a45146b71ad84058fbc1d210792ba11561fb758a1f340b9d2985bd02e75860172a0a51227a8ada0a98a657eeccca29c5adb36c9ad978cc49629d4e33148a8ca38c5c079068a168055023258902133ad0e299090de34889da0858cea2c14743054a5211a2c7421a2430f0fe80820148c120c387ea0458fc631f86964045bf70e0a5bd6fcda822875b7b24f89367455b0b00d80420985b070d2a7256c0d9a226599ad6bfc3fa17683fd6bec37e37785da0fe4e8f3a385de6bcc5e20fd408703080856bbeaae6fa570fad2970d5b6c34607384551d7d6da001875e6b2876a5b4475f1d6875e5e459bf258a50965ecaca342597782782767f357bb5ee997a66f893265d597b24b893a65e594324daaa563bd1ce41c8105609ca1696e581710793c24efa5254b6c3824b657bb24d9bf15edea4234257b3196a3415e8ca3a5b7c0c627e503f701997e2529bf52c3c3860df896511fc47e2c342eb6c2903e60984ae0ba503f40f9b09416c966476503f0ba849e650835e12c96de0019aee2319af224d9052437a57692d919e0d0897a6be877a9919b0d13bc0f61c542eb0ba9b0e34f8cc26c4902a00142eb81897a213b82ea6be82b66c19afe34fa7223179b02585901113bdafe99498266c3a54a6c484ee5b78b7a0ad899a6c19afa38780f6416903d5e8e54a6c4579fa2a901113ad2563258d1213a4e833a18e823f0a5e15e6c0f2324a4fea46578b172a5dd5dbcb6e265a8155d4c9da2d581fa98d573f046814a0f79b3d5c5ccd223e9b755becf524ab56d711ea9215afdb8238e4623170850114fc53e2188621474c9da32aa6f24748fe24178341454c41e12791515a3c3862215327276a79914ecfc20e18cd2477888e221a01e9ab853a008815e100531f00ca01d4c6c2f65e2524f45da4e113ad24e34b42f70bd97b24c9931e40b90325ee896a5ed42f713a97ba4c696be5db8936a61968e0d782f65e784164c9931e25a92ae5ed93225c5aa4aad597a14c8c3c64ab44eb4c696be5db8936a61968ea4690e299082f65e7902a5eda646a9584ea5e697a234f9256317a7d14c6c49e10782f6454cd3e3158c5e318abd229d50ef03685453ffccc2357c49e34f43e31028d4e23d83863ee91da4aba5022568f863e3a6ae37d8da622285be0f84b8f0e5a505242c38204aa5210bdd3264c782f65ee896a5be8d5e5c5976e1818b8ea2a978a1cc82f65ee97b61ea90325eca5829528b9612797a209996be085a1ad0bdd78a35797162e382f65d48ffe9c596be5c5978a5be87323b1976e18184162428eee1f697a13ffc9325db4f1f64682610bdc90a5be978a2e38d5e5cf97161cc88b224e8ec64c693223bb976e5e886061ee891a4649196459917648192aa202a6221b182f601d83620dd820a9fb4d5f5e28b8e4c9931e35783c65ee4d5f2e38ef240a97b5316c49ea654b8f2e3aa5e5d492ae40697ba25896be5dba8025cf4b8f2e38baf404901a31a8fd2a5189652e3d78a2e392ae40497ba317a5ee40b97b12e3d76e2a097a25c597b63b28a8a2a1863a5ed978a5c5874e5be87aa181a3ed242d7b640a978913ad78a40a97b640b97b25be976e13a979e97b8c5ea95901228790165e88ec65c5892a1cc860612796be10587db085a7e913ad76e991979a12784ae5af968e24d8ca60d7973ea4688c643790e295da4b6990919e0f0897a13a872a1cc97161f697baa0089f65d447db9608e722eb8f6695097a11b3c89a966450725f9b7913ac4ea5b580fe03c979913ad81663b433737289cd0a3caa628489a5035ebf6afe828e03584ea3fd83363808912240838637185063a244eb8a78ff613a8902211aa09141ccce3168c7d0cddf0a212ab59035ebf6afe828e9778336876a1de87da6fe03544f73c787d9035d1fa85b9ed23808506a438542a4580d67ee867a1b386e602a8ffe878a1fa1a0865687c82862bca4490cdebf6afe828e13d83351aae17e89f86aa89b47db2bc8b8d1a0cf5e28d8e8d141cc6221880d513dcdc63808ff63a08f5613da91e40744f71b79a5d0cde2aa0a3abf6afea5de89a88021ed8ff6371890224488120e883862248336afc84f68a5866a96ca0950cdc80201d82fa43b90fa45490ba1f683363dd8c163e744eb37d84e90a3ebfaafda29a2428506212828e8b345073808dce152801a141428f3738d5e3808ff63a29f06218868228d828e297a769357de32141428f7f3a2de8b68506024a09e0bb828e2aa8ae65cd490b3fd8909035c62615280d631f490b879a27201da29a3809f06afeabf62428812218884a1a0a2ce8b688020be8dc23718e8a3a089fe28d8f128b7a2e62a989a646e91ca454928a1f68d5e3ae490b380854a242a99a3718e89b00ca122a9abff26991ca4a28eb913acf5613a6bfbafd8ff23f48901afdc5de16ea299962e58a13c6bf319584f5afbdde22d59e05afac02e007815daf9c02e0078155af8c85e3fc85e62406bdfa8680ba)) (q (ReplayFast.packedGroup 6 0xd1824e6f9874a0d29cf22fe824a7398d1e077a50a24a896a6cb9d02a2babbe3ea890a73089da2d5945647f9202483918e42b91421af8919242e986027951a125837e29d916e0cf8346544824e6cba8ae10792ba114abae9aa896a5d0834a0928cce542802e02e890a034890239d8a722ef9cd6a3b81b27aa550ba61809e54684960df8a7645b833e0d195120939b2ea2b92ba114abae5d0824a0988a461e29eaa06c9cd5515cb026ac8af9501ca7a2eb482f20c882e42b49eb333815204b8a6e3198a45027d16e0d2809e5429506729903240b9cf625a9cf9027c37e3218d0e0279a6a40c902e515abba3b195960dfabba66f84969aa916e0c48a76077a50a24a822e10b92ba27a94aa54794e658194061cf8512308aa9e1b25a6b45b94f253d92ba5cb54570df903240babba51595974bd974625a9749515d16e0df849608b842e4ab89e9027c09e2d7916e0c49b85027c24a45b950253f92ba5ce9ca20278b8a73a902e25a9ced027c24a54084960df8a7645b833e0d194fe0939be24ae973a9429ca21d2834a738809e72e81de24aa4c649691b242aa9ce038a5222258979027d16e0d2833e0d1824a125837e29d81de027950253f9ce209392ba6f8973a2e09ca2931902e4969cee42a8cd2a7394560389a9a165c8fa101409f2d389fe027903240b849645ba6aaa5299be0d28312092a9860df8a76aeb859608b842e4ae89ea36284d652a94e653a951e50e8cd23ee960627e86065018c7e1449f21165ebae6c2959625a8595565cbf26bb92ca1eaa3e1165db8673e409fa528b4e32589fe45b834a0c484960df8a7607794f272992ba343972e5659cb200184521659c9e0278c222b8921629ea209565d16ea5294f24ae972e66f9bda12589fe092a9860df8a763348fba4ab896a1a59cae2fc8c7e1d487aa7d5516fa61959672a9bf672c8c9a0929ca2125837e29d81de942892a1079c7e9aa99be0459c6e6f69c9a74a91fe480920e46391424099cae1158006181891a45b9d125cb516f44189da3ea8d1e53d94f269a9a9645b9ca62fe873642b86bf20b86bd74acb4e276a37a2c09ab329e8ec62eb559766f9ab2565902e6fd837e1259cca9aa8115565c49610784566ac9bf609284960df8a76077a50a74a82722e0a85a02e83fa2678cba565902e73e559724aa4c640b92424049bee6cd9c9644c8ec61d2959574adab26fd9d1240b9749744c496107837e29da7c60a99c07267a41eaf45ab3092a986125841e54695129aa84566ac97429f1822e9dd9bffa6ba7ae36387e96acc496107a9866fd9d020dfa6aa0459cc271c88b229d845605f9be60929ce609c874a2d59bfe6aca85a00680ba907841e1159c0665e8be5701c41e1159cc27239be60769b2e18c8d0a1818ace8f89c06177a4216acc24a09c84960df8a761079ab20fd5bff0459cc27408902a419a9eaeda6d2958a3c638aa3ae1a0a3c96fdd9be0df849633483fa0928a761079ab293d99d16acc0ba54ae85a11549eb54a9526354424b125a6aa27a9ab233384960df8a76a52824a6fd94f23549bfd27adab233384960df8a76a52824a6fda98627a9512354a6aa6ffc3fa045813e3ee8052304a77127adab227a8cce125837e29da94a0929bf6942841e6ff8d5237783fa04f8052304a9ae31f884671dcf821fa5bff6ac8cce125837e29d825635e8d8a3658d9e52aa6aa5399bfe71d9d1223e902e9335d1353984d624094063ee85127bfa77171dc4d633384068a8815214494056ffccce22588aa10181525015ab3a52a9866ac951253c902e5498fba40ca7625475ab3125837e29d824a6fd8d52674830f125a6aa0df8a760929bf6354841e115830e3158c5e9aeabd1674c4960df8a761078cd245183fa23e99433b08455628d2166a1925560cce7a7ee475b1d6a7055c3d55295eaa71554c942a7746271898fba7589d2a5c3a986554570f1898c5e5c399d2357862674a8fba5549d615d6c97a1fd9fa95c3dd2a628970e5d686263ee9d622389d126509faa95d919e9f389795c3c626317970e7ef9d595c3c6263eea1f9554d02e756554f03d834225d829d189dd2a74e9d5a85b98326749d2a553955275484960df9e3271d86266ff9ab223e91464ae83460cf824e5c35bff1cf876e6ff823a5d65c770df9e3294286ea1e8a50a0df9e321ba8cd2125954e5549afe4ae87a9189dd523349832674837e78c84961079d2a55395527c18c7e0348a46115862623e83fd189dc766ac88c28b48ff6189a2e28a6856213fa271291c37e78c841e2915d5374a9d3a75698a260c99d271d88c63e49d52405a99224a9bfe87c897a1cc9b4987cd8a271d83264688e429e3583374e9d5a87c9d62116954e554983193fc8c6912c32630d5d3b74a9c76a6198a274e99d2405892a9129d3a405901255395523e68f8a4a58965912d07a7545d3b74a9c76a6198a2231849e95289064548c5a34f8e22350a7b63189d3a2e5975a29d80f6ae29fd5906cea62a6579b0d788da5e650a7) (ReplayFast.packedGroup 6 0x1e7867a1ec8f1275689fe06281da1108452ac984f6162a296860855e8b0a74a161462302f83de055458b1baabdd13dc5da02084d6030a59e0f783f2a8d884a219a9aea6d8051062c9fe8ab85da0af879e19e87b23c49d5a00b818a05fabe6475a1820f783e60fc8586744855e8a5aa361a4886631f97a213d45873d58a3e0358c7e1438583af8872513dc67a3c48e1613da296157c56237b80b6a3444f71b98f61138c082059abe627f8a520769c222a789a50ccc4e26fd8662195a2ae19aa09a0189fca756833274e807620184f61579c228af82be0208dbe060a8223cf8ad6110898e2a1858213ca62e161a2968b084d6a4380c29678e023718052a6b87e236945832a990fe44091ca40e89a63ae8a0e3a6a2c28b285e23d587b1157c2be020a8222b3a67d13dc2be0209d5a0cec442060997a0764333195866a114a099018c65619aa09a0188d465af40df16da609018c662195a2ae13880de708806219aa09a36f833217785821ec833a0b28a128af433b0188dbe1ec87a209c82aa0b2833a860a2be157828e2a9a29647086e648484f68b245833c48f563d7a2ca8af8e9ab00433b09c82aa0b2a1828af80aea31828d0ccdd123cc9d1213880de7088a16162806236f83322a789a6472928a49d8e363558eb90ccdd120cc84e20379c22285858a038865619aa09a198a2ae36f833a0b2a2be29a8aa678a879a6b4433b1389c22285858a01880e21149d3a0ce85ae8a58dee02c9ce238d433b24487b21e7899e287433313880de7088a161628062195866a82686628ab9d5a3f68ffa3fb8f3238f926e43cab0e1149d3a738880202ca2b28a5884e16b884a9cc40df195866a82686628ab8dbe756833203783a2110845274e83aa8ad8dd20cd9d123cc833a9a38fda7448062af289fe38f862249d82720aa906e04280ae860433b241891220485ae8a58dee02ca5a24459236ae78e368af89fe2b4a5e90cdc5de3fd89110ccc4520ce40df195866a82696be195866a826809601886628ab8dbe75683362008d468ac8442037818234280ae2b3a1820aa81d9037c84e137809626180e211081823428aceaf289d207689fe30582aa043906642d83320bca66e9dda67a21280dd0cdc096018833613c433b1628582157a2c2035a2b50cdd0fa43f90ba41b9d6227f833a30583362719d122b48cb5351c4e26fd83aa20185820c480e20fd97feac390fe41b91ca43e90ba01d865619aa09a198a2ae36f9d5a754a2c237185b68a580b204381023519c220a3a2be3d798863ad987a2b2a67d351c9feaf280962738ad230a8d468af8b826205d5301d9d6227f8a162869d528af8ad2af25d6304380120cb5c23754a2816fde27a195a2b56a6e5969738dd69729b7e1548056028808a7589a6e6fd978a16785c2708a2c687da31a6a6a326a85a2aa132817625f8dee02c810e418850a40da8ea0be8812961a2f9708c65a878a2ba8b0a2b68a58a1670883aa02c9eff47390720435d63154a07269aa0b682a9f965e2859e1708dba82ca0968298a1637b80b20ea810e419907274ad1be48d89a63ad8e35188c62274a8f922745d5b7c086567c45d538c686568ae5d3ba29a1e174ae09a195a0b5744e2c2195a325738d26e49da73e41b810d6ddc5da0f989115afc45287846231889b7619496bd188c6226a5a7de6fddfe21969fc96dde26e196a28d6acea2695a8455188c6226ac865a6bbc6528a35ab3188a26e5afc66a8b14cb7286a2bd188d6be6ac8cb66a5a5ce1968fda094805a038a31a37586225e2a596a85a3266a685521678db28aa8dee02c8e3aa04810d5afccb66ac8fda6a582528aea2c636e978a965855216796bd6acda9632d9ab15afe2c68b0a2ba8a59c222858dee5af5ab3038a5ce375a03297286225e280a20fd9aee6ac865aa85a30a87da2fa1ff98896acc0e20fda2c6878a2b68aea2b20ea8ab21ff987932dc0e26a58dd632d9ab2188978a6bbdaee196a2c23f8a2b56bbe3263f8a30932dcdd632da87a97c5ab3375a5ce6a5a5ca1888502a1e83f6455859e3178c62222a4be8ad865a8c25a9b8c98a168c65a9769b9a6a6a69ab27c4a2c61919a968a35ab3198864e89b9f026a55a9b69b9a6a8aba2e67c1865689c9a97024a82169bda6e199865a8ab5a6f8b1864a8b95a6b827a0b6193a099628c14605a57171d88979565c22e9dd550b0ec945769b897945bc9362ebc41693f4a473328fc223c9b75242e81e0568082115482f628a7291dde53e31f46bf2e1a2f207d9096427a576441ab8611b4697993a501165c19aa2a8bad093c93622c90e6050416b3348595027e986027816a72a424b2768b562c0416ba61809e125a6aa71c916e1f9951a54492ba5d0837e29d833e0d1824e6f9874a0d29cf209286be73f902a7408cd23ee92ae1dd86965c587aeaed9f2605a8a451a5dce65d09cfe2d88bfa34781de7308bf21a589da3228c7e5159f2a7db882e48046bfa61809e125a6aa71c916e723951a54492ba5d0837e29d833e))) (q (q (ReplayFast.packedGroup 6 0x196864e0188012020807e02a80be82783328b840bf170978a13fa0b102ac06636e8e9e89ca0928a285de0f3a2862a9828e472928a02a87b20aaa17e0bf83a20cd40ab3c48eb901fc0820048582196864e01880aa89ca0926fda28a01fa1da0ea80be89a85b647ea17e0bfa2860f3cf5e0b287b10bfc0ae0198dba284828e0a198ed02fe1da0ea865a824864e89c806636e897e02c856e02fa2862849efe0a340bf8769ef63d782ca02fa2763df89be0ce40bf15b82fa1ff84ca02c881a1ea867a146910a975925e18487d101fc06202a8582196807d02ac012160865a02a84f282c40ab160865a0cc978a69a40830048582196864e02080aa7f39f969179fdd02ac5d69f7a2e1020c062160864e196801213d8dba3a7a2728249fc28a282be02085e202a8a5e02f858aa868452377aa2902fc062004a28a1608e9e36e864e89c865a82480aa296a2862a989fe17880820af897e132a17e05e82fe02f81560f383860dea1daa43807a89a89a602d91ba40d82fa99ba2750bfc062004a28a160864e89c865a82485e20bf82be1ec42ff00480628a285823a78dba193a272196a09202a8a5e7bd8a3e31f8dfa85f8a5a8a185e202082be3c48f568a48af21ab8452876a5620bf807a89a84e237c91ba48c8ed502ac5e202082be7bd897e13281660578ec200c80aa030838285f845289a914605e86a2876a5623a3807a1a08f123d5a2868a48af237c8ed64a6904a005926214a82fa3dd88121fba27513dc51e7bda2728249fc28a285da02082be188a74a1ec879e1628522059815e03084f64b6452339b9b76161451f14784fe96b808a7e5451f17085ce7f3407f114a091004c062160865a6a6a0920048a167f08082283864e89c807e8a19ef60ce407f0af82ca7f64013160865a1938062004807e89c84fe82742ff0af80c2967854a057838699c407f6a6807d033c572213407f0048e1626485821968062824807e89a82f285f851e03382fe1ab86aa8a4a90a1e788560af82ca6fd9fc28a18a6a166a8d50bfc0ce38589921e782be0b2a28629a8aa670d40cf0338dba3a7867a1b786e68a48f160bf8aa68a182ca114a29237885b2171852249a45c77f0a2923788e2e38d8fda166a27a244899e40745b37bd8082a08452348c8ed10bfcdba0bf89a5147c062160865a824807e89a8dba2a7851e19e86e68a482fe03389a50bfce9e0bf91b9147ca9e1608062004865a8248dba3a781d211487a68768f1201eabfd0bfd23217f42f30aa86e21e7407f160865a3a7864e132806237b852201f9fc215c851e213a57e18286a61a782fd01fc52237b8062160865a824801238582be1e7858a85f867a0209ef636e8e9e114a1da01f8a9ea08407f02d817a143897e13285062698f7646e850a40da57e14a82f20be807e20487ed162c0820af817e3b086f21628b2607645230188582196a092033c07a2944013160865a0188012019807a2a180ce19685c61f340cf19389c67f34013160865a1938062214801237b858219685b201885821938e9e19680120338dee14880ae378855236ea09289aa29216b86e66fd89820a3a2863d689d30b287a9260d1ce41c810e0ea8a51033cde237b8dba2148522260a09285fa26a8a482aa03386e2a168b168a18f36b00498337b85b1004c582196864e0188012214e27213ca09d004c852004858219685b20188852004855236e85821968e9e824a17e89a82aa03385ae1b89bf6a16898226991ca49d8fe238e49832baa17e36e8aa63ada28638d8b1649aa29248c8ecd214c5521478dba25f858219684ca018817a95f885249a926e49d91be41b89aa2698a9e260852202b810e40d831a274859e2a1e092294c45287649d3825845287749831548582193806289ca29a6a585a609ca8e67f348531548dba3cc8e3516cc59e13ca095148c5227f1859e7f0452316c85c689a451f36e910a74a9115004c552260884e36e8582196864e01887ce27185c617688528249bf62a789a611491ba47191ca876850a42e9276148851e38e801222f88a60cb49c7062a271260c55236e85821968e9e19384ca018860a1a886a61a782fe1f38f3238d926e46f89a62a78aa62149a9682782c28b74853171a09285f80820af97f91f3dfc213c9f950bfcdba25f80b2214926a49b92761428d6640d91be41ba8ea2ff828e6b689aa043810a0d887ce3eb8eb62a88c920c6829a42590a26a182fe2bf8ce62608c51214c0b236e897e38e8e36ae78eb66b6850646e91ce3e9850a40d9072a3a810e04283621f388be0a6883e45d909d213cdee285806636eab9a4998eb6a3347270bea46d160c0626a6a26d157c0b237b857214944f3024a5c90cccdce6df418b022a5c901dc08a96b4063756866236f865619aa2ae82680627f280820af833217687b21e78f1219e8622062815e0598ec202a80c603083e60fc8c7e8a59d3a01d84f6744856237b852238c910a3f690f213c880224088528ac44f73d58581062c0828ab82be1768622) (ReplayFast.packedGroup 6 0xa6d892a25790120bd996a4e7a7910bde69e2c489d62ce835e0bd8bba9918bd66e99bb6a9b97010bdce063b189fa00da7926d99b9a8e09bb505ec00624a817a6f0895e404a6469d89b5e6588ec66e49bae105835e4c997522ce8cfa0bd417b001892a05e8b3a0f3832641e895e404996a3b18eee9918bc6657995620b99590f3c92a6cc895e404a6469d89b1a6518ec66c89b2a105835e4c9417b001892a3508d3632f83ce6cc9b2225790129d89b1a6518ec66ca84160d7975205e43cf24a832641e867a2579012655996a3bb995e12c969e09981fe2d5844a85e43370019b3661383366f18c922579b6a45b996d0cde69e95389d62ce895e4049b6a65b8b1210591f66ee42f300180da24a82f223ba716a0b830e52794a66cd9bce6139b6a65b9032327916e6f4a7926f1430f40a902e6f29b2e611948e52199669e4907a6ef42f30368006020867a24a889624182f240b949e52989660cd830e6f19bba0f397061d283772d7836b25e910e93142f30368906001808224a9bce523948640a9bca0bc9b620cd9bbe6f39b2e32389060df9b46521948e0019e320c3841e12583766e583ce6ec81de520948a19e855222596fe0da83e604995290ddc4960df8e76045831227a92aa264916a46d8c250dacd1e3238bfa1ee8faa2768b5611790123b18b0247f9202458918e48e90ae4aa880a2469b520da83760ca861a386a4ad117cc6a2678d0a0c48a7a4aa8afa48291690f3c496107837e78c81464aea3ee701433732e841e12589ca6c142f319e8965036c8fa23c808203682f24d29346001984640c896a61240db225808223c88fa03682f319ea54a1278965036c0da001892a0bc90326d1817e0d892ae3b183366ec8f923319bbe6d887ba4aa915e45aa65e4629a8646da4e220d891a3088c461a88cda2c143374ab9486523ab550bcc2f2511944225a9b490bfc32620b42f30d882fe6f28f920bc9bc10bfc362087828e0bccd0e9e1428f3e4a6e9087d48e963421b3448d2d036c00650f943a6c583620369b2e40c896a6cc40db4ab8fba50e943e952a58225a9b32036ab566ca40db036817b12c96e1036cb3a07f80da6c98bba6c883429b1a6b1036c1fe29fa7d61279945020c08223c88fa0368d260ba821a087817a4d1934a4c8421f50f943a4c8421b51194424c8417b001892a08689624ab8ef2087817a105916e1b38f926f081b61de82f5086c36230f8962086a4e245f8822050821f4e793a24c8421b4ab817b513944a0f140db020800623e88f224a8896036817a6cb9b46611836205f89626599b62105a91a30d90de30f924d05fc3263e49bbd05ec00640c92ae3bc984a6d99b320188c9e45b8f926f040db50d94320ba903225a9b0d020c082adf82e9020c082036800640a902e25689626f29b2e6d199666d887923bca71e9de81de3d9860216e871d041db46659a8026d840db6cd8006035dbce40c895a2589bd26d3996e6da8a1e0dc80bf3e880af414a79e9384083a61895a24140632589969004cad2290400b0188582196808282480128a080960029bf6193a2727bd80ae8a182ca0ce40af196a0921148442193a2727bd80da7f080ae85f82aa02a40af876805e0ea865a824864e89c9ef605e80ae0a180d616680be8a2a29237286ae2bc821e342908a2b3906a97a89fe04140db1109ef60af80a9035e1da03880ae0a183aa01783f60409062421817a196a092193a2727bd818234280aa2b380d6181821e2ba8af22a6a5368a440d760198b21e68eb663040bf15b80be1b9a26902fc55216687a23d5a289020c012160865a9f884f282a407f2868081002c012160865a1938062002807e82aa51a96a407f6df84fe376a51d002c07e7bda272824a28202580be002a2862b4a821002c0be0259ef60029fc21768622035a26a030a59e05783f228c8c7e219aa35035c5da1e7858a85f87b20258f3636b8e9e035927e49a80da27fabea0768a9e3ae40db02d8dee05e867a26180da14a910a4459042466862ea3fa2921bba27e245a27637484de3df8ee1036cdee38b8fda176881224040d785f867a48c8ef2a3fa291002cf3602f809636b8e9e002a17e05f81da2a780d6036a26aae7926e48f8eb9036c5ae0bc40d715485720bca269002c0e2077817a02b828600240bf36b8e9e09c82be0aa82ca7f0a17e8a1817a02b8f36002c00a8a486ae2bca4ee02f821d002dfc285f8a1a020a26a16b80ae05e9ef27be9ef622586e6382a90a1518812219884a2188856036a27689f86aa31f8916320862e4489126456a63241a908e087821a2bb845e0358d5a37987de48a800a0be90be0ee8105035c09638b8fda3748c2a2448452a6689cd020cdee15c8e36a32a57d01fc4f601fa0928a280828a040bf4669091020def63a7808211080ab025a68ea08408389c85de0f3a28603882720aaa17e05e80ae0208f123d5a2921ab8af208790924668ed637c845203540830cd85de1148ff63a38a4a9b5407f02fa2daa1fa09d004c582)) (q (ReplayFast.packedGroup 6 0x404a82e6d38c7231e8c5e02081fe0a780e20a39b9e93192463908d0e6e1a88a0c4899294b8a6e6138e7603a88690a3d2ae40b9b1207f92426a194068de421f228a2e9041c00e041821e4b59bc5087c00e001902e40c949e5299b366f4a882035800640b9b365298f8a40c9bd23e6949e452a82e6d3889a6c4a882020a66a259a8ba165a3f214786ae871847a8ba4107003828e3e485b1003c00e6f392ae041a7166d180066d894860209b2e22687ba107830e7d9a53608785666f28df691d8f3291c430f041a71699a400f04180069c59b4622c808200398466d19b626cb87ba125a66a8ba400f041a7166d19b626cb87ba001902a6f2a55a0ba8faa22c892e52394860208362938917245fa65e463800e467891a981897a0c986866efa79214741070018106138856e6f399666d889360c341076cb856e6f3a82e04144e315b9bce6cb84e2041451f4049c7691e44e315b9bce6cb996652394860208fd2a0b80064058ec640a88ca2569bca0baa7623b68ee61479bb216d9ba22209bbe3238586483922613885ba33f9ece98f8265138cb061388cda29e9b963068992a7045871619b61138c4e24608b0116dcfd215b9bce001902a6f2a7626ec9966405895a0ba851ea0b8ec66d88a7e16d8c0e16e859a2c145bb27589da3838cce6e545b73f4856e6f3800640a9bca9d89bb229f9966405895a0ba851ea0b8eda3b19b6252394864528f9a6efa5566e58e4a333859aa038b062ce8b4a2758a7205296fd166d20e161d0ea30b456f6598f926ef9b2e6d8856e6118cc645b8005160c0666b6456f523948625a92ae0f182ea6598f8e3e19b6e6ec82164768fba020883a37d8006259882aa9483e212a84360e7c7aa0999eca94d404f00e804e0e7a9b50f3c0f627681fe2d5829e9be8b010b4c8ae0acd4560d0417f7ea814260a40830f38fba020886a47692ae05f88f633480060aca9860b4856e1e8928216190326d185820ba458700192826c39b4a160c5127c989662c3841e78c8c7e94d8e062c88f0d15bc3ce05f800602082b2a6185624ab8f063bf85673e38f8620a843a5254563524903252142d31c4a9090acd1da4ab8fba287859a3b98eda9d888f621aa5963fd8f8e18a8fba287800647689662c3a94a78c896a50c9442a2f9b0a1cf85128eaa3320aca03505fc3ce3fd80820f382d247685ba9c5885a16085620f385ba001a71615b80820b491da24a889615985866cb817e6e59b626598ca6162c41630d4587020886a22590326e6996a6e980fe0d78d122d9a7a5159e752611456302083ce15b85b621a91da4ab8586166a596159816608c85ba2168f8e3fe8f86162a96a1589b6e38196dd16ec08223f45b74ab91da1bb87a20b488fe9c5885a160d2ae3b98eda2258f8e3e1821e0a3a96a369934650e886e4e7456f02083ce0b492ae4768f92331856e161859a16087a200188fe3b68ee60a3a6129c5882a512939e4d1916e50e459b215a909161c95a23f4583020886a0f38f8e1408566038856e0b4858216698461619849166c3ce3e480820b4859a6ef85b31619bc1166c3ce02082d21669b2e1619b31166c2d2476892a166800623f907a9d0459b0c98896384a78d162c3ce02082d25249486161d03200145833ee8f92087a7620a3a612a1c896a009804a13694324d1943a51b94720d583262d0a21688f867e889456f3ee8f8e1408f864ab886a15b8a1e3b68ee62f68f5a9e085668ed896a00d8026055456f3e385024768cca21a88fe25688561e8856628e85633ee895a21680064a085610b4d1da3ee886a330a58200182d29918bd61ec929e3fd8f8e14088fe21688561598a3a158cc7e7d69f1a1589f250b4cff6952a5820b491da4ab8f8e14088fe256885615b87a2159456f2f78f5a0598565150d0a625e452b0c9a9c5148c37e1258a7610799420fe451f07781f608596fe6ec8eee9c3451b150a90a3f390110f3c3ce020890113dcd165db43cf02089120f3800640a902e0208896a619bca3f489f69c5a7626d890160ba9a8e6599bb224a841680e44e327692562c19ba229ea63d117d45225e43cf020886a22580060f3984ea619bce3f490324049b6a9c590166f48eee65b892a2569bba105a7466c443cf02083a2244433707e8bb6a9842f703c80db105aac9020c0da0208641036c0daa61808247689050bccc9245b417b1eea665036c082154800647680da6f3902a4058fd26d19bca69882ea24e9486523a882a1b91da3f1901a6cb8daa6d183926d8a8aa1eea3f6921a4f29db8dd24a1a37691f946a13040db020901a3b190163f48fa24768006154903240b9bd252794a66d39a62a1b8eeea209b1236a8e5e6ee9bc624e8c8624183926daa8baa2aa482921a3f693c9286942a63265b8e3e0dc8cea05040830bc80da020a98624140830bc8006036808223b885a217833640a817a4d1934a612a6469d8895e404983660f982e5f28ec69e489da1058216610a55660ea06212c9af62d5966905ec17a32ba54e) (ReplayFast.packedGroup 6 0x23c857516dc9629fd45b30d887ba44a4597265928d161c23eaf64577330ab6515bc15205a45670df9e31158c0f6328835e2e88fe206a452b231852914ec8c60c9a6d90bacca697641af48a9216aa841ab07e8b56276835e808834105fcb562e84137a1ea5c9020cca603d8ba1003c00600383c6020817e7efa98238984b2317aae69ed901245481aa1bb8f061c4808293981ae17e813617b41af020886a965857506ac9667ef8c5e318a9a693a8e26a1d84b29ed8c56ae8a98606aa41a34281aea108f0d06bcd82382a56a22241ab12c802e007a68905fc00ea61817e3579152316841e1278c563188cae3428d4229da6ba2b28a8a3c7845505fc00ea6183c614e984e5c1996e1589bba07e81aa6e78ca60ba856605f9bd106ac3c61589bba07e800ea61984e0d7949a5288e229919baa6f48a7e2d2877a9f58fa23f49b4e6de9b6a22baaee9c6aa6e10590de42f8c3a278aa5aa92846245d88b606b81aa210883ea3787caa74456300383c6a959bd20baa5166e742eb0f1800ea61984e0d78d262e19b6a7ea90de438a4b642883422e488ae0baa9be6d3453b003a98640a853a158856e612970265a80f61c59b6515bd02a14e8562003a986a9596f660f995e03d87166d645630038562991aa566e345630039b9a9459bb514ed02a003853a15b85621619b9a388970240a9ba629f800ea61984a0d78b4a9f58fd21899b669c79b31161c00ea61a646519946260d8caa6c89b5645ba71e6e49b429e4a82d158caea07e856115bd96a991995514ecaea40a800ea618d2614e856207f81fa0ba996a5f2a9be28780f66528fa265399461118362980a4e1158d69e3ba96e25baa9bea0096e514ec9da328902a003a98614e970259a969e5b896ea45b9faa4c690e232ba642158453b328902a159856e189996a3ea853aabb456f1598b563288d1e003a986020817e5f2994a23880f63ea8362aa2994e65191d23f187ba1fa9f6105fcb56276800ea61817e438a6426c78afa33d9af63178fa297ba85e0d7983905feaee05f9b39159cb56276800ea618d26a6fa82e0ba8ec62c0920e43a90aaa7380f65f28c2e60b45630038d3697b8b3a9f096f114ec372a1743c7003a5820208cc23ee90024ab8f52476892a3e48006a618d5e0f1996a6129bc241e9b310f1c00ea6191da24a80823e18f924ab8cc23ee900237180060f185621599b6e14e45674d1947a41e9439158d47e50f907a4d2453b0f1800e3308d5e7efa5820208fba40092ae3d48d7e9528006349932220a82ea1ea82663ba8ea61d39eca147c43634243c70038cc23579fbea61a5820208fba40092ae3d48f86371800634997ca4e793a25a799460f19b6e1de88c60ba87aa099995e07fa1bd146e5faad7411332289962cf89da04444e31b5abad130cb76119430f9408e6e3f08386221853a9ab84aa353428f9ab8889046c1fa07bab7a5784107997a4e1035dfd6a3da2a1018cd823f587f2221400f001800e40c80d640b9bd2476810665a895e01890326d99b4a020a66a6cc87ba226849a8ba4107035800e40c8106158828e6c3806240b9bd2476892a4ab8fba5258c860208f8e3e19b326db907a6ed984aadc883a2ce8b4237d9ba61598ea62b7844e046428f40b90326f494964c84063003902e40c80d66f492ae3b191da3ee97020a380623c2ab826ed428f0039032035970240b9bd24ab8ec647685620419b0e1ea927a0a39bb63c08efa159428f5c0892a3ee80822d781feae0a4c665a9242496895e44c9a8642a86261b28b020a7868a14389da038886a6e68e7a17e40d7003902e04180d63b18eee3bc830e6ee9b120a397062d781fe1d2a4c6490925a6a190aa2c0a80e2bf829a2769baa29e81a2add9b9d0c3c00e0418c860358eee3bc830e3ee808225b896a50c943a51c94622d38fba3219b86adbab720c49346674939d0c3cfba50da94a57a9476adc93a10a3cef240b9b123bb9bba3438c866da828e3f4a71665b8216adc8c2e2d38b424369b9e6ea8e420748c1a2649a710a3cef2a2a902e529949e3b990320a3aa8a0c3914a40b9b4e020849a6cda8ba2268f7e8ba430f6d39b120208d7236a822e6cd87eaa2e8dd2375854e226a4768fca3be8dca46a93c851296984c10a3d02e6d38ef26c49b6a24c8eee6ee94a65278ec63178c7a31c8fa2403a86a6a2996e3218416050837233a84666e78b3a2d08e5a29889b26ea40d7003902e04180824ab9012a0b901a6d3892a035828e6c4830e2ce8f6a1e6886a14688aa144a2a212689650c3d02e6d3892a0a3a4c64909b4e3f180826da89660c3836261384a26cd87eaa2e889a8ba430f9978fa29389b350a3e55aaba9b6a4af996e6ea9bba03ac4160dc8b4211940d7003902e4ab901a04180ea0359b3503ad02e4ab970603a8b3a2e08f6a3d89b9e39d879d03ad2ae40b970652990125278fc631c8d0e321a4c64918e4203a9bba4479baa0a3a6626e7428f3db8ba61e78f623b78e5503ae4c649690aa4ab902e6c4874a)))) (q (q (q (ReplayFast.packedGroup 6 0x5728d2607b86ca24595ca15293c21a6959a2768c9aa5995a2086924295d9a86050a31eac595391a6c54a4f0941a572a96e2f6936e17d88e6a5995a23448b428c0911a24389f652f454b50695ca361803a1a6959aa5b8bda4db88e6a59a71695695a254e854a24394be2d0a7891a6cd7636189fe3a2941a5728e2a00ea716956953a15294be14488ba240a3c907bc16e57286ca26181ee4c288864db84b656e8c9a2609fb65668b4ea5995a23449a66a5995a22619fb656689da1e6a5766a1a31ea5f8ec6a0b953a1a6a55a05093c11a6cd920118d8600e94be18e854e1ae869a1aba399260c16e57281ee4c288864db84b6245e936570488707b930a05b86ca22195c22458e2656e491726195c27ed959a5728caa2d3ab1e5688d12a5293c24468d2e52f924295d89f6ad0488707b930a05b89863648d9a3688d8635d8f12221843a8daaa3256684b2ae8a7b62caa31522dc416ab448873c481ee4c2816e5728e1e566a36aa4d41ef05b95ca1b281ee5708886a61936e2638c0a3428b6200a803a60585625668436266488707b95c205ba936572484ba61936d118c986262884907bc1ee11895b9212ccbe2f4a5c50bfc4160bf44631b2802a2638c0a00ea6461b58d0a56695a210389da2d5a986605936e0bfc35ea7241ef1b282fe935959a2768b5e2638c0aa528d0a4f0840e07e81ee6bdaba63f495390bfc27211886ca2d78986262936e95b82fe49080e203d9a865668e7629b8a6a3178bbe5688a7e287901252f8ec607f8afd118c02a3028d120ced5a2a53833aa2442ff4db86ca2d7816e572a56e490924a92d844654e8fd21b282269c593c105bc46205b95ba0bf816e1b292ae3b18fbaae0a93e964483f105aa111aac9da2d38d290bfc46205b8d923668da23618d764c2884a05b86aa566883e4db86ca5688f924ab95b253d8ec60bf46ab05b84623648d9a3688d8635d86a921bc986263a3391aac7a61aa48674908219217c43e342483f217883e334846205b86ca3648d9a36880463618d7600e930a21993c20dfa9b678c849694282621ba871a10e95c23d98cd200a803a3fc8e7239b815e101486756e8b5e26184160dc894a1199fe656c485f334816e302898a383953920fc46205b883e1b24857201a2e9213e37290b86468fc483f3648d9a3688d8635d883e56e8f9256c8d923668da23618d7610eab1e5688b2a2139216a22484f6a18862495484b10eab1d20fd59a15a86ab10e95c1118e98605b84623ff93c1118c16e1b286aa9608b3a4db846206d9309118c35e29f841621884611aac41605b86ca20f81fa56887ce4db95c20d78b626dc90e299090a238886a920fd5a233088564c246ab56689da03d8b023cb829d05bc6ca05b86aa2128936105883e330885e213935e9608fc21b88b3a0d69fbe4b981fa21a88664de486b29fa7d5219ce224dc9752218cec64ab485f1aa883ea6188123308fba01348572f28d35213e98620fc6aa20f816e4e38d9a3648da23618d76213843a59346ab20f816e1f486aa4e345ef12885ed212c83e4f9816ea61934120fe94a20f884a215484f3348c0a262884d215ccd2302898a40c93ee213cfba383aa89212e94a20f89361059032213884a11988530d6a979213c6ca2ce8b4e2d795ea577a9424cc484b2628c0a3348e0e3eeaa8a1bc483f05ba94a4d0841624d86ca20f8f924e18c861198fba4768372adc935e256935120fc6ca2d695ea4e547d30dfa97905be94a05b473f0988a751bccf9258d46ab3ee86f21aa43c72f4a61105bc3c67eaa576490841624d835e1b28d923668da23618d761f4843a3e4a9761cf821a3e4816e57e883e57c416f2618f92263816e212a96607496368818ad9212cf924cc931a20fd5ea119416f1b2804600e82722d781fa046816e097a4c686595d62ef9635086cb4208647d39608b3a3309fbe0f19faa43890a2437a4b61b283a23e487d24c68fba47692ae1f7804e575895a991a8751f4cc9245ba5822ce8cc27ef841624d835e0e886ca3ee91da4ab804e3b192fa25684625e6a87629f87d10f1c98e3028d0a0f1843695243c74ec88c63e493de476892a3ee8d923668da23618d7610e93e64fb8a1e57a836a0f187324ea473f1cf8c921fbd16e54647df0d781fa55347d315d941e1f3ccc297b47a72f6a6111cfcf9258a471f25791d91bcd1da11da5491b9c7ba24ba4651b8cfc21aa46cb1b2938256a86e25848c9e40b9622a5291da3e495724f5950224a8bae58246e31b2938256a86de588902a586a94a389a64655c93d64c584ee57446df952851f2638c0a14746d72f1a94d1b2c6ca56a902e40c96225868fbaa52a18aaa246cba6196111aaccc2a6d46a70e5a9b51a7cd9a3688d763648d8610e468b1ea852e1ec4687832a106195a1511a0c8d69e140830d7808118bc6e28cd45cf173a5ad09ec27a7e5462b276899629f92229c28af9188c4e68dc45ffa30a25917bc37e62845c72558b8d16eca7229a89b699e452b03d852915dcfc2) (ReplayFast.packedGroup 6 0x5e748671f78969218c4aa5b6446307e92a1048c46204846e330486e1215de36a6e485321187e9173c08a173484b9b3804d1fbe92601347dfa54804d1e9c74a1cd80050efcca60ef47873aaaa45179c76a2af40a717980a51cfccba69f47173f4a9b11b8cc6ea5c46d734591f11b2eaf2ac446bb341aab11ade186aeba2ad1abcfbe3808839043c3aa043430b0c2a01d1a9c662199a091166e386199a0c915de3222aca31104fccce04f83f90f1c80221543b73c290210bdc9623c2901906bc216250846905bcc8e2fe8d1e27681ad055cb560ed404f05b804e05586ca55883c6560902a562a64638982f50f1c156558902e01342f7a6195664c08b56158936505be94a05b41ef3ea836248a416f05593b9013c2f605593ba0138156558404f07b816e05586ca01386e2862835a4d9859a56287ce0f189f615d956a55994b650489da2cf8ca608588da03f914d166e18a4d98cc21669fbe4c0459b3f081fa2d8877a08990960a780f203d94122919565013c1ee0bd816e3308fbaa61804d124c00a8b942f705b8ffe07bc156560816e0bd849216681561b28d263648d9a3688d8635d84ea55987a607b44eb2d0886213a459b055956915acc964959a8621944930bd816ea52856a00e8046097849234981561b28986262859a2f98cca39b8a6e03886a607e93b91a9d3ba3e48b5e55ea4c6490925a2ed90aa3b1829e1ca8f65166c9863e48b5e98493ba07ea1d255a957a265956515acd260558d923668da23618d7607b449305593010bdc16e34981563648d9a3688d8635d81ee0bd81564c086ca1249561148c00a7f84493513859a55989861d884920c486a6895936655e8cd234386ae4ee8dde23e8521124c56a3e4957a34384924d986ae1f493b91abc8524b444934909a8695d89da2d7a81a124841e4ee456b2d7a4c615a44933258b5e0ed93ba492925a92d90aa0ba8e923ed835a54c81de07f849225594b51a9c9860c4a25655e832653b459b2efa61115acf9255e42f70558d9a3688d763498d92361a96607bc43a56241db8b1a2aa1a8867e86682aa8b9416f0559591058c606860415716681560bd81da05886ca1ab816e09c81ee116856aad186a515ac1fa261898a32f899a12b902a4e58fd21c5835e0388a662ce8bba21a95f905bc59a05582f6076816205b85691abc1560bd816207b902a189a80254841ef166815607686ae4fb81ee59346af058902a0bd456b40a93328da964d118c1d221b415705882f640b84620bd81da058816e15a81564e386ae2618caa80193e624d8416aae83121e1aa791abc1da15a8156118a7161a9c1da1a98cb258a81624e382f632a87ee4f946a7058938e4cb82f623886ca011803a3f486a6a6d93e612e825e24d81fa863885a864456b118ab4607644630bd81da05886ca16686ae8cba4d615a954a509932e1db846209393e5118c04600e837e942846278c46af055954a4e3891e1ab932e2f68986262a94a4f9aa8a1c58c5e9ec46af24ba94a4f9948e10581fa1d8845d055e98205544632588261055c98600a898a00e8cbe1188bd2055459b0bd902e05842f7058816e07686caa9e82f6595859a4e68cb23648d9a3618d76991a36a597a4ce4ce88c61de8d5e4fd869f24d869b10581fa11742f70bd859b2619fe50bdcd26261898e4e68c9e147a9c2580821aa5292424fda5767ea41db0bd816e0768162147c69e597902e59342f7076816205b82f6579902a57742f705881da0bd816eae8aa790bdc04600e82f61478c5a098451f12786b629d42f7a61816e1b282f64e6902a4e542f70bd9faa43790e292d90a2147933a40a9331147cb561f742f74fd902a4fb41db058816e1b2802a2638c0a011803a0bd859a389a98605686ba1b581da0038d0a103873e1a688e21ab884a4bb80f606c851e7e5484b2cf88e2329898e3028d0a10389da26189360bfaaba0c4a98a4c6a44a4be473f4b993424de8b561d8893607e81b2a9646bb011803a1278d5e3178c6269e873d1abd31206a93cd1a6c9da580933a4fd8b3e0bf459b0bd859a389930d166c2f605886ca1b5915257393c6003854b2d284a724d841607e81b21d8aa590cec932a7642f7a52816205b86ca0ce82f61b2816e058833a40b932e57693e6a5989da57d8a7e2cf84a608594d627d954aa009519129d3e61b2859a2be433b0ce902e57693e632889da2d5893610581fa11a9af63e88fd2a58a85d0ced6564fd95e62d7893604642f759593f64ce95e632584162d3a9665808a7e344821a7ff9242538a57627da4ca5564163a52816107bccbe35741570558a65058d3c210581624c2816e57286ca00a8c0a07b95ba326a0520ce41ef05b95ca07b941a058930a1b281fa2128caa23982f5058c1ee506816e57286ca00a8d8635d803a15295ba12993c212d936e239835ea60959a3a2816238a80fe80f890e38995c222da9be52f44a7129941a572898600a8d8635d803a12d89ae9ed82b64db959a3a281622ca8e2a03fa04d152c16e)) (q (ReplayFast.packedGroup 5 0x1b54b039a88d3d2bfc8a6996413304c83f52bec41e9df4af3284a36e8fa865284c46e722686e52bbd21aa814adb69b9a69254ce6a93648bb5ee88ba2b6894625499d92b6dd0a6704ad32b48ada8d3865a8334adb19a86568424ad3856a38a194a4152b3c686196866a8d248533df8851288cca6441a4b634c8a210aecc7e0ae800e7c4800a2afc70a4044aa31949f1d286ca1a70a9c5e40a9c612a1c00a82d9aee8b14a1b2869c2e40b9c65286d02640c9c3115dc57682b46fb909a162194a391017c0b24998a1a01786f9282cc022828c86324992929cc3ca55147ef262804e1fb80463bb8b35278cc622784023008815d29ae67671a9999297eaae5c2877a6fa49e33719001271e6820fe472740c8625169c91a462919d094c2522789f91163c702aeb45273038c0a7fd42532aa89c5043c5a6a3e40032979f1600085d62979f160008c0e3018c6a3158dd617390023e740030009f362a69f3e29a8a5e7c59e923198c569f89f3a29b8a167ce9eaa0439f2e33f9f422b886666e241036e08e35000ca5e7c5800213c9ea9000c1027cf9e922979f1622587267b683aa3158c6e100810e7cb8c06319828a00082529798a722ef8bc27d08f3a5a540030439f2e7a4828a0409f3e2979f1622587267b683aa1639f3a2a18001040de922979f1622587267b683aa3158c6e100810e7cb858e1499eaa04085aa7aa8a5e7c58cfe96a9f3a2b89f422ac980d1c9cc063048c6e315809a172c3561128405040df2202c805a0439f2e0a2858e0ea81024188a527cc87fe1c9452729783327c5410f2979f169658aa27a48a5e7c5a5ce7b6805e154859e17085ca7c89f367cf80b237b8abe7ce8a1604390621428526204881a9619f312afca5e9f89f152a8ca5e9f79f152a6cc0e3018dc63fd8f9d2a1cab27d04a5f2979eaa29ac44e7c04a5f7d0866a0034a533038c121fc4a4b193a4b281f4a43ab3a6de192a41128eeace9144a13284865e199864a8d64a1327fa0de191a11927fc64e198a0bd27ac65e1999f1d278cab27e249d72369aa5271caae7e3425b3018d09011c03a011825926fcc8a99849af11e86ea25590120ae86ea5b58eee1ea49ab23188ca64b4543150a9cd269eabe2fd4983a0b8965255cfd2259491f247874a1de9c5d247d71a1d397bd245db6e4ab4433964898610ca989243ca1626a48e773f84e66b848bb5ee903d221c4966be486f126aba9000c06600041133458111055cca6055411b2d5811921acfd2) (ReplayFast.packedGroup 4 0x3179fbe4c6487b0d78642a6f892a70fa82e7678ec6105887a795aa569919e4e7899752389931921edfaa95d919e1d39cd2231897921dc70e8cd451b21d887a1464acf2b389d5331c65a8104cb732d88c6226980132ddaaa22898092b3c6ca23188c260846872b3a4121a186528e149d71b2988a2759cb10fcc3f25cf47c7831a35e199a37d073c1ce0528cce1f1aa7ea684cb302c8deea0d421f1ee821d26fcd1626f4be72f9a2012ffcaf2003472f139872d2e4cbfe2e44c5b061a931314c00a8c24b932e4a36130eccba04d43033f2888e0c0a56130bc00a30aa2e6191a28d30ac00a8b146a730a86a68a3865e82d4c2b89cab028274af32848af1065c632aeb81961204c03199a3d1290ca42192865a8914a43820864e8234a3b2908a392bccaf2300866a5ec4c03830865683f4bffa57a34a193a3852f9cb2a193a20d2f7c662a3085ff89485fd2f5c66284f87fa8544bcb2f28bd688c880290b4bd720187fa88b4bcb8d8a24e8804bbf1999f4d2e3ca522e3459b166a3612eecf863e38e72a4b4bb7478863618ca84206582592ebc5aa977403f1faa66e363803e18f4ba3195a2452e4e95a8f54b8f0c28d092cae22a886866287f4b233bda6292c4ca7e))) (q (q (ReplayFast.packedGroup 2 0x21e902a796487b06d931a33a9d3ea61887a63f4ceb33a98fe34a9e5a339902a7954bd363faa5679381aa7898bd29604d2b204845a57c95ee7d14ceba619e5240b9e5a33a8cfb40c9e5533ac93e4ab85923b184627934ce7238835e1169d9e7ea90de92d902e794a64621e9e26aa28342) (ReplayFast.packedGroup 1 0x21e9e5257c95ee40b896a796487b21e9e563399e5a3308cea3ee8e26960931a5be93fa2f44ceb33990f67964ce721e9e56339a98663f487b)) (ReplayFast.packedGroup 0 0x2f4d5f257b902e40c9e5a25a9e5521ec87a7948cfa))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(2,22859012653),(3,44),(4,16039741299332),(8,7048439057683078),(15,47802027),(17,13423693340815),(19,105667),(23,969914851384154660873),(24,8140671397211282),(27,13491068016645),(28,10351221367918095),(29,44124809),(31,1034912703980498591241),(32,1876317633397928465),(33,7048441743351945),(39,41759284),(41,2152817778670259214469),(42,14457571451021),(43,2127990070149660182),(47,4451847477872836118),(51,1967268544432590345),(53,1700385208957109554184),(54,1587346799245663240),(55,8460291593560743),(58,896201096313350942239),(64,5858627394517110824),(65,7444102815021820438),(67,15828877396617),(68,7158254836297),(70,3418322745441809),(72,14664815953041),(76,6484940154806917),(77,56732325),(79,7083074480842885),(85,2784586084132881),(88,3068087012243036686),(90,8772543756709000),(91,2183899827332747798),(94,577218187782886807322134),(95,960818743487814443528),(98,84617),(99,31452649103),(101,11980182208150),(102,53304491),(106,2784589441151505),(107,10068167992557082),(115,1922143406373879489165),(118,3068299366993549359),(120,3589081871039508782596),(123,3811435706829984263705),(134,24202298039885),(135,3320923147026065945),(137,14548061422108177),(138,27835835019),(146,11759150042456590),(147,4261783722024991),(148,14527778298381),(150,55940250),(158,2887238926039522824),(163,8668024523009173),(172,674479279879324183569),(174,4439155487956083343),(180,674479279810604706833),(186,9856644067895313),(188,2995146326294041),(189,54353567),(191,739295614445572338193),(192,1755761787391352844950),(194,91803),(195,4494077743979126425),(204,61164173),(205,1984404021099373064),(206,5660818100069358106),(208,9856648229432337),(211,7507624616864913),(218,1750392833345876016),(221,896201095488716431377),(231,581415210213955562018725902),(237,33071914655),(239,491865409691184547768328),(241,6486178019953173),(242,33468270233),(243,1984368424414622225),(245,11263474170358320),(246,65367727),(248,8774264832999577),(252,2273100235622677029513),(265,7508384828437137),(268,30254925473),(279,1173121188927124494),(280,3876957338484241),(287,7403108342513295),(290,25543392910),(292,12117486886957),(297,739295614101978627601),(301,59060881),(304,896201024909645196305),(312,46487183),(314,17124189575753),(315,2182315153502777873),(316,84621),(317,3665026206671368),(321,539329297475363698656260),(326,3898512979292679847),(327,17074701305409),(328,11703821556232),(329,16455423076002),(330,1533938095216669201),(334,5047133657292357145),(335,7614280337281191),(336,378389956678304449960968),(338,1425851153596562961),(343,20217633197577),(344,2182562408059122193),(345,41759374),(346,7572182309449),(347,8774743989760662),(349,7331839923494989),(351,2217648779129773637134),(352,22279223282185),(353,27824827537),(354,1587452561877381652),(355,50157199),(356,65397455),(357,1549749397164411139404305),(358,3320853064031689252),(361,22067289023530),(364,5588619562386745881),(365,45956753),(366,1097585026607238968054920),(369,30247050911),(370,1996073896697064394884),(371,48581257),(377,2038869295147262478),(379,17133874262673),(383,1700312798137981094420),(392,1700312791808406477353),(393,32260022326),(394,813190783305485917192),(395,15829280312975),(416,4263642637021718),(417,6485628823826477),(418,16517282746000),(421,4494045310533587097),(422,729819512307691044369),(423,1425428528412769809),(425,12116681627693),(426,10104592410645006),(427,17142202322585),(429,6204428164027406),(430,14664816476313),(431,1044117110335662203400),(434,22588486201),(435,1173121120883195418),(437,1948551218563944980),(439,65389251),(440,28368268966),(441,3429221882072428085),(444,17143413137492),(446,3752987522040373293),(453,12668992052886),(455,65367711),(457,16517127504438),(459,1626381700531650058793),(463,7508316913742486),(464,7084725898392214),(470,4902736166918562316),(471,32256368689),(477,1163698193149439382459524),(481,32133176491),(489,12869137),(497,3212766672973224484),(499,33483506381),(500,33471413913),(502,1015996246272198065690),(503,63281859),(507,16588557081758),(523,3876132708717076),(527,10068167183053329),(530,63283395),(531,1700313221869791634477),(532,50164403),(533,24069884554),(535,55153813),(536,20709712517),(537,33483496098),(538,48061611),(539,23398792849),(541,15831159361167),(542,7473116950331935),(544,16111283569826),(545,7612010443125396),(557,2038411621419466262),(558,24473320511),(569,4331348501553240613),(578,3608519804668940934),(579,5840366359381545476),(581,8777569419494562),(583,4331348918165078577),(596,8706303695344281),(597,33201937566),(608,31993978014),(617,4331351330889212044),(618,4476025540062769717),(619,25682068111),(623,45656349257),(625,523173590245163783388996234),(628,16520772410509),(629,17065018683956),(632,17144227393687),(634,14521834166797),(639,3068227619003849228),(640,572496398676731497819156),(642,17072550654041),(644,11704359477805),(646,17074701294638),(648,7586881547922321928),(654,6486041945993261),(656,6202638772491796),(657,33472999081),(658,1078270508649607589013516),(660,108211),(663,8456225834690609),(666,12528168238644),(668,8776323730554934),(673,11704364767277),(678,61187769),(680,7435187012261389),(687,64575119),(691,17065018688057),(692,6696735056362541),(694,12117486934061),(699,61449387),(700,12117487982637),(702,14658765136517),(703,1755761607469777579573),(704,62505632),(707,25681277591),(708,1948551218833166868),(712,16589230792879),(714,3176526770794157076),(739,103603),(740,6486041952284717),(744,3175744729323948564),(747,61165221),(748,5049671683793760776),(749,65100971),(750,4494078017781191330),(751,3807524119237384717),(754,3320924260654934576),(756,7473118697265217),(757,1700311947176779729420),(759,1700312798130598074917),(761,3176526770794154004),(767,23666968716),(768,1644936745538219693069),(778,22858979882),(779,12117487992877),(782,55921305),(788,12667242704941),(790,11770663341188),(812,529875304121149771747844),(813,6415121008323112),(817,3319438254690540040),(855,59093151),(928,1135521152921453744443542),(932,9857680237408788),(943,850138279326084241416),(1023,65389215),(1046,33468013726),(1083,15832234676391),(1108,59087007),(1206,8670227166728839),(1222,28491950096),(1223,91783),(1224,33471159970),(1301,19318913396784),(1303,7442766772962079761),(1346,1173121188925548552),(1364,10067203499766801),(1381,6836922119430797),(1409,33483477657),(1413,8417391415171657),(1423,8459669328920593),(1443,8668436978558105),(1475,1443442098927313420),(1477,11263474170616337),(1494,1173121396163755545),(1506,61170341),(1517,8247601861309581),(1545,970258182476773200905),(1548,8775229331034760),(1576,8772543756709009),(1629,3176173276195987983),(1630,14459195438221),(1647,45956761),(1652,17138035012244),(1699,7893279110627889),(1701,7189729393057837),(1708,32527696012),(1717,17142348886200),(1724,4203840963245847188),(1727,3897349347014421652),(1728,3826100226458150942),(1788,8495544683552418),(1791,3718156232513890451),(1953,365434437400631317535345871876),(2047,458919543002286356446746),(2053,3898442679941695633),(2070,44897327),(2100,1700312862383578308137),(2130,16589230792334),(2299,3699788616700867217),(2310,16451657373322),(2322,813190148403008123929),(2369,30248877718),(2402,1025597568283200200196),(2404,99994),(2416,16593392081550),(2446,32400841356),(2488,10281059184822788),(2502,14536653850295825),(2506,23376050819604),(2515,401731358463195667910101306372),(2593,16383072351374),(2594,45659499076),(2614,3418735867608593),(2688,14041767813261),(2713,12527377612857),(2717,8458012549489216),(2735,4331351056011305100),(2742,17066897736249),(2743,27835850385),(2758,8458432382542400),(2760,3718009644050841617),(2762,1995894106893901181576),(2763,4902735617156455436),(2764,10068167992557078),(2771,19662099984910),(2772,4474830784310558223),(2773,17143282107554),(2776,61164181),(2778,65397423),(2779,6677218748953),(2782,14537822081400337),(2787,8742244632805966),(2788,8742236311306768),(2789,5444222691562503697),(2792,59091601),(2795,45700751),(2796,4041142845100285479),(2800,3898195765886259332),(2801,16386830994574),(2803,25684174482),(2805,25543126158),(2806,21380014734),(2811,4042487003575779345)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x89829d497dcc678e82f2764525b0c988c6542524f51585390a7d0960a750572f48d5e127841e318848212189623178bc60038abe1eaa6f62b28ad93f9c7523b283cd313cb969ef8d410efc3be4158c4e3f95247a6f8d6d48fc8ae0d8892e0ac454307f854148eccda3084d3b324a60d006c49e34e80190e3e9a6a38838d48cc4161b3522b1148d4d44ae85238e490b1ba87a90ffc38623b83fd02ec9068bf401b107801a00e8909006c41e242912a006803602e90f12e8cba268d521372788d677f51fb78388d672851d3474967d34ccd3263751d7a99a4bd474d72e2359795473da0a235999d34cde222359cad091c49e34c91d61ca87aa13891d209191ce94151f70c9a08d47cdf5e27a9ec5474c27247487aa34c51e734c86ea475dfd6829827686351d38b486d231451cf10784561a184d2026a53d34cdfd634ca0a5472c7f6ad351c73eaa7652e8da462e8a7b9470c4d22bc51bb32aa9f146dcfaa0d8a4dd466dcde7329b1e73b4cc73319fa5460c4522a14cc7331a01145bd6c66918b56688516b5e59dea2db9dfd457df9a7eb86567e7515b2dc9781453cfd29bf490f019890d1e1cc0e1e150fb3c2804e13690f9108c4223425123448914e409ab91453d78e40a97c10c1c30699b514b1b4901944ac02e9b0415f39c8e6e057451f10e851e570512731b8401012c0260128355448d7925f1902e5ef510f443912240a90326b951236b8902e6ba511b31e8839042c0b2042510f6b29ac64099acd441d2ae1bb91d92c8cb229898c726974ce7366898e37c8ce5440c3e620e50ff1b28ace23398e143ec7069924f6f05c82763db46f31bc958a57095224e582f24fb50f777e979275e9a067828416a9350f394f8a7543beab63dc50eb3238ab9434e8ca499438f0e38889028c0920288ae1032c25e032a5fd1c0c4b29ed417b0dc8179042c05a042418f1c0818d032c0ca0974ce72628ce52aacf5a1ea46db1b6a089283ca0e2aa8db296e4f6f36b8ab26094ecf3db8ecd3b5d8764b14e0f38388ae3b550bb324853939dc14e7ed8e76a1550b759f98ca03e980942ad7e22db97dd3bfd66e085968938be52a5984d6f35ba90207d82165e14d6f5ab99fe07f997d2f9cbda073a83d2e8da3638b9a4d2cad9fe94599f5295c3263248a55155c5563424adf7738efe7184ad75f897ea26597dd025d1e22b58ade02589ce35b868d191cbe62ca86462e850a7a4499f9424daca189a6be70b508f002a1f50bac0f6329910692d82e9422c666829508701da5ae02683f51a5c6ae1a550731fea11d41aca7a6544ceb33a96d203f977d33ac0f603c9ac10badf7e0ba492733a8925419c2c60af83f91d3dbe61d39cfd418c1f607e9c45412c74a3cd500b1cc87625b3461f402861e249504318187d928dca3639f503f6248996625502340a97f1403d02a6304ffb40a9c913b4c1ae0858ed24384ff340a98853fbd02a5a543e30f283e127fc66627f490f36c890d2bec49a2be49e331e89e1004c0960044fcb3b98eda3bb804e3694fb74ab8eda3b9859201388290c3c8f60c3494b0169e8505ec94a05e4fa7324a449335cfba3354f77212a7e507bccaa07b42ff2d282fd2eacbaa8054283125a3ed020cb56020427b7ec99760a082793dbc8ca23897d13b4e6423b44f533c29db538cc96299247731dc8e321d59bd13cdc1f61174b232c886ea8524f2faf19d493c9e80627146ab32586a93b4ca7e3b44f1f3b18b05271c37e128842e2714f07262898e3394eff1819bcd018c062a3e46cf24f86cd14cc9363b7439b0e685322224ef7053a6a53bae72e4954ee30f28cd2a5589693b7e75623190e53b5c8c671c4ed32cfa61518acc8a2cf86293b3d9ba23197f53b0cc5e2244e032308e013acc146aa348ab1fd88a9203c80e6ab88c271c4ea73f0968d3a6ce6a2224e8f6c099a526ccae62b789b2a094e8b2e5a62539acc7e1a490ed396c7aa21a860686b4e5718187321f64e4b29f8b427ff4e3f3bb96c938cc7726ba4e2f2659a2122ac75622a4e0b3829019070c9da2cf81c10edc3b6745893a7054e1b386874a1d89b11386d7221cc9705123c2162768b526bd43a72d483a50edc93224b9c01095c9620ed825631e848d384e17688686a2884437b00c837a6cf482f7639db220b9da1383d882226989d1aac2161aa81ad1fbc98e1fb4e0b3bb804d380c75625e4dcb3608dc937ccf0a013929522ac8aa25e4de7a369ce9378c47a7c14c43206a2cd203c8aa2269a9d041c7ba4aa880e4578c4230f8105376ebb271c4dcb3638f0d2e7c23e2e74dab29f82166bd8c4a9f5429f03d8b560a74d7f43491e535cca8e3ac43830e08405356cb4a2db9e2d092cb8632980f607e824a0204a2707e89da2d59af5092cf262e189da0929202483910642a8a263d2829d355c00e0658d471818c2934cc28a8b44cfb33e9c2534ad03277043a708583a533ed0327154ceb33c8b05339cb36013487b21e9df12f4c49e35045632d5856121ec87a68a8bd24549e51) (ReplayFast.packedGroup 6 0x5a096965a2966259e967259a84161d986ce59d8fc20ac848e59b40830068cc235787ce0018f92003931a32482461d991da24a80820d78096231924d025e5822e58e225cc973a4bd972a0ac88b65c240834768cc234f844a3e4931a357a5822e587ce38892ea5a982b20c98266259886a1ea96a27b7851a384401b0018e22006969a313800e59e8082598841624d829e40a96962f1a06297b844e3178ae60258a1e404a5e659b8efe3b18a1274640832f48bc63fb401b00180820a7931a006829e4c688e240a8226091d7765d182f25b042270a7931a324800e3888bc6818a5ee1138c5e2b980964058992979892a284897a46791a295d8e423068c2633883269d596a5036e9be1ea40832f48d5e127841e9c58bc63158c621218a76003aada241858e2428d0a2b28a39006d77a5b182f25d24007388808200698ca001a5823308b3a2e58d5e63497da07e89da3ee98aa1059af5001ce22020801a63298e20368f1238782265f68c4e63481faac198aa61c80069c7988ea6f9852099886a181a1b9089ce22020801a63298e20368e1e3c48d5e127841e9c58c621218a7625898521d4ab064758906242a44d036ce22020801a63298de2f1a5ee2f48c5e5f68c4e63480da62a401b0208e220918f121de8c4e003aaaa0068ffe47692ae24a8ec60cd822662d937e10582b20b49859089d2ae3b191da24a8fba3ff8cc20038c4e1de8f1207e822646790964a9897a0a6889697d8e163d3865a19a839e00d804213484da097a19d0e7d2ae330a5f637da54a10d8ffe313804e0ac839e20a43374768ffe0038c4e4cf97d60ac82662598e2e39697cd0accc4e0139321006c2463888082313877a006902a63d98c664597f6105893607e8a261178fd2ab6424ba6f8905091c0823888c4e091800e1d88c4e020801a09299125fc98c262181fa105893626a845d092c01a00387620a78c4e0208e222f1a06297b844e31780964059012287892a3b1826609282620ac98b661684160b4e53a74642b32d581fa875a06e196a1b5098d8ea62b8ed61a6424b09997d65f797e638b97ce2d5a009091c7ce3ff8fba63c991263097f2036c416289401b313804e0038bd2357841e006a7162f1a6f6ab689062b28245020c08209882b2001876a313829e1a080f62e180da47692ae24a8ec60b483360d783ad036cb8603d8ca60ef824a7839d6e72891faa0080da4919d210efcca668299fe473999e6808e1e0c983bd1a0ce2267d9d667269dda777835e20f81fa2d88c920c990da1a08e423ee923a9f545c7256a6490ebdca275b9e02a7e8d390b4c04e67f93be3f9932265f42b309880823c48bd2357849e107801a3158c5e3188cc212084860ac80f6001858e242876a803a02a1958f323c69fee809a02e3738df628d42b33578c621278c5e0988e22a649d663559c19098c0821de82620b4a5823308b3a2e58d3e013844e0eb80f64768f9224a85c60d7824a0ac8896231a5f653f932238586be6f845c7476892a03d877a17199aa4969a39171d1da24a92ae3b180f61de89da3f985c6231897a46791a66a18a2241a8af5171d99a65c923ea6f99950ebe5822e58b3a1de8e224ab91da3e48ec624a85c60eb9d8672e82f278b43af0d791da24a92ae3b18fba1de81fa08983369f5919e4858cf6336897a3b783aa0eb8c2272f45c768499a268588c6324832625e919e46891a66a18e4292d83ba312923a2bd42d309880820b4902a313829e171824a79b9dba0bc9ced171c77a69199f23f9923e664a9be67542d30988082388902a6889d96732829e0bc9e3d0a7e69e0ad8cae10d844a0968ac630c42633578c62107849e121848200680821de8f1209880f62429fcd098cd5e318841e127848624a84820778cc232b8bd22e58b3a006877a3888ed625e91aa428829a068845664692b609885c624191e5020ce22415829e0b49de66818c4e78281aa15880822259e223858cc297d42d30a7905638882d29608cc23ee8b96497835e4988c8273a88c60d090be95d9faa76d52633e483b1497ce224979a1d320c1aa4ff80810b4c29e4158e220038762320925e0d782d2189864224a82b223188e2741525f003876267b923e189a9bea0b998e1eaa8aa3b186060f3a2ae0009a4210da6b9320dcc66879d9214cc41614c42d30d7893e0b443b34979a1d0a7d05638887ce2f1a06297baa569a7844a3178c820ec868203d9262287829e35b91fa0369d6d498d9fe680999e2d58326287826635ba1791a0d9f677a9dda7779c9a0d786822358326338a6da93eaa110a7c5620a78a1e1e99c310ece5ee317aa561f383b20d79262405800e24a87620a782b223188e273b52630ec8e221f3a5ee3178ed64058a1e003892a1d8897a467a5767eaab4e07d9c090ecce2241587ce2f1a06297b8c5e112844e9a7aa563b3926203d9016003892a2b9876225e8992469a4b628883b22d59a3a0c999a9498da166689a120c9901228799de003a8aa099998207f860685c429f07e8b56)) (q (ReplayFast.packedGroup 6 0x25c01a003a98600182721d880da025a58295291da4ab8f8e2ce8436113892a9648f8609181b209283ae0a88b0a3c28d0a1ea9ead0a8c272003937e1d49911092c27200391525fc933e1d442474ab8ec6476892a45497e24dd98b2245932210598fa61581fa746409700387620019152a61809609881b2091824a10582a21b382d22de902a5c398a6a6f98650b4d8f21898b6ea6f970e61842a33fc9889098d90640a9901025c00e1d88006454a98632fa51634d80962ce824609289360eb991640a9911092d00e631424740897f5036c01a0038006454a986a95a64601381561d8809606c80da091824a2db826264284a662e42632db81b21d88c8a265826224d84160eb83bea9686ce5c3875a077989a616872260442632ae98b5092d8ae24d8261091d87e152986d036d7f65f997ea42a8ad643a4097641987a5f898fa62c88ca1a7401b003800645480960f3801a0b480da96081b695292ae4c682462fa843611287663ad8efa3c0a59214a882a0ba92f5036c006003801a0b49152036824a0ba84b293a8b023b182a20e7876640a8532771439f0ec9dc21639e690a8c35eacd82f20a89d950bac49e4c6424b0b491520929faa438a6420ba84b293a8b023b1839e40a9cca4959ced0e7c3b24959ce90bad7461d9839d036c01a00191520369a4e40a9a49036c006454800e00682d20ba8326324a9863b380da12c9fbe93a8d42ab98b023158b3a24a8ec6a2c800a14e91a243091fe25e83ba1d98c4a9d69a4114ecd1647b8e4246e8ba1036c0da5b042eb66e902a66d42d3454887a0b482ea1d981b61fd401b0019152389aa564c6804e0ba801a055e582952844e055401b3248bfa14e801a127c2a2127401b5d2973a5cc972a27684160068ed25c9a9be5c2453b2fe96c65ae96b25a991ba34789da955921607b8ec6a0b96a90f3c0960038006454a98232f899a991a5164c68d36112804e0918b3a1d9839e3ee91da24a83ce3ad852a41e973a4bd972a4c8841636a970914ad1525a992ea0c993221eaa2450f3d7365ad85325da439f4c68246036902a5d285325de40db40a96c5025c00e00182720368096960a54a4ab8f8e10d844e9648f860558bea3be8f0a24586361ea91c1055d2ae003ab6a25a8f5a1348539025c762454a98605587f606c80960d7839e09283ce770902a771439f24d9faa438a576428919e0898ed625e424b3fe9c95025cece1f3883e0258909055c762a95815606c824a0d7839e23185320f39d8a06a9dad0f3c52aacd9d950e7c39e24d9faa438a576990919e46688e225e439f7259c8a1589c81092ea560558ece09280963569a16679854248f99cd025c52a688ab3646e836248999c646c8096190424b66e99ae66a99a23a38caa34580f63af415709c887a092839e14c83267608156766439f1a69cdd092da266789a0e48f99caa6fa82e6618ec60f340db00387620018cbe266a6469458d36112844e2ce80da476892a092839e0eb894e14c907a76b494f01382720039cea53f87510e7d1da24a804e0038762454894e231897a46891aa39090a20e78a5668e93da07f9322662494f09c800e45499b64eb87533adaa1e4c887a9092d2ae3b191da24a804e003876221e824a41e9cce53e9c8607e93221059d1a6f7424b01382724549a2666993ca0c9932209999861ea81fe85d40db32f8d362ce899a113844a945a646003876209c8006454a9861fd81b2036875240a894e23185320928326771494f73b84a6725475300381b21d882721d489aa14c824a0c99dc11d4dc9224d8751036c00e001a986454876299187f606c899a113844a09c8ece036883e0928326242d02a693424b820a08609287a920fd02a66e40db6969a4a66dab360c9836282080da18947f721e82d21fd883e14c902a76a483f40a9cdd1fdd02a68d47cf6879a4a14a99b51d4dcea0eb9b311c0c5da400454303daa5668e88c627d99e61c0998a24c854105bcfde05b470314a874a662469b72d99a65cd987a1589ccd121c4865cb408302089e51a0c9365d642b32658d160ac462b1758af1163ceea7ea458ba2a901914ee8aa2bc451b0919695127d6b20bc9765123dcae7848326637448761c999e72682fe72843bf4268e4226f43af07ea71a425839f06cab2d0cdcca635f92210a8cca60a842ff03d89da07e82fe18a9d710bad76a5ad82f25cd42d37369a320bc9da50acc9da47a42a33458326265a6ca14e429f32fa6463579e1272bab3a681426b3128341097c2ea427822703d82a1025c92a25e4007a618005020c7f60f5401b34883723ea826a05040071c08e22001801a4c1967e5df80829608cc21f38b9635797925e196ae0d7976222d82b25c44083001801a59f8e2231397625cb91d25e1829e4c683260209792ac18e225df979638791d25cb967e02596ae0d7a80222d974ea6f9711025c49e9c589068c14083388977e3298bc697b8bd231796ae162892a2539a5e5c4401b0018e22006a58233087ce2e58d5e02092e2) (ReplayFast.packedGroup 6 0x2f681cea0f82deab58796138a6d610fa8ae0b4833e0008f56064878a16e415b12d9d0240a9ca9013def689e853e89a403b17eab6217a402b00e802a10c82b500ec6de147802a01389862638d923668c0a368898a35d87de28b8fca3828f06063847e1fb86ea7f9803a003404724a864222e402ba52802a0038da235d8d9a3f2901a0138c0a2638d0a4af87de36487ee1798aee1ba84366a5403b12e9a9500ac6de00a803a57e851e5628986013a04a4cc86de5978b96388a9862f495de4e595c213b93ed00ecd863688d9a35d8d9210e804e262a4ea00e8e8a2e5a5462f48f0a011403b1b7960240a95a100acd923668da23618d7600a800610e402b1bc804e593963694595de2658d7636186de39f965e323804e261802a00ea4eaa61933205693962db80f68138fe2aa6921e489a55e417826a16546f31b78d2614746df20587d21b7a94a1bc46df3618da236686de35d8d9210e4817164804d1f4c7d20138816862905922dc73200340333348031147cd923668da23618d7614748ab12a98a121fc4c61338835212c362986483f4348e35044ca322938c7d025c09604446973f58d82a89888914dd9fa17d9dfd0c0c5369fc40630e180620e1830221f428f3f083861a5828d20cd90e085985d1fddda276389be76f47cfa46875211b43833949ad5049c1260e045c733285c51dac88e7d48e691d4dc0e5dc81f667a472307d97c11a7e6ae8078022100469b89d87fe89e40334468401008c03200846372459ce9179cd76339447f013884a11f8f0508fc4a208f89c5120cb8a456442b2d79e0908fc37e10aa80612087ea08f8d823e08379171cfbe9f641f3a2a81f10ebcb4a0eb458f15490fd158c79a39d41cf07481cd121c66612142b32cf82b1152c8be471454361aaa6514eeada4754423304842114ac75640244c323d8ea5129e89226c449f3448e490decc120de448f15c8cb1073e942073448729289fd017c572017420b082a5510f3c8321b043bf3bb8e3e11e90190eecc7a2c390150ecc86a25985890e7c37213042ff002a30d0bad5be40995c50b4c98240642a3107849a08e8afa11581c643c429f55481f6ab142633388cde0ce425f24d88aa811424b24d87562369759091c44e2bc4237181a2b506de8aa4ab41ab171a832013416f1618c762e7415708586c5036e8aa0658c7a404401b3bc8b9a2c84007a61800e00680069a782b632baba204d84361138f9209691e22bc80da044c9064758685001c01a003a986001815604481b69528f8e10d844a113a5923e1822608d816e06aaa2263742379608b3a3ee8f8e06d91524c197825ab97624c88916105971236a978506ac00e04481b608992ae3e38f869648ec69608b3a454816e06c81aa0d7aa2256f891643d422744187a906ad99e6819a023ad91f505bd2ae3b191da24a915277e959e67e9d6a1da9322245841635b9d1a7074113454a98604498ce5f698e263798d605b967e12ca98293a8b026329616634416f3ada98606c8b7a2b098ca94582466344113454816e06a82260d7824a09781125e59e1677a9e2293a83262da8eb62c49e0d044c35e092825e34888d6044826212ca4ea350aae62c08b3a24a8ec608d9e027779d7222d92567099202a6f917646d9d2508dc8d632a835e348832646e92164879a8695782362658e1e9e88a0108dcd167599dda9348235098c8d65df931a2da8e1e3458326a028c469a14113235a9865e49e121239de693a8a027828fde044425f5cb9c9a7299cae12ca4ea2da8eb62c09ca23b182b1092e9825cb931aacd9795089d6ae6819a0a680a98293a99f667f8e1e04441ab4549c9e77e978267e9dfe21e921275aa98293a8d220d783267759dee28088b63ea9c1ea6f9d1d05bd15209c816e06c81aa092822672c9e1677a916a7888326265876a09742270d781b2098876a3ad829e235ab3e0d0a6c6089429f2de9c9a2b09ca5098de12acd9cad092ccbe9458d362ce824a7838246788424b32f8d362cea5160d7829e0919ca2acd9e01091c76a06c81fa29f829a1799096338945d06ac1b26679a066829a022de8eb632a83264328ac229f8b2905bdc9e67e9dfe21e921275a8caa0c98416a008c369ea9d1d055c01a0038006454a986389aa56991804e055816e633967e63898ca63498d606c8c8e2dba84d05bc1aa5df97825e196ae4c697960d7816e04441ab091848606c824a06a9e0e0bf9de906ac35e235ab3eacd81aa780424b09199fe67d9a024298b4a3298ab9091d9fa77f9dd61589ded006c00ea61801a9a782b632baba204d84361138f9209691e22bc8096036e9be2aaa82d025c906ab68685006c00ea6180060068096036824606d92ae4b996965a192e259e932259b87aaa2aa939091e986098824612ca98293a8d422c08b3a3b1824a3ad902a64898f60ac9915092d92e63c991e9559911091d69640a9699036d152a618e26a95a6464c696824b996864b8968a25a969a95581123b18e1638a901a2608f661e49665))) (q (q (ReplayFast.packedGroup 6 0x2ac0260dd8fda0ba94f202a936a23584da137851e557a55a54d890652e87ba138a3f102ac1163f68d9e35e80aa3e7411700983763f682ea4ef8d9e13684d235e85f60038f9e0d28cba045a7261108a85045ccba0d28c063358116987aa89045cd8a4af84aa335aa8a0fc8eb29b540ab1258566107837e3018cba7f9834a11583fa0a980a9013c37e0d286ba045873d009c37640c902e013872a25d80260ad965a561800e10e87321d594da50a82ae23e93ea4e482f23e4962d009c37640b804e00387321d881c21d5897625c872a0dd802613592be082958e537942e587843a95689f6aba856224193f255595fe41d84160dc8b421199639082c37613592aeada8ec650094ca39c856208c94c215a94c5070d336ada92f1013c37640b903201381c2561ab6a56341c3013837640b903208281c2ada9525082d02e40c820a596a55a27d93f248c9555082d0320ab83daada93ea48c8625013c37640b903213484de01394de52a94da476892a52c800e082851e52b87ba10c934e1259606a23940110ccc9e0f591a692d884a3e494cd082d4b23ee93a6aa285320f2934d013c20a013837610c800e181893240b903211f93ea4fc82d21648fba3b193d2aa283ca4cf88c6327897a46791a246b91324628e4249486c6098821a07fa56e4f292ea2ce81d22b98f92264a88a4f6447f24c8532105847e59682d23bb8ec61f6961d11fd1da4ab89663b183ca9fa84b608585924df44330828932013837640b903207093ae54982d210585920038ec641094fd082c04e0dd94ea40b90324ed9586563820a25085920f2956e4d8821623191ca25e420b25991da563404f0dd902e40c820a53a958611f958e226893a3ee800e16594ea1348cd212591de5038512139804d082c51e107837640b903213684be24c84324b781c2027935654994e632783624ab859222b800e3b194fe181897a000919e4698d0a44c9a8692d8f9229e86c21b18b1e3a483c2541851614481fe082443314784320dd902e40c84da1ee95561898fba164800e54f86063e4954213b96064d6ab6e30a8b5e12692fd13bc4da000800e13484d6362940a23084e68d2a3428ca88fe3fd879e0fca35615c9fe910cc4320dd902e40c84ee53a958611f958e24e85125039606165d36232783d6469a4b62128f9255d44ef0dd84ee24c851e40c800e181891a46391a216583d618945970dd800e13684d2137a346139a3d2147902e0f5955650292ae164879a3d6953e4bf8b5e8fe44ef24c851e027935653988ae0038606169897910cc4da13584de8e7843213894e910cc4da13784d68e78432138847f147952d10cc89a24e8836997a7390ddc006544847e13584de55f837659484ee5518fd214793e2190895a5348432222853e4e288ee508957e190895a534851e4f884da134804200d902aa0b96460038eee18184e6583826e085a19d14fc8b614c443311f8006544957e13b9546190851e4f884320e1885a4e285321ca8439147cfd213584de257839622444ef0038006544957e1ee88120dd847e10c84d2137851e13b94222408621147c006544957e1ee88120dd965211f843213684d2137884e241851e5348732181a3d1147d9bea0093e113bd65213b879240a964513bc72a55f892e1ee881210c84da13794d2181a6968fc891a241896617691924658496159916648181de1b18ec64aaab0a4044377001957e544847e10c84da13784ee4e28a721ee800e14f942223e8376147a3f114fc4da13484de1d584e68d7a346147d10618194d113bc47e001951213b957e13684de003851e4f882ae1c794d255186061eea2b1147c51e55f44ef0e8957e13b851e12693e1147c2f23e4962513bd1da24a932a12e82ae1c7957e53495461d287ba0f5919e462891a138c60600344b756185324e4447f00195b510cc89a10c954510ec4da1348b92003443323288c659483ca4e2437700184da13484de003957e1ee884d0adc1c20019cfd09ac4aa06341c300a9cae547902e74192aead59cae40b9d063e49cf64ab81c273a8dca72b902e741826a1c787ea027988618988ae0d88d0e0ad83123a542b700a826a107951ea0182b6126959611542b772b826a027988640b9d061c7862622b91da24a81c25d18a5e0dd426b00a9cae40b9d06476892a4ab81c254799b6259826a6218f920f88f8e3e19cf612a9b6e379974509ac02a66d9cae72481c26faa9f64389206436918e105902e74191da25992ae3b1892a3ee951e00392ca09287322469aa29fa86c21ed88f2085850e3e1888a2788635070c02a72b951e40b9322741414b12d84aa0529512027818f00a83e2056c02a7d1414b12d9d020569cfe72a809e66c92be0039c8e739841624d814a73089da0638cd6aa29012287aa823b19be6a2b9a8e08586c644d913e463920a249418f12d9cc24af9ce602783120d283461149cf20639cd695581c23b18e1638a82d23d9878e6a7418f2f3a82a2b9414b12d815a73f809e0039512333814a) (ReplayFast.packedGroup 6 0x24d814664b92ae4768f92256991e618800601e820600384361cc83b2181836a212845e000835a0858d0a6448a822c6990231f8b6633298f1081d8de630814664b800601e91da25698624ab84164e48197230981e29198f21aa991205ecf023be8569051d8de630893610585f6232807a12ca9be5a589ee3cd9861041e6baa218de27d4408f11284522a186d21a9403b051a3b214b803900bc00e3f0a50223d8386353840a02383460cfa6ae114a5ce130838e222802e1ab868a16f85162bc408f334838623d8d4ea67808d01ec07a003408f9a4828d01ec07aa6f819501ec07a694819666f9e1a1899dca24b82b601e9a5206582ae2589e8a241a66a2bf407b189807a64982b67869dcaa0082f220a407b01e9e721898372065867a78696460ad808e79781065ef84aa10b9e8a3eaaade7119dca79090129388c7a33591720d38312390a72a79f410778682b622683721d88105023de1a0ad889a0dc808e041c84a772408f0659e1a1ca8762ab897be05184aa090aafd01ec6260dc9e1a24f807a5ef876207e846e95d919e0f582b501ec6260239e1a79782b622696461099e7e2fe8372348964210b9e8a3ea8c8e772a4e21eea77a05e917245f861633790064588e424118c1a041880a27789da01e8dc2141408f2ba86260dc8d227869646590964a2a7842e7a288b23ea9dca0ad857e938a77a05e81de081821245c917e99786163378cee4018e424ac808e79f8c8e3088c1a4119b520c7832a2688de9023c4aa179834ea9f808e11083de2f882dd10bc4aa591845a063408324e8081065c2b610b9a52159819510bde1a0ad9dcaa949c5e24c842e7a288ca06588826498416a0b85b212a845e41897bd16cc45a0ec9e1aa949dca2209926717860616c881621387a1220c5320ad484f7869dca717860605182b610b81967a288ee9bbaa8298788ca804ab0679083469038a16a0aa405205c45a0ec9e1a7729c5e181aa528ab45b3786aa52213456778688169aa419710b9e8a786aa5271786263ea893a77286061eea77a2469a52464881645da62216c835a64981960a087aa99aa3d110bc42e4169e1a717842e6948942159442f476871e24a842d159cfc2786aa527179dca181888214c99260e188f60a797be22a84aa6b887a22399086230a3610a7c4160a7442f786aa52717862610b992615981de7728fba18187ba2469196481a7d21b1442f78683a210b8f9279f48831c79a51218c272213c7aa8ab484b24d90e641448172059dc920ade7e3e49e89205c49664988c6126891e717893225e919e462800e181891a1eea716189442f717893a649832677287ba0038606246919245992a90a0c0260df8496107822e10b85860a085ba2189bfe0144807002a28d1fbcc52002a28e201908d1f7c2321ff826d05ac8020dd866a05a451f3aa851d00ac02a56547db00a8f2508fc02a08f42a300a82a10e3c02a0e347d300a8be51e2c02a9d7477700a87751e0c02a43c473f00a8e311bcc02a69d46eb00a8bb91b7c02aa1b46cb00aa6491aec02a245428300a82811a6c02a6fc43e300a83e1190c02aa7b463700aab29188c02a220434f00a834d17fc02aa20442700a8425047c02a047435300a835117bc02a49c45e700a89c90e2c02a0e245bb00a92b9169c02a4c8459700a9b6d15ec02a9e4456f00a8d5115ac02a20a456300a9a81155c02a949451f00a8da5014c02a01445171bd854513bc89e2349d2d137ccb622788c2233988d135eb1a7789e062d49e190f1c4d60f18699135e1ea87b87fa87644bf1b28ace6b344b7a9d963e5e34487294855511fc19a461863110ed08a8b4443310c843a1ff8486886443b300a10110cca42193865a1ffa11d0feca3a0fc87fe0f243f390fa13e192a3fd0f2ca4288a43771f1a43e197a13d0bac8028be42a7a0ea9a906ac1aa21a426f87fa20e196a07508cc2322008806a3086568fc423317f865688887fa887420b082845208c826e19a9072848426f90f87fa91442331978bd5082cbde2f241c37c689ea7a9416b198a11d058d1e299f41178e6866683840ab8f7a10d012c1d61e08ae5010c00a8c8403700a822e10b8351009c02600d95c653c8376349804254d955e02a93be0128566077a50a24a84960df8cd21ee8d9613484d636284de66f92ae52e8ec60458162505960623e816a17b856e56f8f0e97d930658f8b16178a435058c7ba227a0d214483e68cc8836800857a44e9179045d4ba125837e13684d2674a4f615b800e505879e1cb404b009811656b80aa4ef804254d94f255787ba00d95c613684de4da804a0c9a21e0ab84e252e411700980363e495c502ac026010803657194f255795361ee845a13684d213791da2599106a25800d010c0265578026010851e4ef4043009803657184169b9802600d95c60f28f92009936a0dd94f2a6395ad00dc0260dd84da01080363f682ea02a93be17d811627d8fd255794ba9d895a609b8216058800d045c02602a93be53c9536a00955d)) (q (ReplayFast.packedGroup 6 0x49d850a499a57e079891a1f2904d03fc0fe2418fda39e819609da15684985c216ba0ce05ba0f1065e1c287385c216ba1a286a816f36da6e237b912903fe1ca09da14100dc006004801a5d09caa0ad877a02798821228a7624a835a31d839671c814625e91a692d8342730803603580e203c9a9e60c80db40a9d01035c006004809e62083c21118c92740804b3e49cf100dc0120019caa02798820069742122892a0ad877a29d8396051897a469a4b6107804a00d80e22ec404b009804a07581ca1e0404b0018a760068c6e1078bee94c868e0039a9609587a900dc012001801a5d0827a006848a25887a9006c0060049caa126801a0ad902a740800e0ab886e00adc8e3519be5006c006004809e006abda0e58146009849a9f2802a0d6988206580369c49cd673c9ce60128bda73089960cd80e203f82da1e69a9d012c01205180060b982de1e5879a0389be623f8dda035401b08e80120019c8e6f9849a003886e3514013004801a0e3804a71f800e0279cb240982b69c5a55a71b85422419bda251860605b972e036844e2eda55a6f6a402841847a06ca1b2727a63a09140db036a2b505bc49a21ba2b5046c41e4788d0a31b8c6a2afabd5006c01271f804a72c845a17d800e0069bda0ec8d45006c0120129cb240982b671f8a1e31789f671b9a620038c9a050a576490801a5cb92beaba9ca20869c9d006c92a0048f96727801a728a8da0469ca67268136023877d018ccd223d8d4e102a99e0cf8061012c012066804a10580263ed82b63e49ca605b8d0e32191da24a80261198d2e0dc924271ba5760f6846a6f68f8e3e182161ae9ca105bc0122d69ca200480262ce8b7e2dc8b8a7269c9e5cb8cca2a08baa08a8422a1189b6014404b00382060e3819a0048026107809e12682360ad804a7278b723ad92ae0ab80da3e49bda3e38f861818596a4e80029098d0a0b2a41a4ad8455012c0120a39c9a33282360e3809e0038206126841e06680263e481d205ba7c62f092b63ee92ae0ab80da3729bda12986060128e0600087750a3c2360ad80120e3809e61c8c9e0038206126841e0668d1a0a39c9e05b9ca227691da4ab82ae1c780da3e4892a3b19bda71b9ca618183622fe80023428a7a2c791fe480920e46390ae45083520f389190a3c41e13a9ca21618c6e94c83f1081c00e0e38012107972e06691da4ab82ae1c7892aa2a9bda18187360008d0a08d82b60898b8a8f882062c2824707f9ca108dc0263ed419b0049c7d03ac24630b40130a380ea3e6802617f902e066838e3e49c96003857a0b49012a97869a3179c7a04d825e0239aa630c87923dd8f660048af21a98eae10d825903ac19a109838e40b80ea4af85929d8974a73e9c9631c8fd2105911e71e839e73740eb0668426003838e40b802603a886673e9c9673b8416a36974aaba82d26fbab523b1873274640eb06684260e3902e00980ea27d8fb67259cee7379bee105849d03aea8a3ee9cfa7259cee73780ea71e419b009819a40c8fb60ad419b027819a9c58539066c09e066902e08d974a40c82b66229cfa003a7169569c960ed876271e923e0da9cca2dd8b5e7378ab673b423740b809e126a00616d853a2419bee725800e21b8235066c19a00d828d066d02e3e4974a06682f63f4903269e82b50bdd02e3e4974a06682f673b8b5e00989620e2844a0019c960279c7a14e890624ba496698a865066d02e0278f926fb819a10ba6aa14e89068ad84e2725442f3e4902e6fb819a10b828d066c41e066825910bc44e1d2902e0278f926228026003a71617f9c961819c7a14e890611ea1b248fa10609f81fe732a40a2e99ced109c38e250893629a89f66f543f34ab80263c085690f7cfd20e180265818cd223d92ae27da5f63b6896e149869e3a6438f00199b2009999e40c902e0ad8fb666e43531ce87666f642ab36b8dee15c8e350a8ceaa18f428f40c82b5090e87a3e7422f1268455084e3d20fc865a84741c736c8a161234037126803611480262be81c61e082aa0a8800e18c81f313c8c2d00dc49a1078456009849a00d8c7a15e9011065c41e126822e009a7c606583522a2a63d065c49a0748bce06590ee0bb4197003879a1e5a63e066849a107a7c6abd81d22a141470018e0e72a4107003800601e81465fc98de4e498c20659862a75860624c8106126a00621b86260ad889a1ee891a464919645d920620d851240b981e64b92ae3b186c6077abda9f2830600aa3d28fc85c2a26410705197f263798c201e81966188932181a9d610796961ea81f208181de07f9912041a2ae000844e9aea0fe06c9901041d1e2a2a81062cb42071ad8206aeb9eca4b042078f6a69a86b41f325781f28f6419705197f263782ae40b992d051d8de051800601e4147051845a40b992e47689664e485a5051c2b6051992e637800640b8079051c14663793924aba54a476807a25698c2618841606591da256845a00387320ec86068ada2ae23c87a1051d8de3f4845a6308416) (ReplayFast.packedGroup 6 0x178a2f605f9ede735a6ba73940d76bca1e5031c006004802a00d9caa2038e7a7308c8a039974239c82b61de8e66394801a66c9c7224f8c162fe88960279882334844a0d1845204989ce03184060c180d615380de8b5870e09e40d70dc88963489fd2035a0968a9a29e09d8a06207a571035c372348881a209a2ee8288a0609da571031c0060049caa11280e65d0802a00d880e39c82b61de9c72a4385e28a687e6310408700480060398036225802a027988233483863f0808639c8e6e035844a0d1945a057a9e2031888a2948c7d035c00600480e65d0802a0218e726a78e6e73080fa39180da3f0809e62083863058e1600d88963349146100844e175a3c20358f5e2b984f673540d700d88960048006027988200a8cd21009caa03997426a7876e7309ede880a23a88d92da31f855a26589fa8849cd615188761c4a5c1021c012001809e62083863058e160398036225802a33482b60219146100844e038a3c203c80ee00d8896004800602798820e1802a3348402039974272a82b61deaa8628f8e4e0359ede3a040d7004800602798820e180e600d88961c587ad021c00600480e65d082b63058036225802a02798823348026112845251680e28f080f2021812a296856e13e9cd62de8575021c012001809e620802a33480362259caa112945a17580e203997420ad877a2048e160068fda66c9cc2021855217885be03588ea8a6a2721af8d49021c012001809e620802a3348036225844a51683860398e86021869503cc2b638580e600a80120018e6203bdcc2aafa2f673540e70048006027814a620403700d80e60ad40370048006027988200a801a66c9caa00d814a4769c8e5d0892a105884a117837207d9c720f69be5027c012001801a66c9caa0e8809e05180ee0ad80361a09c8d03bc012001801a66c9caa02783a2051802a0039c8e1a08732ada9be5027c09e039c23600a409f004800600699b272a809e6f9894200a8fc2009874e7239faa1a0841600392ae43690e2225a8ae3b1918e481891a1b0a7ea1ed850e0858f862229ce62788595027c3da00a4037001801272a8766003402b004800672a9d0200a80120019d0200d9c72027988227d9be672380120019caa238801a66c88b61a040db004800600699b272a8936723409f027919e95d8012001803671c801200189f66f98012001801a66c814a7238b325d0409f004800600d9c720e19d0200699b272a809e22588de035800e0529c8e5d0876227d8fd2aa5a8ae0a740d7004800600699b272a8942aa5409f00680060049caa003814a10997165d040370048006740801a66c9caa24f88b200d9882027897a003814a1d89741027c0120019caa00699b20dc809d00dc0120019caa00699b20dc8036027d19e95d809d00dc0120019d0200699b272a893e035854a14388b225e800e72387567ea9a9e437a4b600d40d7004800672a801a66c837245f8822027d05272340370048006740844603888120e8890600d872a00685ea17e8e5eaa2aafa3178fc60904037004800672a801a66c824e723402b40a82b5006c0120019caa00d82b603680060049caa003801a5d080360ad877a00a92ae47682ae1c2847aa2b886100de716004800671c9caa723892e027814600a8026003a55a6f9abaea2b8fb635189069a6a40100ac012027802a9c5814500ac012001802a0669c7100ac00e004800600d841e0358a7631ba55a4b08029035c006004801a5d09caa0279882723876248f9cc22048036009a55a0ef8fb66f9a8ae739890607fa1b27b3847d00dc012001809e0ad819a71c814600d80e272380120019caa02798820d8801a5d0877a0354037004800672a809e62082b60669c720d8814600697421de803672380d724b897a469a4b60354037004800672a809e620801a5d080f26a780f673080ee00d844e11282b61de9c8e0669c7224b836225e80fe03991a611da4b69818e927408c9205b9cf2065a861039c006004819a0399c71066c396257abd5039c0120019caa0279882006974203c9a9e03d9cc203b803611382b61de881224b897a467913203f847603980da05bc012001809e620801a5d080f26a780f673082b63328e7a066816d039c0120019caa24b809e620801a5d080f673080e603b803611282b61de951654382760659cd6944877e7399cf20c689626f98eca1b1860618681bd065c1b2003416f004800672a809e620801a5d080f26a780f67308e7a3f682b61de892e25e91aa428829a05b8196853419b00480062ce8b624339ce5065c0120019caa0279882006974203c9a9e03d9cc239e8cca3f680ee0ad877a107816e7b0a12e17185c216ba0da83d8196962a16a1bba7fe3eea771065cdbe859416f004800672a801a5d0877a24b897a468912e467918a997816e36d8dae19d800d05bc0120019caa24b81960279882006974203c80e603d80ee545950e38e926a05b884220d8fae1f2896235990366f9841a18741973ec8dee210416f37b926a)))) (q (q (q (ReplayFast.packedGroup 6 0xd39dbea799d8e955a49e768408710f84521a18af20fa8f5a01b4083001800e1d882720069d0e00f845a0048fd20f8a9bea0b9dcea8e87523b188ca40a845e25e807a33d919e9d8a5766a19db201ce9fe11b403f004800601c98be231835e0069d0e116800ea6faa3a703873225e919e469a57692d87ceacc90ba76c9dbe4af8f9200f807901cd03240b801a00480726309dd218988c600391da3e4a9be24a9dc270490ba1cc945501cd02e0068072ada89f6745407311682d20118eee08d902e00498c67059dba0d788c60038732439ab31006c00e02180820068012226837224f88121168fba47692aeaa289663b18f0a3e480ae02f87ba105884a050825e1d990da43790e2041918e92d91769908c9e81582f29748316246892221fa4e220d832279a963202c861233c8c463ec904e2c1911201c40bf116808202180ae2048fbaaa28f9247689664ab8f0a3b1801a004889a24f8d2a3218d0e40c810676d90ba3e9832642f90c292d8cf66a18e42469924a2c78c1e380a4c676489926af8b3a3bd40af0098269021c082004889a204845a02180ae02ec7963bc8026aa28c5e31e8c6a3f1a66a3d98dc63e781360d3890602e40af021893e204845a00989661b7858a027c2fe375844e2b440870278086006902e004889a0dc90327199dd21cc8849027c01a40b801224f8ce233786ce9328766436918e3a89dd1021c09e006902e004837224f80ae02180be077aaee43690de438a5764639176990919e0f58766ae39dd21ee8416248a4e233c8fa23118f1e40440bf0069032020801a40b8012226837279e9dd221281421ca8772437a576053917649082e29389e6630f821902bd02e3259032ae38b4e92e9dd1027c01a40b80120dc8f0a40c90123e880ae7744087006902e40c9e49020c01a40b8012226837224f8812116808621283d61b3919e46b8ce295d9252abb81de0279032020ab7a4a480be3ee91da4abaa8a3d4896502fddd27059d969439db9027c01a00480860dc889a212902e00990325de8fb65dd4087006902e11687621d9808602797c63e4851a4c6409f00184ba1d88732204801202780be241977a99a821d02fcfbaaa2409f5a6ab6a59b40871d987621cc801a40b802602197c6169971d021c762006902e0dc80120218e1a28780be5de4087ada960614a406f12a80260f483e60b782ba31980d234281922a2856d00dcbceab5401b021809e006893e004800601b80d65dc87620f586ce467840e95daaee07781fa00d9db1035c0122268372001884aa0087625f0406f021809e00680122268372001aaea01e876601b40c7074aaf69f8a6b69f1409f0068006027876601eab6a1168006027876601e87621ca801a004889a2048ef2aa2aa6a3d98c5e31e8fc637187ea3e7813602e89064b39772a0097c102ec0122e4820a0588599027c0122268372212809e021801a19e893e204845a00480260019dce768977240a83ae01e83d61b39c4676caa8a46791a2103aa6a3f3a5763908d0aabb8a8e077862294387f5027c08600680122268812348845a00980060279dce40a807a3bcaa8a4af87963d98f6a31e8fc676c8e163718bda3e79d8e0d38ca2276890662f9b527d281ee4ac409f48c8011021c01a00985a500dcf0aa21401b006803624f845a00991da11380860ec86de3758ad1021c0122268372001807aa94806f212803f40a9dcd00dc812116896500ad02a01e401b204845a2598012226893e204801a47680b9006c93e2048006006802a4769c621cc8adea27a3da00fa43100ac012a008fda0068012226893e2048006703901a0ee873202090163b1a4465dc8cd640a83e64b38312114807aa8f82ee76fa83e2f3882d006c012226893e20491da00689028bf401b476872a204845a00480060ec83920ee90163179afe114801a00a9c0e020977240a879a01e402b24f80121eea77a1b9a13a19485c289d401b20480067189dcea27a695004c006004802a02798823348036225801a97d404b102844a100401b001801200a804a385800600480e65d09caa0068036225802a027988233499b230580860c480c60ad8e7239b9a9e2039cc21db838635380da03e8c8a100844e175a3c201b80d605f9ce600387467358b6e26581b228aa7021d640d700180120399742006809e66c9516543836e0d9832e42c81e240d841211a90e24288292069800d031c0860c4800600480e60068036225802a027988233499b20098f12031835a0dc91461009c7211385d63e3800e08981aa2bc40c7003800600480e65d09caa006802a66c802672390524388fba40492063b185a6ae59be5021c00600480e65d09caa00d889600a809e6208cd2021880e39c8e7a0ad877a03180d610d80de1008c6e0388006004809e620802a44183b9038c2b6001801203997427308b8672a877a88f8bf29ae8bf5037c0060049caa027988200d889600680e6021880e5d0802a39c82b61de80c6035843639e9cc232299b271c837238580e2) (ReplayFast.packedGroup 6 0xa9ab5021e9be009801a008902e40c862699a845aaa28fce3179a62003801204d8622023808622588c225d8bca1e49ab5021e9be116801a008902e00f9032189aa8a31c8ef2003841624d80ba5d7876211781de07e8f2d018df0e00e404b25d849100ecc528c2816210e402b2308369008c03aa6f800e001806201e8766012802200a803e105893661786064ab8ec6020990e20c8085020d2ae01bc02605e4063012800e00a802200f8006018806e164985e181841624d845a643883202080871b1913644f918e208833a33c80e5020cec60b4406f27d8039018c026001872a1d5873260686ea617404b003802a00f8012009800614c82f214f824a1ca8f921d99c526b786ea01e4023008803b00a845a009815900bc5a6259402300b895a00a803623d83863f08cd2008888a030803aa3ca5f500ec0360e18fc223d803a2224023807802600b802a00d8fc23348a5264c8872008813a155838605488f61f8883a37e85ee94c89f9008e01e0cf8d4e12a803623d8cd20088a3e97d403b16f883900dc8f60e18cd2012402f0e1802a23d8fc222384c200b830e00d402f003803e00a84c2294838623d8fc222380723348936001807a1d9803a14b802e112843612a84021a28076034403b1308a520e188f63f0888e334803a1a2876a1a480629ab8d4d018c00e1308a520e188f63f0888e01c844a10d829604380d100ec4aa01840373f0a502477931ea3c402b003801200e88ca00f841624d801a0018036021808200a806e14f8732412845a5d596923f483b29d897a6099821686ba1b223b879d00ac03a0018029020c03a001802a021808102fc03e105893600490da438912e4638e42ab09206246861e098831e0ca86c613388023068202083866e19c897e36e80162ac92863ae408700f801200e801a009800602f80860bc853e40a807a0319c526fe857aa0b40c7116800600e801240a807a23280b902fc01200e8036232845a00184aa40a807a02e83b230a408700f801200e88ca105893600680066278086617873211788324af8029021c00627d808601e403700e800600d8029021d02a00e403700f860600e803601b808300f801200e88ca1058936006802600189f62878ef25d58c723f3876225e845e46881de07e8e42751a14a943abc60209d3618889be753406f3c4803e00488ca105893611680065c6876211790620b4403700f8606004845a009800600d84aa02f985e0b482f2035403700f8606180801200e88ca006845a036868202e8f1200980066fe985e3f482d20e18ec6711834e7148036710a55670ea6ee3338bda1f481ce07aa69210f806d00dc1d200d80c62f380868d9a7c5036c03e1818602001872a19380be6a380da0748ad9036c00671080da9599c39036cf12001845a0b49c463b180260ac80d715e9c5102fc03a00488ca11680bba6f80b9020c006a6f9d4100ec03e006800675780be00e992a1a0800e1cca9be718403b0038006038807a00f80de718860600e80260069d5e0e180da0d39e8203580be1168fd240483b23b1800203b87a223b8742aa09e46ac1831210f845221780f29038a7a9908f463cc80821b59e6103cc0060069d5e03680d6aa088ee0379c6200f860600e841624d802643891960ce891a33c87b60399e760e68a9103bc60600480068f588ee6b9a5961cb40e300180de718803e181803a036801a757841624d80e243891960ce8cf2a0b92be3b19e76039c21611c86c6312913e4828b05038c006718845a48182d24af8ec60559e75037c006006a9be757403b001803a22d9c6100ec0060069d5e03680d6003872a00187566b988ee00e40db00197c2036876200340db001803e24d841602f97c24129c620069d5e037845d035c00e02f80060069d5e00f841624d80d671880da01e87661a0845e64a84aa5f080df07ea83279d40db00180d6718801a27d9d5d035c03e02f80061058936004853e1cc992a11784aa1c840d3a818af102fc97600180122309ae6231992a0069d5e9cd9c623f48386225803e105893611680264048ade0ec8ec60a7a7ea5f081de08584aaaa09e76114833e0d1819e04740839ae803679d83a601e4073113922900fc01a01c803e020902e7454083006803e01c80263ed872500fc07200f845a02080ae9408dc600991da24a92ae3b190320f797763e186ba1189db5020c0720208fd2116902e40c977a774901227da7623b180461189db9020c03e12a8fd200f838601c802640b90327749012003834e27da762a2a9dc67059dba32182169958b422d39daa76581d2a79a5ce2a140730018082113844a00f84aa003801a743838611680727738ee233488f60f6a50208984020ec862901cc00600488ca00a801a0019d0e3f4800e00f808212a97721d8845a27da762a0baa3a1d49db23b1897a117919e33da5766a18071020c00600f801a743845a00480825dc8fd20f8a9bea0b9dce0ec8ec6232902a01ea76276c80be003a5ce02140bf0019dce0098386)) (q (ReplayFast.packedGroup 6 0x2b840e71139a95035c1ca01440c315b8cd204940ab13680f9028c64216e8dde0df84a293087da211823d015ccea42d403b03989d500cc05600c803a225a5ca00784f2004a5ce45583fa0a892ad022df761ff9eed015c03200e8896972801e13c801297391560fe80aa028403303c8102972801e215803a225a596154808a004a5ce13480c2043805616a86fe00c80d604188a2231a05a424405700e8896040a5ca965808a015410f040803a225a5ca022801e96586321bd805701585f9040c03a02aa5ca00780a314e8c3a02840ab972801e215889696580aa9af89f218e8136a1040ab972801e18c86f602a40f300e84f2004a5ce375915610c40ab972801e215889618fa84230e81369fc8539015cdd61348f863fa80fa404403b00ea5ca0079156015863e0a891e2363a6f604d92ae9db4057965811e17485a2154a5ca02280569f884f202a80f2084a3de043865a0458dba2aca3e68038dee1608f322858101043e7e213c80f28f7897e133a59604785d21688552972808a015801297383ca8faa02a8eea4620be817628580b237b8db2046904e25287c2499860e48b40ab02a8666192810e0a2a01902ac12a3d080a904ae11a7eba15e83ea16619f8a1636c8dee3d2883d02ac64e04580aa8459f9e03387a6071411f13c80fe00e8d0a13c91e228e40ff7ad8bbe7e140c31ba8e727fc8f65028e84218f403f315912500ec03a03f830a340a596107803e486a8b2a108f6604d8bae1748c5e9fcaa8900fc4f2047403b03fa5ca34180a2022a7e213ca596001a5ce375841e00e8c3aa108f9e4868f7a28e85a217488ee00f84364489012405827a1c6896500fc41e001843600fa84a04f403f030901500ec0fe340803a0c2a596168890604a81363188ec2972a5ce04a89ba34180a2241a59617485a2107808a13c800637584d210d80c206a803d030c2da17c8be20308b16260412b13ca842486811f10d8ad9043c64a8f7a42a8e9810e806411b9658552972808a9f884f203ca02a916a3ba91880b29688db2285894903fe59613480fe23c841e056410f3d281c503fcd0200ec43600e40fb37d851d03dc0f22bc9eaea2c92ad03ce7e284aa13236ea5ca0229fa2973a082015a596154801203c85d2168a12e8398a163cc80b20aa926e49d91be41ba74d03ce5ce820801284887fe455a11d03bcb0a90640e716384bd038d1d22329699037eaf601d8401036e5364ab40d703580da914a43e1ffa245036c0da03787fe8928f1689040df9138f1691540db9108f1690e40d70358f223cea26292387fe92940d792a80d61ffa25e3caa265035e48a3caa491034c41e08b40c3a8b8bf501ec07a03084b501ec0d25e38b7a01e40d32dd8b725e440c303480c22c9848277e40c3030842a5e440d301e9df62c980c1031c00664e801a6b140c30309e062d8978d030cb8a2d6978502ec00603080c602b8b4602e40c7a7a8b5a77b40c301ea9ea77e40bf00184d600680be01e9a1e2d39a4102fc00602f80ba2d49a1902fcb7e2d69a1102ec00668f801a78140af0019a2e0069df5027c00e002808613f809700481622949ef67b488027c24087003800a1b692ae96c8186110801202580860f18092a6e4097294aa05021c5da1b6aa0a407899e241406f018a35619aa115018c656196a0d9012e40e928865a853403f12e8ad900ac01a001802a9c5802100ac02a003806e00f890612599be0a087aa07c8ad900fc06e018849666f82821ea804a00f8b91018c06eab6803e018406f04689622ed4063ab680961138c5100fc41e00984f29728dd6973822e007873e1ea863228e402b0068006008c02240c902a6954023006800601e902e696401b004800600f8936105802200a801a3f49032003901221a8ec6018a76201b8a1a18187329fa853207d810644884aa351406f0068fd2404806e018c0260188fb6018801a3f490123b1802240c802a00f893611680123e480867128cfa11882f25c780ae0414087018801a3f490123b1800e008903200f841624d845a00486061cca7ea14c81f6085810602b97a9018c01a3f490123b1800e008902e00a803e105893600180622868e56ae340630068fd24048ec600a800e21a802240c902e00f841624d801200980063b98eda018872a14c862202198666458a0a648860602f81ad021c72a003841602186060278d45021c00e0049c4e118972212a879a0029a9296584e68a340630068fd24048ec600a800e21a802240b803e24d808602e89761d587323869a9212a88ee01840bb00380ba71384625c884aa12440bb10586068ab809f9fa84aa07d82165eb40870068fd24048ec6003802240b802a00f841624d80120218532619904264540870068fd2404800e008902e00a803e00480261cc98660bc857a716401b008801a1c9845a00f802a24d8966009800e0b4a8aa02786dd00ae9be008801a1c9ab6aa6f802200f8936006845a004902e40c8626aa28ef23f180867558f9e3718f663d8872a1e48b3a) (ReplayFast.packedGroup 6 0x39c0122359026043403f004803e137403b00180de01c813e1a180261e68fb600e40df113845201c87ee00440db01c8012a838232021826e1a187fea2640530018a1a181805275f902675d40c30af80f102ac8fe00d890101cc07200340a3a28abce40540977a89ea62009eb101de066817880281a407301ca8b64528072a2d92ae2ed4073025803201c91e22178c6a01daa6a40587062ed409700c8072004809602881c24788d0a10d86a5028c16a0a9409780791e21084073114844e00c8095019cc5e5bb405375e860670b403fa6f87a100dc03600f8cd2028838623d80de014807229480662ff403700f80a20148f7e01c803603c82ce6ac40a399a80530148dd600f8501026e07a82e880283a4053003809a113809a00f805203c8bfe01d8436a81409b00f805203c86a600f805203c802630b85a6a4a407707091f219a866203d405301d88f6334802647685a601440932ff80120008452191880204a4077009807633484aa028818d01dc23601d80264768036024849600b4093334802602a407700f807600480f21d78bca114803e00980fa06d8bfd014c0a2259403f014809223e83f610d803e03980260368569014ccd20148fba0264053003818a0248222009813a155815203988fa004856a3e180c22f2a9aea838102014864e316800206040c333487ea1fc8b8e3f08a8e0de409323e8cd2009844a02480ab00d90d605640930308cd23ee91020248e6611480aa2ff40c300988fa11280c210f8cd2057809a3e38155057c02623e844a03080e6334856a2a58635055cc6a00987d61bc414f1b286de1ea414b0baa1f5043c00604341470008aa27b1414313c8012001879a02181320ba908d04fc4ba2a1413312e8805045c7fa1ff8115031c4aa031412f0d28cba179a725013c496107804e096412b7c7864e7c6412725988ba2b4411f693801a7854067478806503fc7dea2640ab40480fe1e180a9046c4aa0d18131045c26e1128a85043d8da00697ed042c01a3b340e300491d223180e1040cbca040aa0e16687c619987fea6a4103197866285487fa0dd405b1be810219a8059008ca860018bfe1e3801a01584ba23e8021040e0d6858865684440ff43e901103ec00e973845200480062ff91e203e84e6169910d03ec452070885d03cc79e01587b1035c45203540e733488fa0e040cf460800d031d79612584ae5ab85f65e340b314d9df5027c09e23088ca2269ab5027c4ee6b388a66aa4043010800a148828686640638d580628e5408fafb8b82ac840671218aed015c09e00487961e48ef2019ab6aa97808e02c84ee95680ce3178c7a31c80c65e2a5aa01daaf613f8a6e10080567e940c7004809e003ab6a3bcaa5e02c84ee139808e1e48066039a0c902ccef2a97ab6a02780121e49ace6aaa55a64da8026ae408f0688ef2003aa5e1e480660048a1e4068fc61b487ea9658686a2687fa1ff808e09b409f02780c600480b2230800e1e48ef2019901a1b48685039c44e89e40cf3bcaa5eaa2409f031800e00480b21398452113809e8a340c71e4a59502cc79202ca55a03140b369889620068792ada902e64f40673bcaa5eada8901016e352196a0d5012c6860128a3a016a7de331405b01680fe28e868601980b2196a3a2167850235a862e3dba1b102cc6b283b406701680fe019897e36b86861318dee02c80ce03e855e20480e68418e9e182801296180f284d40e701680fe15c8a160398f320aa40ff1a180fe196a7e290140ff1a1a7e285140fb445923644291be28585823ad82a9016ca3a1a1a41285484ca05d80129f7a7e2331a49a285805a25f8db2965a5ce154859e896a3ce02c80fa442894a46f831e24340fb02c8dee132855e4998812183a58691d80f31ef87c29fe40e7285926e49d91be41b858206c8109029c4d237586c9026c5e21c0409317580a5022c4f20018c6e3158c6631a8092301a5e60228cfe2b8887a02680e62fd82ba2f88b360248c06979809a33f8ae22f884d23038dd616540e73018cfe2b8887a0268c6a3d69011026c2527ae9ec62a99ebd022ca5296d809a7e180129738089026c6b296d8c063048c6e31580e6026a7de17240e79f784f233f8c06024a5e62b8a5b600f8c6a31b888a301809297980125e280e67de9eb67a69ee27e08ab2285832663940e703988a203e80f27ac40fb1ff881a7b540f330180929799f6a7a59f722ac8a1663940e7301809297980e603c83261ff903e7da40f330180929799ee67ba9e8e2ac8a1674c40e730180929799eba7a8832640f40d71138085024e7e20628091029c5ce40040933158c6629b8dce29980e6035809231b800e97ca5de2eb80a639ea52e03f86e214e40e73038c063198c5602680e629babc23738e7a3e740e73048c060268356054aaf5035cc66315a7de5e28a6d024cc663158092917a7de29b40933198c56024833229b40930248c6631585d629882c2003aa0203940931348c1231580f202484fe6df8dce04b80d503cccfe))) (q (q (ReplayFast.packedGroup 5 0x1b8dae01f401701c801619480bd005c4ce09b80620be806a005865a8cfa1a67fe827e1a8805d006c5da0b383ee0448165005e35a8caa19e36b827e02d817206e907e420801640e8d623ae400b4058036214807a4048eda9d8809e00b80720018092016a89a028a71602580ba02fa35a2ab80ae00280b2006902e68d40bf01c8012200866a88a40bb01c801282f880281f409700d802e027a7624048eda01e90162148092028a71601c8bfe3d5a89a01680120018096aa4865602e89121e6813102ec0722ff803623b80f212a803d025c07205d8652196809601840a3241aa8a1078496115409701c8bfe013809e00b8036001a716025879a23b813d025c91203c8272a798a0e270a38d000c0720048002051865a025409311384425ed8c5631b8a9a3dc80829c5809224480c29b5409301c83fe050408302a9afe241407b404901600d80723d68bfe1108852a2580920608d0a65e80ed019c00666f80ba3c2a79601e404f027802e00d807200980063e680a23178c7a3f4856202a89060319afe03380660b580de05380560138955019c036028802e3f4890603180be01c8f9a009856203380aa17685de001805a019879a00a80d9019c0a200d8fd202a80c617785da01980720278c5e31e802e24180be0168f9a00985620339afe001814e01380820088955037c2d6a1940db2ce806613540cf3be8d71031c03600b80a23f4890601c8bfe02fc026110844e04b40a301c80ea0098f9a3e290123f28df2165803640588521ea901230180a21108182074a41a09640a301c809e00b802a1ea80d2028805a0b5803d028c02602f812202e409f112809e00d833e028803d027c44a00b80362418fd2405884600f402f01c802e03a800d00bc23600391061e8802e1ea408f88a8652823402f00d91da214802623c802e126803f01c801200288062a184520524037003803600ec07203a403700da71603780721a1803a99aa89900ec072045801100dc072037868600e803e01c805600d801200181263f482d29d88f5a0168a8611284aa03caa86020801a232916d020c08e031403f00e803601c802600a803e020a9be3f4a82e1ea87a2014a99e8ec800210fa6ae217839a0c08a929ff408300e803600f80720378686004809e99a80ce036403f00e80720378686004844a12a87aaa6fa66a03f403b01c80de1a1800604f8a860b5844a0b3805a00e803e1e38126020810a0148d320398f3e638a22a0eaa019020ca4602080bd) (ReplayFast.packedGroup 4 0x6389e1e6829d7e37f811d005c016000800e03c85c2167800a1ea978a022a7de01c8026001a5ce375a5ca13c9156053801e012802214e80e23f490c6a0ba7f29d880ca12e8f5a01040230ee83f61008496006e7f2259401700282361ea400b00084f2000800e441a9be00285c25e28072009804a14e8c3a375a84202986ee1e2400b9658003003807203a800a2ce803600b809e0008fd231e8c5e020890602a8fc631c804e01c88861138f9e0498dd201580222b98065002c03600b809e0008fd231e8c5e020890602a8fc60138072001800a221844e3e7805a37489522698056049400b41982d60164003013809e00b803601c80064059012000802a00e9e9e1bb87aa28687a2214800a014801627480d6909401700d803a000901240586ee1e88072027885200b800600a804e1ea9e9e286800a01682d62a1400b00d85de01c8012005a89a0029e122a1801a09b832612a8105006c0720048802023866a19580b9002c0720048f463cf800a018401701c82c602181d9002c802897400340580362148002113803d000c00a2a7901600d885201e8f12404809e00b80720048bfe0168ae6a268002028a3663d5914e216845626b801a005915e026aa9202e8076)) (ReplayFast.packedGroup 2 0xe00180320004007005800a000800e5e28072965859e170879a973a5ca13c9156046804a034804600191da006a5f5001c002004800600a853a34ca7f20398136))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z462:=zu 9 0 [8,11,25] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z473:=zu 9 0 [11,1,25] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z585:=zu 11 0 [3,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z741:=zu 14 0 [10,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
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
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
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
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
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
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  intro h16 h64 h78 h90 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u125 := (R u127 (R u126 (R u109 (zu 60 1 [61,62,44] (by decide)) 109) 126) 127)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u122 := (R (R u126 (R (R (R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110) u118 118) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u110 110) u118 118) u125 125) 126) u128 128)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u93 := (R u126 (R u94 (R u78 (zu 29 1 [28,13,61] (by decide)) 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 (zu 29 1 [31,13,61] (by decide)) 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 (zu 29 1 [21,13,61] (by decide)) 78) 94) 126)
  have u58 := (R u122 (m.sepC 57 (by decide)) 122)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34258 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zl 59 1 [58,63,51,43,27] (by decide)) u128 128),(zp false [3,18,24] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z615,(zp true [19,22] [16] 1 0 (by decide)),(zp false [20,27,30] [] 0 0 (by decide)),Z615⟩,⟨Z1315,(zp true [11,19,26] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp true [22,26,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩⟩,⟨⟨Z162,(zb 17 5 (by decide)),(zp false [5,20,24] [] 0 0 (by decide)),Z162⟩,⟨(R (R Z931 u86 86) u90 90),(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R (R Z1461 u90 90) u96 96),(zp true [11,37,55] [] 0 0 (by decide)),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z314,(zb 38 2 (by decide)),(zp false [9,17,23] [] 0 0 (by decide)),Z314⟩,⟨Z1042,(zp true [37,59] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1840,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1840,Z1840⟩,⟨bk113.2.1.2.1.1,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),bk65.2.2.2.2.1.2⟩,⟨Z1188,(R (zp true [7,21,55] [] 0 0 (by decide)) u86 86),Z1188,Z1188⟩,⟨Z2021,(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),Z2021,Z2021⟩,⟨(R u127 Z2830 127),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 1 (by decide)),(R (zp false [3,27,53] [] 0 0 (by decide)) u118 118),bk65.1.1.2.2.1.1⟩,⟨(R u94 (R u78 Z705 78) 94),(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),(zp false [23,24,54] [] 0 0 (by decide)),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1385,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z1385,Z1385⟩,⟨bk43.1.2.2.2.1.1,(zp true [22,37,47] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨Z183,(zb 22 5 (by decide)),(zp false [5,27,30] [] 0 0 (by decide)),Z183⟩,⟨Z984,(zp true [26,41] [16] 1 0 (by decide)),Z984,Z984⟩,⟨Z1580,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z1580,Z1580⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(zp true [26,37,47] [] 0 0 (by decide)),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z336,(zb 47 0 (by decide)),(zp false [9,23,51] [] 0 0 (by decide)),Z336⟩,⟨(R Z1094 u93 93),(zp true [47,55] [16] 0 0 (by decide)),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1875,(zp true [14,38,55] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2654,(zp true [35,47,55] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨(R u78 Z492 78),(zp true [11,14] [32] 0 1 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨Z1207,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z1207,Z1207⟩,⟨Z2051,(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),Z2051,Z2051⟩,⟨(R u64 Z2855 64),(R (zp false [20,53] [40] 1 0 (by decide)) u118 118),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 5 5 (by decide)),(zp false [5,9,23] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R Z772 u111 111),(R (zp true [21,47] [16] 0 0 (by decide)) u86 86),(zp false [24,30,51] [] 0 0 (by decide)),(R Z772 u111 111)⟩,⟨Z1408,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1408,Z1408⟩,⟨Z2242,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u90 90) u93 93),Z2242,Z2242⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 27 0 (by decide)),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.2.1⟩,⟨Z1003,(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),Z1003,Z1003⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [14,22,35] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.2.2.1,(R (zp true [28,35,37] [] 0 0 (by decide)) u93 93),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z359,(zb 53 1 (by decide)),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z359⟩,⟨Z1150,(zp true [7,11,35] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨bk109.1.1.2.1.1,(R (zp true [19,21,55] [] 0 0 (by decide)) u86 86),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2676,(zp true [41,47,59] [] 0 0 (by decide)),Z2676,Z2676⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,38] [32] 0 1 (by decide)),(zp false [17,27,39] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1223,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z1223,Z1223⟩,⟨Z2067,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u86 86) u96 96),Z2067,Z2067⟩,⟨bk113.2.2.2.2.1.2,(zp false [27,51] [40] 1 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 11 1 (by decide)),(zp false [5,17,23] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [22,35] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1424,(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),Z1424,Z1424⟩,⟨bk107.2.1.2.2.2.2,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩⟩,⟨⟨(R Z273 u14 14),(zb 33 2 (by decide)),(zp false [6,23,30] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1026,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),Z1026,Z1026⟩,⟨Z1778,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1778,Z1778⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z392,(zb 59 3 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z392⟩,⟨Z1170,(zp true [7,14,55] [] 0 0 (by decide)),Z1170,Z1170⟩,⟨Z1969,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1969,Z1969⟩,⟨Z2757,(zp false [5,51] [40] 1 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(zp false [18,24,51] [] 0 0 (by decide)),(R Z590 u16 16)⟩,⟨Z1258,(zp true [7,47,59] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨Z2088,(R (zp true [21,41,55] [] 0 0 (by decide)) u86 86),Z2088,Z2088⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R u127 (R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u125 125) 127) u128 128),(zp false [3,20,27] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨bk45.1.1.1.2.2.2,(R (zp true [19,28] [32] 0 1 (by decide)) u93 93),(R (zp false [20,27,53] [] 0 0 (by decide)) u118 118),bk45.1.1.1.2.2.2⟩,⟨Z1360,(zp true [11,19,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [22,28,55] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩⟩,⟨⟨Z166,(zb 18 4 (by decide)),(zp false [5,20,39] [] 0 0 (by decide)),Z166⟩,⟨Z941,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),Z941,Z941⟩,⟨(R (R Z1465 u90 90) u96 96),(zp true [11,38,55] [] 0 0 (by decide)),(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨bk45.2.2.1.1.1,(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z318,(zb 39 2 (by decide)),(zp false [9,18,23] [] 0 0 (by decide)),Z318⟩,⟨Z1050,(zp true [38,47] [32] 0 1 (by decide)),Z1050,Z1050⟩,⟨Z1850,(zp true [14,35,38] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.1.2.1,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z459,(zp true [7,37] [32] 0 1 (by decide)),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z459⟩,⟨Z1192,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z1192,Z1192⟩,⟨Z2028,(R (zp true [21,22,59] [] 0 0 (by decide)) u86 86),Z2028,Z2028⟩,⟨Z2840,(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u118 118),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 5 (by decide)),(zp false [3,39,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u94 (R u78 Z714 78) 94),(R (R (zp true [21,31] [16] 0 0 (by decide)) u86 86) u96 96),(R (zp false [23,27,53] [] 0 0 (by decide)) u118 118),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1390,(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),Z1390,Z1390⟩,⟨(R u43 Z2225 43),(zp true [22,41,47] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z187,(zb 24 0 (by decide)),(R (zp false [5,27,53] [] 0 0 (by decide)) u118 118),Z187⟩,⟨Z989,(zp true [26,55] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1589,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1589,Z1589⟩,⟨bk49.1.1.1.1.2.1,(zp true [26,41,55] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z344,(zb 47 4 (by decide)),(R (zp false [9,24,53] [] 0 0 (by decide)) u118 118),Z344⟩,⟨Z1101,(zp true [47,59] [16] 1 0 (by decide)),Z1101,Z1101⟩,⟨Z1879,(zp true [14,47,55] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2663,(zp true [37,41,47] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨(R u78 Z503 78),(zp true [11,22] [32] 0 1 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨Z1211,(zp true [7,26,41] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨Z2055,(R (R (R (zp true [21,28,31] [] 0 0 (by decide)) u86 86) u93 93) u96 96),Z2055,Z2055⟩,⟨Z2872,(zp false [23,30] [40] 1 0 (by decide)),Z2872,Z2872⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 6 5 (by decide)),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.2⟩,⟨(R Z776 u111 111),(R (zp true [21,55] [16] 1 0 (by decide)) u86 86),(R (zp false [24,53,54] [] 0 0 (by decide)) u118 118),(R Z776 u111 111)⟩,⟨Z1412,(zp true [11,26,35] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.2.1.2.1.1,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u90 90) u93 93),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 28 2 (by decide)),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk65.2.2.2.1.1⟩,⟨Z1007,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),Z1007,Z1007⟩,⟨Z1731,(zp true [14,22,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R Z374 u16 16),(zb 54 0 (by decide)),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R Z374 u16 16)⟩,⟨Z1156,(zp true [7,11,47] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨bk109.1.1.2.2.2.1,(zp true [19,22,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2680,(zp false [3,20] [40] 1 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,55] [16] 1 0 (by decide)),(R (zp false [17,39,53] [] 0 0 (by decide)) u118 118),bk107.1.1.1.2.1.2⟩,⟨Z1234,(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),Z1234,Z1234⟩,⟨Z2076,(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),Z2076,Z2076⟩,⟨(R u126 (R u122 Z2984 122) 126),(R (zp false [39,53] [40] 1 0 (by decide)) u118 118),(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 11 5 (by decide)),(zp false [5,17,33] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [22,47] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1428,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1428,Z1428⟩,⟨bk107.2.2.1.1.1,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨(R u78 Z288 78),(zb 34 4 (by decide)),(zp false [6,33,39] [] 0 0 (by decide)),(R u78 Z288 78)⟩,⟨Z1030,(zp true [35,38] [32] 0 1 (by decide)),Z1030,Z1030⟩,⟨Z1782,(zp true [14,26,55] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨(R u122 bk113.2.1.1.1.1 122),(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),(R u122 bk113.2.1.1.1.1 122),(R u122 bk113.2.1.1.1.1 122)⟩⟩,⟨⟨Z397,(m.conC 1 (by decide)),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z397⟩,⟨Z1176,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z1176,Z1176⟩,⟨Z1982,(zp true [19,35,37] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨(R Z2809 u63 63),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z594,(zp true [14,38] [16] 1 0 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),Z594⟩,⟨Z1275,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z1275,Z1275⟩,⟨Z2092,(R (zp true [21,55,59] [] 0 0 (by decide)) u86 86),Z2092,Z2092⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u127 (R (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) u125 125) 127),(zp false [3,23,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u109 (R u78 Z651 78) 109),(zp true [19,47] [16] 1 0 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1365,(zp true [11,19,59] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R Z2178 u58 58),(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),(R Z2178 u58 58),(R Z2178 u58 58)⟩⟩,⟨⟨Z174,(zb 20 2 (by decide)),(zp false [5,23,27] [] 0 0 (by decide)),Z174⟩,⟨Z959,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),Z959,Z959⟩,⟨(R Z1489 u30 30),(zp true [11,41,59] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z328,(zb 41 4 (by decide)),(zp false [9,20,27] [] 0 0 (by decide)),Z328⟩,⟨Z1063,(zp true [38,59] [32] 0 1 (by decide)),Z1063,Z1063⟩,⟨Z1859,(zp true [14,35,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2646,(R (zp true [31,55,59] [] 0 0 (by decide)) u96 96),Z2646,Z2646⟩⟩,⟨⟨Z473,(zp true [7,41] [32] 0 0 (by decide)),(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u118 118),Z473⟩,⟨Z1199,(zp true [7,22,59] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z2041,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u86 86) u90 90),Z2041,Z2041⟩,⟨Z2844,(zp false [18,20] [40] 1 0 (by decide)),Z2844,Z2844⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 3 0 (by decide)),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.2⟩,⟨(R Z746 u16 16),(R (zp true [21,35] [16] 1 0 (by decide)) u86 86),(R (zp false [23,51,53] [] 0 0 (by decide)) u118 118),(R Z746 u16 16)⟩,⟨Z1394,(zp true [11,22,55] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.1.2.2.2.1.1,(zp true [22,47,59] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z191,(zb 25 1 (by decide)),(R (zp false [5,39,53] [] 0 0 (by decide)) u118 118),Z191⟩,⟨Z993,(R (R (zp true [28,31] [32] 0 1 (by decide)) u93 93) u96 96),Z993,Z993⟩,⟨(R u127 Z1618 127),(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨bk49.1.1.2.2.2.1,(zp true [26,55,59] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z349,(zb 48 2 (by decide)),(zp false [9,51,54] [] 0 0 (by decide)),Z349⟩,⟨Z1108,(zp true [7,11,14] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1884,(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),Z1884,Z1884⟩,⟨Z2668,(zp true [37,47,59] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,28] [16] 1 0 (by decide)) u93 93),(zp false [17,23,27] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1215,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1215,Z1215⟩,⟨Z2059,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u86 86) u93 93),Z2059,Z2059⟩,⟨(R (R Z2887 u118 118) u128 128),(zp false [24,27] [40] 0 0 (by decide)),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 7 3 (by decide)),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.1⟩,⟨Z808,(R (zp true [21,59] [32] 0 0 (by decide)) u86 86),(R (zp false [27,51,53] [] 0 0 (by decide)) u118 118),Z808⟩,⟨Z1416,(zp true [11,26,55] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z247,(zb 31 1 (by decide)),(zp false [6,17,30] [] 0 0 (by decide)),Z247⟩,⟨Z1017,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z1017,Z1017⟩,⟨Z1748,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1748,Z1748⟩,⟨bk113.1.1.1.1.1,(R (zp true [28,37,47] [] 0 0 (by decide)) u93 93),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z379 u16 16),(zb 54 5 (by decide)),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),(R Z379 u16 16)⟩,⟨Z1160,(zp true [7,14,22] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1949,(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),Z1949,Z1949⟩,⟨bk49.2.2.1.2.1,(zp false [5,9] [40] 1 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z565,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),(zp false [18,20,27] [] 0 0 (by decide)),Z565⟩,⟨(R (R Z1249 u86 86) u96 96),(zp true [7,38,41] [] 0 0 (by decide)),(R (R Z1249 u86 86) u96 96),(R (R Z1249 u86 86) u96 96)⟩,⟨Z2080,(R (zp true [21,37,47] [] 0 0 (by decide)) u86 86),Z2080,Z2080⟩,⟨Z2999,(zp false [3,5,23] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z141,(zb 14 3 (by decide)),(zp false [5,18,20] [] 0 0 (by decide)),Z141⟩,⟨Z883,(zp true [22,59] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1432,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1432,Z1432⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z302,(zb 35 3 (by decide)),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z302⟩,⟨Z1034,(zp true [35,59] [16] 1 0 (by decide)),Z1034,Z1034⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z402,(zp true [7,11] [16] 1 0 (by decide)),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z402⟩,⟨Z1180,(R (R (zp true [7,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1180,Z1180⟩,⟨(R (R Z1994 u110 110) u118 118),(zp true [19,47,55] [] 0 0 (by decide)),(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,⟨Z2817,(zp false [9,27] [40] 1 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨Z603,(zp true [14,47] [16] 1 0 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),Z603⟩,⟨Z1296,(zp true [11,14,37] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2096,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z2096,Z2096⟩,⟨(R u64 Z3070 64),(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u118 118),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u64 (zu 63 0 [55,47,31] (by decide)) 64),(zp false [3,24,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u78 Z698 78),(R (zp true [21,22] [16] 1 0 (by decide)) u86 86),(zp false [23,24,30] [] 0 0 (by decide)),(R u78 Z698 78)⟩,⟨Z1375,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1375,Z1375⟩,⟨(R Z2203 u110 110),(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨Z178,(zb 22 0 (by decide)),(R (zp false [5,23,53] [] 0 0 (by decide)) u118 118),Z178⟩,⟨Z970,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),Z970,Z970⟩,⟨Z1574,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z1574,Z1574⟩,⟨Z2479,(zp true [26,35,37] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z332,(zb 42 3 (by decide)),(zp false [9,23,27] [] 0 0 (by decide)),Z332⟩,⟨(R (R Z1089 u86 86) u93 93),(zp true [41,55] [32] 0 0 (by decide)),(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨Z1867,(zp true [14,37,55] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2650,(zp true [35,38,55] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨(R Z481 u14 14),(zp true [7,55] [32] 0 1 (by decide)),(zp false [17,18,24] [] 0 0 (by decide)),(R Z481 u14 14)⟩,⟨Z1203,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z1203,Z1203⟩,⟨(R Z2047 u111 111),(R (R (zp true [21,25,55] [] 0 0 (by decide)) u86 86) u90 90),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 Z2851 64),(zp false [20,24] [40] 1 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 3 5 (by decide)),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.1⟩,⟨Z750,(R (zp true [21,38] [16] 1 0 (by decide)) u86 86),(zp false [24,27,51] [] 0 0 (by decide)),Z750⟩,⟨Z1399,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1399,Z1399⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 26 1 (by decide)),(zp false [6,9,20] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z999,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),Z999,Z999⟩,⟨(R u64 Z1634 64),(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z353,(zb 51 2 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z353⟩,⟨(R Z1117 u30 30),(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1888,(R (zp true [19,21,37] [] 0 0 (by decide)) u86 86),Z1888,Z1888⟩,⟨Z2672,(zp true [38,47,55] [] 0 0 (by decide)),Z2672,Z2672⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,35] [32] 0 1 (by decide)),(zp false [17,24,27] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1219,(R (zp true [7,28,47] [] 0 0 (by decide)) u93 93),Z1219,Z1219⟩,⟨Z2063,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u96 96),Z2063,Z2063⟩,⟨(R (R Z2892 u118 118) u128 128),(zp false [24,51] [40] 1 0 (by decide)),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 9 0 (by decide)),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.1⟩,⟨(R u78 Z818 78),(R (zp true [22,28] [16] 1 0 (by decide)) u93 93),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1420,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),Z1420,Z1420⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u96 96),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z263,(zb 31 5 (by decide)),(zp false [6,20,27] [] 0 0 (by decide)),Z263⟩,⟨Z1021,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z1021,Z1021⟩,⟨Z1769,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1769,Z1769⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [28,38,47] [] 0 0 (by decide)) u93 93),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z385,(zb 59 0 (by decide)),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z385⟩,⟨Z1165,(zp true [7,14,35] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1962,(zp true [19,26,55] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R (R Z2731 u118 118) u125 125),(zp false [5,24] [40] 1 0 (by decide)),(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(zp false [18,23,39] [] 0 0 (by decide)),(R Z586 u16 16)⟩,⟨(R (R Z1253 u86 86) u96 96),(zp true [7,41,47] [] 0 0 (by decide)),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨Z2084,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z2084,Z2084⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z158,(zb 17 1 (by decide)),(zp false [5,18,30] [] 0 0 (by decide)),Z158⟩,⟨Z907,(R (R (zp true [25,31] [16] 1 0 (by decide)) u90 90) u96 96),Z907,Z907⟩,⟨Z1448,(zp true [11,35,55] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z307,(zb 37 3 (by decide)),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z307⟩,⟨Z1038,(zp true [37,41] [32] 0 1 (by decide)),Z1038,Z1038⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.2.1,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z406,(zp true [7,22] [16] 1 0 (by decide)),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z406⟩,⟨Z1184,(R (zp true [7,21,37] [] 0 0 (by decide)) u86 86),Z1184,Z1184⟩,⟨Z2006,(R (R (zp true [21,22,28] [] 0 0 (by decide)) u86 86) u93 93),Z2006,Z2006⟩,⟨(R u127 Z2822 127),(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z611,(zp true [14,59] [16] 1 0 (by decide)),(zp false [20,24,27] [] 0 0 (by decide)),Z611⟩,⟨(R (R Z1305 u90 90) u93 93),(zp true [11,14,55] [] 0 0 (by decide)),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2100,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z2100,Z2100⟩,⟨Z3087,(zp false [3,17,39] [] 0 0 (by decide)),Z3087,Z3087⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,bk45.2.2.1.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z616,(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),(zp false [20,27,33] [] 0 0 (by decide)),Z616⟩,⟨Z1321,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z1321,Z1321⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [22,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩⟩,⟨⟨Z163,(zb 18 0 (by decide)),(zp false [5,20,27] [] 0 0 (by decide)),Z163⟩,⟨(R Z932 u86 86),(R (zp true [25,41] [16] 1 0 (by decide)) u90 90),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z1462 u90 90) u96 96),(zp true [11,37,59] [] 0 0 (by decide)),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨bk109.1.2.1.1.2,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z315,(zb 38 3 (by decide)),(zp false [9,17,33] [] 0 0 (by decide)),Z315⟩,⟨Z1044,(zp true [38,41] [16] 1 0 (by decide)),Z1044,Z1044⟩,⟨Z1841,(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),Z1841,Z1841⟩,⟨bk113.2.1.1.2.1,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk65.2.2.2.1.2.1⟩,⟨Z1189,(R (zp true [7,21,59] [] 0 0 (by decide)) u86 86),Z1189,Z1189⟩,⟨Z2022,(R (zp true [21,22,41] [] 0 0 (by decide)) u86 86),Z2022,Z2022⟩,⟨(R u127 Z2831 127),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 0 2 (by decide)),(zp false [3,30,39] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R u78 Z708 78),(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),(zp false [23,27,30] [] 0 0 (by decide)),(R u78 Z708 78)⟩,⟨Z1387,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z1387,Z1387⟩,⟨bk43.1.2.1.2.2.2,(zp true [22,38,47] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨Z184,(zb 23 1 (by decide)),(zp false [5,27,33] [] 0 0 (by decide)),Z184⟩,⟨Z985,(zp true [26,47] [16] 1 0 (by decide)),Z985,Z985⟩,⟨Z1583,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1583,Z1583⟩,⟨(R (R Z2486 u111 111) u128 128),(zp true [26,38,47] [] 0 0 (by decide)),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z340,(zb 47 1 (by decide)),(R (zp false [9,23,53] [] 0 0 (by decide)) u118 118),Z340⟩,⟨Z1096,(zp true [47,55] [16] 1 0 (by decide)),Z1096,Z1096⟩,⟨Z1876,(zp true [14,38,59] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2659,(zp true [35,47,59] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),(zp false [17,20,24] [] 0 0 (by decide)),(R u78 Z496 78)⟩,⟨Z1208,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z1208,Z1208⟩,⟨Z2052,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),Z2052,Z2052⟩,⟨(R u64 Z2857 64),(zp false [23,24] [40] 1 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 6 0 (by decide)),(zp false [5,9,27] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R Z773 u111 111),(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),(R (zp false [24,30,53] [] 0 0 (by decide)) u118 118),(R Z773 u111 111)⟩,⟨Z1409,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z1409,Z1409⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u90 90) u93 93),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 27 3 (by decide)),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.2.2⟩,⟨Z1004,(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),Z1004,Z1004⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [14,22,37] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z360,(zb 53 2 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z360⟩,⟨Z1152,(zp true [7,11,37] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨bk109.1.1.2.2.1,(R (zp true [19,21,59] [] 0 0 (by decide)) u86 86),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2677,(zp true [41,55,59] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [17,27,53] [] 0 0 (by decide)) u118 118),bk107.1.1.1.1.2.2⟩,⟨Z1225,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z1225,Z1225⟩,⟨Z2068,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u96 96),Z2068,Z2068⟩,⟨(R u126 (R u122 Z2973 122) 126),(R (zp false [27,53] [40] 1 0 (by decide)) u118 118),(R u126 (R u122 Z2973 122) 126),(R u126 (R u122 Z2973 122) 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 11 2 (by decide)),(zp false [5,17,24] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [22,37] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1425,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1425,Z1425⟩,⟨bk107.2.1.2.2.1.2,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨(R u78 Z275 78),(zb 33 3 (by decide)),(zp false [6,24,27] [] 0 0 (by decide)),(R u78 Z275 78)⟩,⟨Z1027,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),Z1027,Z1027⟩,⟨Z1779,(zp true [14,26,35] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R u122 bk113.1.2.2.1.2.1 122),(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),(R u122 bk113.1.2.2.1.2.1 122),(R u122 bk113.1.2.2.1.2.1 122)⟩⟩,⟨⟨Z393,(zb 59 4 (by decide)),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u118 118),Z393⟩,⟨Z1172,(zp true [7,14,59] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1970,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1970,Z1970⟩,⟨Z2787,(R (zp false [5,53] [40] 1 0 (by decide)) u118 118),Z2787,Z2787⟩⟩,⟨⟨(R Z591 u16 16),(zp true [14,35] [32] 0 1 (by decide)),(zp false [18,27,39] [] 0 0 (by decide)),(R Z591 u16 16)⟩,⟨Z1260,(zp true [7,55,59] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨Z2089,(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),Z2089,Z2089⟩,⟨(R u127 bk107.2.2.2.1.1 127),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u127 (R (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) u125 125) 127) u128 128),(zp false [3,20,39] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨bk45.1.1.1.2.2.1,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),bk45.1.1.1.2.2.1⟩,⟨Z1361,(zp true [11,19,41] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2155,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),Z2155,Z2155⟩⟩,⟨⟨Z167,(zb 18 5 (by decide)),(zp false [5,20,51] [] 0 0 (by decide)),Z167⟩,⟨Z953,(R (zp true [25,47] [32] 0 0 (by decide)) u90 90),Z953,Z953⟩,⟨Z1477,(zp true [11,38,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.2.1.2.2.1,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z320,(zb 41 0 (by decide)),(zp false [9,18,39] [] 0 0 (by decide)),Z320⟩,⟨Z1051,(zp true [38,55] [16] 1 0 (by decide)),Z1051,Z1051⟩,⟨Z1853,(zp true [14,35,41] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2628,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z2628,Z2628⟩⟩,⟨⟨Z462,(zp true [7,38] [32] 0 1 (by decide)),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z462⟩,⟨Z1193,(zp true [7,22,41] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2032,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u86 86) u90 90),Z2032,Z2032⟩,⟨Z2841,(zp false [17,20] [40] 1 0 (by decide)),Z2841,Z2841⟩⟩⟩,⟨⟨⟨Z35,(m.conC 9 (by decide)),(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),Z35⟩,⟨(R (R u78 Z719 78) u110 110),(R (R (zp true [21,31] [16] 1 0 (by decide)) u86 86) u96 96),(zp false [23,27,54] [] 0 0 (by decide)),(R (R u78 Z719 78) u110 110)⟩,⟨Z1391,(zp true [11,22,37] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk107.1.2.2.2.2.1,(zp true [22,41,55] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨Z188,(zb 24 1 (by decide)),(zp false [5,30,51] [] 0 0 (by decide)),Z188⟩,⟨Z990,(zp true [26,59] [16] 1 0 (by decide)),Z990,Z990⟩,⟨Z1615,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1615,Z1615⟩,⟨bk49.1.1.2.1.2.1,(zp true [26,41,59] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z346,(m.conC 10 (by decide)),(zp false [9,27,39] [] 0 0 (by decide)),Z346⟩,⟨Z1102,(zp true [47,59] [32] 0 1 (by decide)),Z1102,Z1102⟩,⟨Z1880,(zp true [14,47,59] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2664,(zp true [37,41,55] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),(zp false [17,20,51] [] 0 0 (by decide)),(R Z509 u90 90)⟩,⟨Z1212,(zp true [7,26,47] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2056,(R (R (zp true [21,28,35] [] 0 0 (by decide)) u86 86) u93 93),Z2056,Z2056⟩,⟨Z2873,(zp false [23,39] [40] 1 0 (by decide)),Z2873,Z2873⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 7 0 (by decide)),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.1⟩,⟨(R u78 Z804 78),(R (zp true [21,55] [32] 0 1 (by decide)) u86 86),(zp false [27,30,39] [] 0 0 (by decide)),(R u78 Z804 78)⟩,⟨Z1413,(zp true [11,26,37] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u93 93),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 28 3 (by decide)),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk65.2.1.2.2.2.2⟩,⟨Z1008,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z1008,Z1008⟩,⟨Z1742,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.1,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z375 u16 16),(zb 54 1 (by decide)),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R Z375 u16 16)⟩,⟨Z1157,(zp true [7,11,55] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨bk109.1.2.1.1.1,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u90 90) u96 96),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2681,(zp false [3,24] [40] 1 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,55] [32] 0 1 (by decide)),(R (zp false [17,51,53] [] 0 0 (by decide)) u118 118),bk107.1.1.1.2.2.1⟩,⟨Z1237,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z1237,Z1237⟩,⟨Z2077,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z2077,Z2077⟩,⟨(R u122 Z2986 122),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 14 0 (by decide)),(zp false [5,17,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [22,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1429,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1429,Z1429⟩,⟨bk45.1.2.2.2.2.2,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z291 78),(zb 35 0 (by decide)),(R (zp false [6,39,53] [] 0 0 (by decide)) u118 118),(R u78 Z291 78)⟩,⟨Z1031,(zp true [35,41] [32] 0 1 (by decide)),Z1031,Z1031⟩,⟨Z1784,(zp true [14,26,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R u122 bk113.1.2.2.2.2.2 122),(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),(R u122 bk113.1.2.2.2.2.2 122),(R u122 bk113.1.2.2.2.2.2 122)⟩⟩,⟨⟨Z399,(m.conC 7 (by decide)),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z399⟩,⟨Z1177,(zp true [7,19,41] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R (R Z1990 u110 110) u118 118),(zp true [19,35,41] [] 0 0 (by decide)),(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,⟨Z2810,(zp false [9,18] [40] 1 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z596,(zp true [14,38] [32] 0 1 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),Z596⟩,⟨Z1276,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z1276,Z1276⟩,⟨Z2093,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z2093,Z2093⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u64 (zu 63 0 [59,55,47] (by decide)) 64),(zp false [3,23,51] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R u109 (R u78 Z653 78) 109),(zp true [19,47] [32] 0 1 (by decide)),(R (zp false [20,39,53] [] 0 0 (by decide)) u118 118),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1369,(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),Z1369,Z1369⟩,⟨(R Z2179 u58 58),(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),(R Z2179 u58 58),(R Z2179 u58 58)⟩⟩,⟨⟨Z175,(zb 20 4 (by decide)),(zp false [5,23,30] [] 0 0 (by decide)),Z175⟩,⟨Z960,(R (zp true [25,59] [16] 1 0 (by decide)) u90 90),Z960,Z960⟩,⟨(R Z1490 u30 30),(zp true [11,47,55] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2435,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z2435,Z2435⟩⟩,⟨⟨Z329,(zb 41 5 (by decide)),(zp false [9,20,39] [] 0 0 (by decide)),Z329⟩,⟨Z1064,(zp true [41,47] [16] 1 0 (by decide)),Z1064,Z1064⟩,⟨Z1862,(zp true [14,37,38] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2647,(zp true [35,37,41] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z475,(zp true [7,41] [32] 0 1 (by decide)),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u118 118),Z475⟩,⟨Z1200,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),Z1200,Z1200⟩,⟨(R Z2043 u111 111),(R (R (zp true [21,25,37] [] 0 0 (by decide)) u86 86) u90 90),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u64 Z2845 64),(zp false [18,23] [40] 1 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 3 1 (by decide)),(zp false [5,6,17] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R Z747 u16 16),(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),(zp false [24,27,30] [] 0 0 (by decide)),(R Z747 u16 16)⟩,⟨Z1395,(zp true [11,22,59] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.1.2.2.1.2.1,(zp true [22,55,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z192,(zb 25 2 (by decide)),(R (zp false [5,51,53] [] 0 0 (by decide)) u118 118),Z192⟩,⟨Z995,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z995,Z995⟩,⟨(R (R Z1619 u93 93) u96 96),(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨(R u49 Z2505 49),(R (R (zp true [28,31,35] [] 0 0 (by decide)) u93 93) u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z350,(zb 48 4 (by decide)),(R (zp false [9,53,54] [] 0 0 (by decide)) u118 118),Z350⟩,⟨Z1111,(zp true [7,11,19] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1885,(R (R (zp true [19,21,28] [] 0 0 (by decide)) u86 86) u93 93),Z1885,Z1885⟩,⟨Z2669,(zp true [37,55,59] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(zp false [17,23,39] [] 0 0 (by decide)),bk43.1.1.2.1.1⟩,⟨Z1216,(R (zp true [7,28,35] [] 0 0 (by decide)) u93 93),Z1216,Z1216⟩,⟨Z2060,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u86 86) u93 93),Z2060,Z2060⟩,⟨(R (R Z2888 u118 118) u128 128),(zp false [24,27] [40] 1 0 (by decide)),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨Z87,(zb 7 4 (by decide)),(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),Z87⟩,⟨Z812,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),(zp false [27,51,54] [] 0 0 (by decide)),Z812⟩,⟨Z1417,(zp true [11,26,59] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z250,(zb 31 2 (by decide)),(R (zp false [6,17,53] [] 0 0 (by decide)) u118 118),Z250⟩,⟨Z1018,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),Z1018,Z1018⟩,⟨Z1754,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R (zp true [28,37,55] [] 0 0 (by decide)) u93 93),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z380,(zb 55 0 (by decide)),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),Z380⟩,⟨Z1161,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),Z1161,Z1161⟩,⟨Z1955,(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),Z1955,Z1955⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,17] [40] 1 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z567,(zp true [14,22] [16] 1 0 (by decide)),(R (zp false [18,20,53] [] 0 0 (by decide)) u118 118),Z567⟩,⟨(R Z1250 u86 86),(zp true [7,38,47] [] 0 0 (by decide)),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨Z2081,(R (zp true [21,37,55] [] 0 0 (by decide)) u86 86),Z2081,Z2081⟩,⟨bk43.2.2.2.2.1.1,(zp false [3,5,27] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z146,(zb 14 4 (by decide)),(zp false [5,18,23] [] 0 0 (by decide)),Z146⟩,⟨Z894,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z894,Z894⟩,⟨Z1433,(zp true [11,35,37] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.2.1.1.1.2.1,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩⟩,⟨⟨Z303,(zb 35 5 (by decide)),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z303⟩,⟨Z1035,(zp true [35,59] [32] 0 1 (by decide)),Z1035,Z1035⟩,⟨Z1807,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1807,Z1807⟩,⟨bk49.2.1.2.1.2.2,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z403,(zp true [7,11] [32] 0 1 (by decide)),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u118 118),Z403⟩,⟨Z1181,(R (zp true [7,21,26] [] 0 0 (by decide)) u86 86),Z1181,Z1181⟩,⟨(R (R Z1995 u110 110) u118 118),(zp true [19,47,59] [] 0 0 (by decide)),(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨(R u127 Z2818 127),(zp false [9,33] [40] 1 0 (by decide)),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z605,(zp true [14,47] [32] 0 1 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z605⟩,⟨(R (R Z1301 u90 90) u93 93),(zp true [11,14,38] [] 0 0 (by decide)),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2097,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z2097,Z2097⟩,⟨(R Z3076 u58 58),(zp false [3,17,18] [] 0 0 (by decide)),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 0 0 (by decide)),(zp false [3,24,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u94 (R u78 Z700 78) 94),(R (zp true [21,22] [32] 0 1 (by decide)) u86 86),(zp false [23,24,39] [] 0 0 (by decide)),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1381,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z1381,Z1381⟩,⟨bk43.1.2.2.2.2.2,(zp true [22,35,37] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩⟩,⟨⟨Z179,(zb 22 1 (by decide)),(zp false [5,24,27] [] 0 0 (by decide)),Z179⟩,⟨Z971,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z971,Z971⟩,⟨Z1575,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1575,Z1575⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(zp true [26,35,47] [] 0 0 (by decide)),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z333,(zb 42 4 (by decide)),(zp false [9,23,30] [] 0 0 (by decide)),Z333⟩,⟨(R (R Z1090 u86 86) u93 93),(zp true [41,55] [32] 0 1 (by decide)),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨Z1869,(zp true [14,37,59] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2651,(zp true [35,38,59] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z483,(zp true [7,59] [16] 1 0 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),Z483⟩,⟨Z1204,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),Z1204,Z1204⟩,⟨(R Z2048 u111 111),(R (R (zp true [21,25,59] [] 0 0 (by decide)) u86 86) u90 90),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2852,(zp false [20,27] [40] 1 0 (by decide)),Z2852,Z2852⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 5 0 (by decide)),(zp false [5,9,17] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z756,(R (zp true [21,38] [32] 0 1 (by decide)) u86 86),(R (zp false [24,27,53] [] 0 0 (by decide)) u118 118),Z756⟩,⟨Z1403,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1403,Z1403⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 26 2 (by decide)),(zp false [6,9,23] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1000,(R (zp true [28,41] [16] 1 0 (by decide)) u93 93),Z1000,Z1000⟩,⟨(R u64 Z1643 64),(zp true [14,22,26] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z354,(zb 51 4 (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z354⟩,⟨(R Z1121 u30 30),(zp true [7,11,26] [] 0 0 (by decide)),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1889,(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),Z1889,Z1889⟩,⟨Z2673,(zp true [38,47,59] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [11,37] [16] 1 0 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),bk43.1.1.1.2.2.2⟩,⟨Z1220,(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),Z1220,Z1220⟩,⟨Z2064,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u86 86) u96 96),Z2064,Z2064⟩,⟨Z2893,(R (zp false [24,53] [40] 1 0 (by decide)) u118 118),Z2893,Z2893⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 9 1 (by decide)),(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u118 118),bk1.2.1.1.2.1.2⟩,⟨Z821,(R (zp true [22,28] [32] 0 1 (by decide)) u93 93),Z821,Z821⟩,⟨Z1421,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),Z1421,Z1421⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨(R Z268 u14 14),(m.conC 11 (by decide)),(zp false [6,20,39] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1022,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),Z1022,Z1022⟩,⟨Z1770,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1770,Z1770⟩,⟨bk49.1.2.1.2.1,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z386,(zb 59 1 (by decide)),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),Z386⟩,⟨Z1166,(zp true [7,14,37] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1964,(zp true [19,26,59] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2750,(zp false [5,27] [40] 1 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),(zp false [18,23,51] [] 0 0 (by decide)),(R Z587 u16 16)⟩,⟨Z1254,(zp true [7,41,55] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2085,(R (zp true [21,38,55] [] 0 0 (by decide)) u86 86),Z2085,Z2085⟩,⟨bk107.2.2.2.2.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z159,(zb 17 2 (by decide)),(zp false [5,18,51] [] 0 0 (by decide)),Z159⟩,⟨Z908,(R (R (zp true [25,31] [32] 0 1 (by decide)) u90 90) u96 96),Z908,Z908⟩,⟨Z1449,(zp true [11,35,59] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk45.1.2.1.2.1,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z308,(zb 37 5 (by decide)),(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u118 118),Z308⟩,⟨Z1039,(zp true [37,47] [32] 0 1 (by decide)),Z1039,Z1039⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (zp true [7,25] [16] 1 0 (by decide)) u90 90),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk1.2.2.2.2.2.1⟩,⟨Z1185,(R (zp true [7,21,38] [] 0 0 (by decide)) u86 86),Z1185,Z1185⟩,⟨Z2017,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u86 86) u96 96),Z2017,Z2017⟩,⟨Z2823,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z2823,Z2823⟩⟩,⟨⟨Z612,(zp true [14,59] [32] 0 1 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),Z612⟩,⟨(R Z1306 u93 93),(zp true [11,14,59] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2101,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z2101,Z2101⟩,⟨(R u122 Z3093 122),(zp false [3,17,51] [] 0 0 (by decide)),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,bk45.2.2.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z617,(zp true [19,26] [16] 1 0 (by decide)),(zp false [20,27,39] [] 0 0 (by decide)),Z617⟩,⟨(R (R Z1329 u30 30) u58 58),(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),(R (R Z1329 u30 30) u58 58),(R (R Z1329 u30 30) u58 58)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [22,28,35] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩⟩,⟨⟨Z164,(zb 18 1 (by decide)),(zp false [5,20,30] [] 0 0 (by decide)),Z164⟩,⟨(R (R Z934 u86 86) u90 90),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R Z1463 u90 90),(zp true [11,38,41] [] 0 0 (by decide)),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (zp true [26,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨Z316,(zb 38 4 (by decide)),(zp false [9,17,39] [] 0 0 (by decide)),Z316⟩,⟨Z1045,(zp true [38,41] [32] 0 1 (by decide)),Z1045,Z1045⟩,⟨Z1847,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1847,Z1847⟩,⟨bk113.2.1.1.1.2.2,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u118 118),bk65.2.2.2.2.1.1⟩,⟨Z1190,(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),Z1190,Z1190⟩,⟨Z2025,(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),Z2025,Z2025⟩,⟨(R u127 Z2833 127),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 2 (by decide)),(zp false [3,33,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R u94 (R u78 Z709 78) 94),(R (R (zp true [21,28] [16] 1 0 (by decide)) u86 86) u93 93),(zp false [23,27,39] [] 0 0 (by decide)),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1388,(R (zp true [11,21,55] [] 0 0 (by decide)) u86 86),Z1388,Z1388⟩,⟨bk43.1.2.1.2.2.1,(zp true [22,38,55] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨Z185,(zb 23 2 (by decide)),(zp false [5,27,39] [] 0 0 (by decide)),Z185⟩,⟨Z986,(zp true [26,47] [32] 0 1 (by decide)),Z986,Z986⟩,⟨Z1584,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1584,Z1584⟩,⟨bk49.1.1.1.1.2.2,(zp true [26,38,59] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z341,(zb 47 2 (by decide)),(zp false [9,23,54] [] 0 0 (by decide)),Z341⟩,⟨Z1098,(zp true [47,55] [32] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1877,(zp true [14,41,55] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2660,(zp true [35,55,59] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),(zp false [17,20,27] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨Z1209,(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),Z1209,Z1209⟩,⟨Z2053,(R (zp true [21,26,55] [] 0 0 (by decide)) u86 86),Z2053,Z2053⟩,⟨(R u64 Z2858 64),(zp false [23,27] [40] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 6 2 (by decide)),(zp false [5,9,33] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R Z774 u111 111),(R (zp true [21,47] [32] 0 0 (by decide)) u86 86),(R (zp false [24,51,53] [] 0 0 (by decide)) u118 118),(R Z774 u111 111)⟩,⟨Z1410,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z1410,Z1410⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u90 90) u93 93),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 28 0 (by decide)),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.1.1⟩,⟨Z1005,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),Z1005,Z1005⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,22,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.1,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z365,(zb 53 4 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z365⟩,⟨Z1154,(zp true [7,11,38] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk109.1.1.2.1.2,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2678,(zp true [47,55,59] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,47] [16] 1 0 (by decide)),(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),bk107.1.1.2.1.1⟩,⟨Z1227,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),Z1227,Z1227⟩,⟨Z2069,(R (zp true [21,35,37] [] 0 0 (by decide)) u86 86),Z2069,Z2069⟩,⟨(R u126 (R u122 Z2978 122) 126),(zp false [33,39] [40] 1 0 (by decide)),(R u126 (R u122 Z2978 122) 126),(R u126 (R u122 Z2978 122) 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 11 3 (by decide)),(zp false [5,17,27] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [22,38] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1426,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1426,Z1426⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 Z282 78),(zb 33 4 (by decide)),(zp false [6,27,30] [] 0 0 (by decide)),(R u78 Z282 78)⟩,⟨Z1028,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z1028,Z1028⟩,⟨Z1780,(zp true [14,26,37] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [28,47,55] [] 0 0 (by decide)) u93 93),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z395,(zb 59 5 (by decide)),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z395⟩,⟨Z1173,(R (zp true [7,19,21] [] 0 0 (by decide)) u86 86),Z1173,Z1173⟩,⟨Z1973,(R (zp true [19,31,55] [] 0 0 (by decide)) u96 96),Z1973,Z1973⟩,⟨Z2797,(zp false [6,23] [40] 1 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z592,(zp true [14,37] [16] 1 0 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),Z592⟩,⟨Z1266,(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),Z1266,Z1266⟩,⟨Z2090,(R (zp true [21,47,55] [] 0 0 (by decide)) u86 86),Z2090,Z2090⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R u127 (R (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) u125 125) 127) u128 128),(R (zp false [3,20,53] [] 0 0 (by decide)) u118 118),bk65.1.1.1.1.2.1⟩,⟨bk45.1.1.2.1.2.1,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(zp false [20,33,39] [] 0 0 (by decide)),bk45.1.1.2.1.2.1⟩,⟨Z1362,(zp true [11,19,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R Z2176 u58 58),(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),(R Z2176 u58 58),(R Z2176 u58 58)⟩⟩,⟨⟨Z172,(zb 20 0 (by decide)),(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),Z172⟩,⟨Z957,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z957,Z957⟩,⟨(R Z1487 u30 30),(zp true [11,41,47] [] 0 0 (by decide)),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z321,(zb 41 1 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),Z321⟩,⟨Z1056,(zp true [38,55] [32] 0 1 (by decide)),Z1056,Z1056⟩,⟨Z1856,(zp true [14,35,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2642,(R (zp true [31,47,55] [] 0 0 (by decide)) u96 96),Z2642,Z2642⟩⟩,⟨⟨Z463,(zp true [7,41] [16] 0 0 (by decide)),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u118 118),Z463⟩,⟨Z1194,(zp true [7,22,47] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z2034,(R (R (R (zp true [21,25,28] [] 0 0 (by decide)) u86 86) u90 90) u93 93),Z2034,Z2034⟩,⟨(R u64 Z2842 64),(zp false [17,23] [40] 1 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 10 (by decide)),(zp false [3,39,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z724,(R (R (zp true [21,31] [32] 0 0 (by decide)) u86 86) u96 96),(R (zp false [23,33,53] [] 0 0 (by decide)) u118 118),Z724⟩,⟨Z1392,(zp true [11,22,38] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨bk107.1.2.2.2.1.2,(zp true [22,41,59] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z189,(zb 24 2 (by decide)),(R (zp false [5,30,53] [] 0 0 (by decide)) u118 118),Z189⟩,⟨Z991,(zp true [26,59] [32] 0 1 (by decide)),Z991,Z991⟩,⟨(R u127 Z1616 127),(R (zp true [14,21,37] [] 0 0 (by decide)) u86 86),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨bk49.1.1.2.1.2.2,(zp true [26,47,55] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z347,(zb 47 5 (by decide)),(R (zp false [9,27,53] [] 0 0 (by decide)) u118 118),Z347⟩,⟨Z1105,(zp true [55,59] [16] 1 0 (by decide)),Z1105,Z1105⟩,⟨Z1882,(zp true [14,55,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2666,(zp true [37,41,59] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z512,(zp true [11,26] [16] 1 0 (by decide)),(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),Z512⟩,⟨Z1213,(zp true [7,26,55] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2057,(R (R (zp true [21,28,38] [] 0 0 (by decide)) u86 86) u93 93),Z2057,Z2057⟩,⟨Z2876,(zp false [23,51] [40] 1 0 (by decide)),Z2876,Z2876⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 7 1 (by decide)),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.2⟩,⟨(R u78 Z805 78),(R (zp true [21,59] [16] 0 0 (by decide)) u86 86),(R (zp false [27,33,53] [] 0 0 (by decide)) u118 118),(R u78 Z805 78)⟩,⟨Z1414,(zp true [11,26,38] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 5 (by decide)),(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u118 118),bk65.2.2.1.1.1⟩,⟨Z1009,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z1009,Z1009⟩,⟨Z1743,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1743,Z1743⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [28,37,38] [] 0 0 (by decide)) u93 93),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R Z377 u16 16),(zb 54 2 (by decide)),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R Z377 u16 16)⟩,⟨Z1158,(zp true [7,11,59] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1939,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1939,Z1939⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,27] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,59] [32] 0 1 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1246,(zp true [7,35,41] [] 0 0 (by decide)),Z1246,Z1246⟩,⟨Z2078,(R (zp true [21,35,55] [] 0 0 (by decide)) u86 86),Z2078,Z2078⟩,⟨(R u126 (R u122 Z2989 122) 126),(zp false [3,5,17] [] 0 0 (by decide)),(R u126 (R u122 Z2989 122) 126),(R u126 (R u122 Z2989 122) 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 14 1 (by decide)),(zp false [5,17,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [22,55] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1430,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z1430,Z1430⟩,⟨bk45.1.2.2.2.1,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨(R Z296 u86 86),(zb 35 1 (by decide)),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R Z296 u86 86)⟩,⟨Z1032,(zp true [35,47] [32] 0 1 (by decide)),Z1032,Z1032⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u93 93) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.1,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z400,(m.conC 6 (by decide)),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z400⟩,⟨Z1178,(zp true [7,19,55] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R Z1991 u110 110),(zp true [19,38,55] [] 0 0 (by decide)),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u127 Z2815 127),(zp false [9,20] [40] 1 0 (by decide)),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z597,(zp true [14,41] [16] 1 0 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),Z597⟩,⟨Z1278,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1278,Z1278⟩,⟨Z2094,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z2094,Z2094⟩,⟨Z3052,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u64 (zu 63 0 [59,55,31] (by decide)) 64),(R (zp false [3,23,53] [] 0 0 (by decide)) u118 118),bk65.1.1.1.1.2.2⟩,⟨bk109.1.1.1.2.1,(zp true [19,55] [16] 1 0 (by decide)),(R (zp false [20,51,53] [] 0 0 (by decide)) u118 118),bk109.1.1.1.2.1⟩,⟨Z1371,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z1371,Z1371⟩,⟨(R u122 Z2195 122),(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),(R u122 Z2195 122),(R u122 Z2195 122)⟩⟩,⟨⟨Z176,(zb 20 5 (by decide)),(zp false [5,23,33] [] 0 0 (by decide)),Z176⟩,⟨Z962,(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),Z962,Z962⟩,⟨Z1572,(zp true [11,47,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u64 Z2449 64),(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z330,(zb 42 0 (by decide)),(R (zp false [9,20,53] [] 0 0 (by decide)) u118 118),Z330⟩,⟨Z1065,(zp true [41,47] [32] 0 1 (by decide)),Z1065,Z1065⟩,⟨Z1863,(zp true [14,37,41] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2648,(zp true [35,37,55] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z479,(zp true [7,47] [16] 1 0 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),Z479⟩,⟨Z1201,(R (R (zp true [7,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1201,Z1201⟩,⟨(R Z2044 u111 111),(R (R (zp true [21,25,38] [] 0 0 (by decide)) u86 86) u90 90),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2847,(zp false [18,39] [40] 1 0 (by decide)),Z2847,Z2847⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 3 2 (by decide)),(zp false [5,6,24] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R Z748 u16 16),(R (zp true [21,37] [16] 0 0 (by decide)) u86 86),(zp false [24,27,33] [] 0 0 (by decide)),(R Z748 u16 16)⟩,⟨Z1397,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1397,Z1397⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u93 93),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z193,(zb 25 4 (by decide)),(zp false [5,51,54] [] 0 0 (by decide)),Z193⟩,⟨Z996,(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),Z996,Z996⟩,⟨Z1630,(R (zp true [14,21,55] [] 0 0 (by decide)) u86 86),Z1630,Z1630⟩,⟨bk113.1.1.1.2.1,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z351,(zb 51 0 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z351⟩,⟨Z1114,(R (zp true [7,11,21] [] 0 0 (by decide)) u86 86),Z1114,Z1114⟩,⟨Z1886,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1886,Z1886⟩,⟨Z2670,(zp true [38,41,55] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(zp false [17,23,51] [] 0 0 (by decide)),bk43.1.1.2.1.2.1⟩,⟨Z1217,(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),Z1217,Z1217⟩,⟨Z2061,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u93 93),Z2061,Z2061⟩,⟨(R (R Z2890 u118 118) u128 128),(zp false [24,33] [40] 1 0 (by decide)),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨Z88,(zb 7 5 (by decide)),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z88⟩,⟨(R u78 Z814 78),(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),(R (zp false [27,53,54] [] 0 0 (by decide)) u118 118),(R u78 Z814 78)⟩,⟨Z1418,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1418,Z1418⟩,⟨bk43.2.2.1.1.1,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z251,(zb 31 3 (by decide)),(zp false [6,18,30] [] 0 0 (by decide)),Z251⟩,⟨Z1019,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z1019,Z1019⟩,⟨Z1755,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1755,Z1755⟩,⟨Z2522,(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),Z2522,Z2522⟩⟩,⟨⟨Z382,(m.conC 9 (by decide)),(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u118 118),Z382⟩,⟨Z1162,(zp true [7,14,26] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1956,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1956,Z1956⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,20] [40] 1 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z579,(zp true [14,22] [32] 0 1 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),Z579⟩,⟨(R (R Z1251 u86 86) u96 96),(zp true [7,38,55] [] 0 0 (by decide)),(R (R Z1251 u86 86) u96 96),(R (R Z1251 u86 86) u96 96)⟩,⟨Z2082,(R (zp true [21,37,59] [] 0 0 (by decide)) u86 86),Z2082,Z2082⟩,⟨bk43.2.2.2.1.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z150,(zb 14 5 (by decide)),(zp false [5,18,24] [] 0 0 (by decide)),Z150⟩,⟨Z905,(R (R (zp true [25,28] [16] 1 0 (by decide)) u90 90) u93 93),Z905,Z905⟩,⟨Z1437,(zp true [11,35,38] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨bk45.1.2.2.1.1,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z304,(zb 37 0 (by decide)),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z304⟩,⟨Z1036,(zp true [37,38] [32] 0 1 (by decide)),Z1036,Z1036⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z404,(zp true [7,14] [16] 1 0 (by decide)),(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),Z404⟩,⟨Z1182,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u86 86) u93 93),Z1182,Z1182⟩,⟨Z1996,(zp true [19,55,59] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2820,(zp false [9,51] [40] 1 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z607,(zp true [14,55] [16] 1 0 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),Z607⟩,⟨(R (R Z1302 u90 90) u93 93),(zp true [11,14,41] [] 0 0 (by decide)),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2098,(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),Z2098,Z2098⟩,⟨(R u122 Z3080 122),(zp false [3,17,20] [] 0 0 (by decide)),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 0 (by decide)),(zp false [3,27,39] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u78 Z702 78),(R (R (zp true [21,25] [16] 1 0 (by decide)) u86 86) u90 90),(zp false [23,24,51] [] 0 0 (by decide)),(R u78 Z702 78)⟩,⟨Z1382,(R (zp true [11,21,37] [] 0 0 (by decide)) u86 86),Z1382,Z1382⟩,⟨bk43.1.2.2.2.1.2,(zp true [22,35,47] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩⟩,⟨⟨Z181,(zb 22 3 (by decide)),(zp false [5,24,30] [] 0 0 (by decide)),Z181⟩,⟨Z979,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z979,Z979⟩,⟨Z1577,(zp true [14,19,47] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R (R Z2483 u110 110) u111 111),(zp true [26,35,55] [] 0 0 (by decide)),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩⟩,⟨⟨Z334,(zb 42 5 (by decide)),(zp false [9,23,33] [] 0 0 (by decide)),Z334⟩,⟨(R Z1091 u86 86),(zp true [41,59] [16] 1 0 (by decide)),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1870,(zp true [14,38,41] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2652,(zp true [35,41,55] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R Z485 u14 14),(zp true [7,59] [32] 0 1 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),(R Z485 u14 14)⟩,⟨Z1205,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z1205,Z1205⟩,⟨Z2049,(R (R (zp true [21,26,28] [] 0 0 (by decide)) u86 86) u93 93),Z2049,Z2049⟩,⟨Z2853,(zp false [20,33] [40] 1 0 (by decide)),Z2853,Z2853⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 5 1 (by decide)),(zp false [5,9,18] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z758,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),(zp false [24,27,54] [] 0 0 (by decide)),Z758⟩,⟨Z1404,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1404,Z1404⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 26 3 (by decide)),(zp false [6,9,39] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1001,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),Z1001,Z1001⟩,⟨(R (R Z1646 u16 16) u30 30),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z356,(zb 51 5 (by decide)),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),Z356⟩,⟨Z1148,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),Z1148,Z1148⟩,⟨Z1890,(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),Z1890,Z1890⟩,⟨Z2674,(zp true [38,55,59] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,37] [32] 0 1 (by decide)),(zp false [17,24,39] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1221,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z1221,Z1221⟩,⟨Z2065,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u86 86) u96 96),Z2065,Z2065⟩,⟨(R u122 bk113.2.2.2.1.2.2 122),(zp false [27,33] [40] 1 0 (by decide)),(R u122 bk113.2.2.2.1.2.2 122),(R u122 bk113.2.2.2.1.2.2 122)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 9 3 (by decide)),(zp false [5,17,18] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R Z828 u96 96),(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1422,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1422,Z1422⟩,⟨bk107.2.1.2.1.1,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨(R Z269 u14 14),(zb 33 0 (by decide)),(zp false [6,20,51] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1024,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z1024,Z1024⟩,⟨Z1772,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.2,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z387,(zb 59 2 (by decide)),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z387⟩,⟨Z1167,(zp true [7,14,38] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1965,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1965,Z1965⟩,⟨(R Z2755 u62 62),(zp false [5,33] [40] 1 0 (by decide)),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),(R (zp false [18,23,53] [] 0 0 (by decide)) u118 118),(R Z588 u16 16)⟩,⟨Z1255,(zp true [7,41,59] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2086,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),Z2086,Z2086⟩,⟨(R u127 bk107.2.2.2.2.1.2 127),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u127 bk107.2.2.2.2.1.2 127),(R u127 bk107.2.2.2.2.1.2 127)⟩⟩⟩,⟨⟨⟨Z160,(zb 17 3 (by decide)),(R (zp false [5,18,53] [] 0 0 (by decide)) u118 118),Z160⟩,⟨Z925,(R (zp true [25,37] [16] 1 0 (by decide)) u90 90),Z925,Z925⟩,⟨Z1459,(zp true [11,37,38] [] 0 0 (by decide)),Z1459,Z1459⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z309,(zb 38 0 (by decide)),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z309⟩,⟨Z1040,(zp true [37,55] [32] 0 1 (by decide)),Z1040,Z1040⟩,⟨Z1833,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1833,Z1833⟩,⟨bk113.2.1.2.2.1,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u118 118),bk1.2.2.2.2.1.2⟩,⟨Z1186,(R (zp true [7,21,41] [] 0 0 (by decide)) u86 86),Z1186,Z1186⟩,⟨Z2018,(R (zp true [21,22,35] [] 0 0 (by decide)) u86 86),Z2018,Z2018⟩,⟨(R u127 Z2827 127),(R (zp false [15,17] [46] 0 0 (by decide)) u16 16),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z613,(R (zp true [19,21] [16] 1 0 (by decide)) u86 86),(zp false [20,24,39] [] 0 0 (by decide)),Z613⟩,⟨Z1309,(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),Z1309,Z1309⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [22,26,47] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u122 Z3094 122),(R (zp false [3,17,53] [] 0 0 (by decide)) u118 118),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u127 (zu 62 1 [58,54,30] (by decide)) 127),(zp false [3,20,23] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z618,(R (zp true [19,28] [16] 1 0 (by decide)) u93 93),(zp false [20,27,51] [] 0 0 (by decide)),Z618⟩,⟨(R (R Z1330 u30 30) u58 58),(zp true [11,19,37] [] 0 0 (by decide)),(R (R Z1330 u30 30) u58 58),(R (R Z1330 u30 30) u58 58)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [22,28,47] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩⟩,⟨⟨Z165,(zb 18 2 (by decide)),(zp false [5,20,33] [] 0 0 (by decide)),Z165⟩,⟨Z936,(R (zp true [25,47] [16] 0 0 (by decide)) u90 90),Z936,Z936⟩,⟨(R Z1464 u96 96),(zp true [11,38,47] [] 0 0 (by decide)),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z317,(zb 38 5 (by decide)),(R (zp false [9,17,53] [] 0 0 (by decide)) u118 118),Z317⟩,⟨Z1046,(zp true [38,47] [16] 1 0 (by decide)),Z1046,Z1046⟩,⟨Z1849,(zp true [14,35,37] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.1.2.2.2,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z455,(zp true [7,35] [32] 0 1 (by decide)),(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u118 118),Z455⟩,⟨Z1191,(zp true [7,22,26] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z2026,(R (zp true [21,22,55] [] 0 0 (by decide)) u86 86),Z2026,Z2026⟩,⟨Z2836,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),Z2836,Z2836⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 0 4 (by decide)),(zp false [3,33,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u94 (R u78 Z711 78) 94),(R (R (zp true [21,28] [32] 0 1 (by decide)) u86 86) u93 93),(zp false [23,27,51] [] 0 0 (by decide)),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1389,(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),Z1389,Z1389⟩,⟨bk43.2.1.1.2.1.2,(zp true [22,38,59] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨Z186,(zb 23 4 (by decide)),(zp false [5,27,51] [] 0 0 (by decide)),Z186⟩,⟨Z988,(zp true [26,55] [16] 1 0 (by decide)),Z988,Z988⟩,⟨Z1586,(R (R (zp true [14,21,28] [] 0 0 (by decide)) u86 86) u93 93),Z1586,Z1586⟩,⟨bk49.1.1.1.2.1,(zp true [26,41,47] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z343,(zb 47 3 (by decide)),(zp false [9,24,39] [] 0 0 (by decide)),Z343⟩,⟨Z1099,(zp true [47,55] [32] 0 1 (by decide)),Z1099,Z1099⟩,⟨Z1878,(zp true [14,41,59] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨Z2662,(zp true [37,38,41] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z500,(zp true [11,22] [16] 1 0 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),Z500⟩,⟨Z1210,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z1210,Z1210⟩,⟨Z2054,(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),Z2054,Z2054⟩,⟨Z2863,(zp false [23,27] [40] 1 0 (by decide)),Z2863,Z2863⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 6 4 (by decide)),(R (zp false [5,9,53] [] 0 0 (by decide)) u118 118),bk65.1.2.1.2.1.1⟩,⟨(R Z775 u111 111),(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),(zp false [24,51,54] [] 0 0 (by decide)),(R Z775 u111 111)⟩,⟨Z1411,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1411,Z1411⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u90 90) u93 93),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 28 1 (by decide)),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.2⟩,⟨Z1006,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),Z1006,Z1006⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [14,22,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.1,(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z366,(zb 53 5 (by decide)),(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u118 118),Z366⟩,⟨Z1155,(zp true [7,11,41] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk109.1.1.2.2.2.2,(zp true [19,22,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2679,(zp false [3,9] [40] 1 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,47] [32] 0 1 (by decide)),(R (zp false [17,33,53] [] 0 0 (by decide)) u118 118),bk107.1.1.2.1.2.1⟩,⟨Z1233,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),Z1233,Z1233⟩,⟨Z2072,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z2072,Z2072⟩,⟨(R u126 (R u122 Z2983 122) 126),(R (zp false [33,53] [40] 1 0 (by decide)) u118 118),(R u126 (R u122 Z2983 122) 126),(R u126 (R u122 Z2983 122) 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 11 4 (by decide)),(zp false [5,17,30] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [22,41] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1427,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1427,Z1427⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨(R u78 Z284 78),(zb 33 5 (by decide)),(zp false [6,30,51] [] 0 0 (by decide)),(R u78 Z284 78)⟩,⟨Z1029,(zp true [35,37] [32] 0 1 (by decide)),Z1029,Z1029⟩,⟨Z1781,(zp true [14,26,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.1.2.2.1,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z396,(m.conC 0 (by decide)),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z396⟩,⟨Z1175,(zp true [7,19,22] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1976,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1976,Z1976⟩,⟨(R Z2808 u63 63),(zp false [6,27] [40] 1 0 (by decide)),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z593,(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [18,27,53] [] 0 0 (by decide)) u118 118),Z593⟩,⟨Z1270,(zp true [11,14,22] [] 0 0 (by decide)),Z1270,Z1270⟩,⟨Z2091,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),Z2091,Z2091⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128),(zp false [3,23,27] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u109 (R u78 Z648 78) 109),(zp true [19,37] [32] 0 1 (by decide)),(R (zp false [20,33,53] [] 0 0 (by decide)) u118 118),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1364,(zp true [11,19,55] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨Z2177,(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),Z2177,Z2177⟩⟩,⟨⟨Z173,(zb 20 1 (by decide)),(zp false [5,23,24] [] 0 0 (by decide)),Z173⟩,⟨Z958,(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),Z958,Z958⟩,⟨(R Z1488 u30 30),(zp true [11,41,55] [] 0 0 (by decide)),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z323,(zb 41 3 (by decide)),(zp false [9,20,24] [] 0 0 (by decide)),Z323⟩,⟨Z1057,(zp true [38,59] [16] 1 0 (by decide)),Z1057,Z1057⟩,⟨Z1858,(zp true [14,35,55] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2645,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z2645,Z2645⟩⟩,⟨⟨Z469,(zp true [7,41] [16] 1 0 (by decide)),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z469⟩,⟨Z1197,(zp true [7,22,55] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2038,(R (R (R (zp true [21,25,31] [] 0 0 (by decide)) u86 86) u90 90) u96 96),Z2038,Z2038⟩,⟨Z2843,(R (zp false [17,53] [40] 1 0 (by decide)) u118 118),Z2843,Z2843⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 11 (by decide)),(zp false [5,6,9] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z741,(R (R (zp true [21,31] [32] 0 1 (by decide)) u86 86) u96 96),(zp false [23,39,51] [] 0 0 (by decide)),Z741⟩,⟨Z1393,(zp true [11,22,47] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨bk107.2.1.1.1.1,(zp true [22,47,55] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z190,(zb 25 0 (by decide)),(R (zp false [5,33,53] [] 0 0 (by decide)) u118 118),Z190⟩,⟨Z992,(R (R (zp true [28,31] [16] 1 0 (by decide)) u93 93) u96 96),Z992,Z992⟩,⟨(R u127 Z1617 127),(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk49.1.1.2.2.2.2,(zp true [26,47,59] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z348,(zb 48 0 (by decide)),(R (zp false [9,51,53] [] 0 0 (by decide)) u118 118),Z348⟩,⟨Z1107,(zp true [55,59] [32] 0 1 (by decide)),Z1107,Z1107⟩,⟨Z1883,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1883,Z1883⟩,⟨Z2667,(zp true [37,47,55] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,26] [32] 0 1 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1214,(zp true [7,26,59] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z2058,(R (R (zp true [21,28,41] [] 0 0 (by decide)) u86 86) u93 93),Z2058,Z2058⟩,⟨Z2885,(R (zp false [23,53] [40] 1 0 (by decide)) u118 118),Z2885,Z2885⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 7 2 (by decide)),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk65.1.2.2.2.1.1⟩,⟨(R u78 Z807 78),(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),(R (zp false [27,39,53] [] 0 0 (by decide)) u118 118),(R u78 Z807 78)⟩,⟨Z1415,(zp true [11,26,47] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z244,(zb 31 0 (by decide)),(zp false [6,17,20] [] 0 0 (by decide)),Z244⟩,⟨Z1016,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),Z1016,Z1016⟩,⟨Z1746,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1746,Z1746⟩,⟨bk113.1.2.1.1.2.1,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R Z378 u16 16),(m.conC 3 (by decide)),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R Z378 u16 16)⟩,⟨Z1159,(R (zp true [7,14,21] [] 0 0 (by decide)) u86 86),Z1159,Z1159⟩,⟨Z1943,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1943,Z1943⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z559,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86),(zp false [18,20,24] [] 0 0 (by decide)),Z559⟩,⟨(R (R Z1248 u86 86) u96 96),(zp true [7,37,41] [] 0 0 (by decide)),(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨Z2079,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),Z2079,Z2079⟩,⟨(R u122 (R Z2996 u90 90) 122),(zp false [3,5,20] [] 0 0 (by decide)),(R u122 (R Z2996 u90 90) 122),(R u122 (R Z2996 u90 90) 122)⟩⟩⟩,⟨⟨⟨Z139,(zb 14 2 (by decide)),(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),Z139⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [22,59] [16] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1431,(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),Z1431,Z1431⟩,⟨bk45.2.1.1.1.1,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z300,(zb 35 2 (by decide)),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z300⟩,⟨Z1033,(zp true [35,55] [32] 0 1 (by decide)),Z1033,Z1033⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨Z2575,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z2575,Z2575⟩⟩,⟨⟨Z401,(R (zp true [25] [16,32] 1 0 (by decide)) u90 90),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z401⟩,⟨Z1179,(R (zp true [7,21,22] [] 0 0 (by decide)) u86 86),Z1179,Z1179⟩,⟨(R (R Z1993 u110 110) u118 118),(zp true [19,41,47] [] 0 0 (by decide)),(R (R Z1993 u110 110) u118 118),(R (R Z1993 u110 110) u118 118)⟩,⟨Z2816,(zp false [9,23] [40] 1 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z599,(zp true [14,41] [32] 0 1 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),Z599⟩,⟨Z1280,(zp true [11,14,35] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨Z2095,(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),Z2095,Z2095⟩,⟨(R u64 Z3057 64),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),(zp false [3,23,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨bk109.1.1.1.1.2,(zp true [19,59] [16] 1 0 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),bk109.1.1.1.1.2⟩,⟨Z1374,(R (R (zp true [11,21,28] [] 0 0 (by decide)) u86 86) u93 93),Z1374,Z1374⟩,⟨(R u122 Z2201 122),(R (zp true [22,31,55] [] 0 0 (by decide)) u96 96),(R u122 Z2201 122),(R u122 Z2201 122)⟩⟩,⟨⟨Z177,(zb 21 1 (by decide)),(zp false [5,23,51] [] 0 0 (by decide)),Z177⟩,⟨Z967,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),Z967,Z967⟩,⟨Z1573,(zp true [11,55,59] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R Z2457 u16 16),(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z331,(zb 42 2 (by decide)),(zp false [9,23,24] [] 0 0 (by decide)),Z331⟩,⟨Z1068,(zp true [41,55] [16] 1 0 (by decide)),Z1068,Z1068⟩,⟨Z1866,(zp true [14,37,47] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2649,(zp true [35,38,41] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨(R Z480 u14 14),(zp true [7,47] [32] 0 1 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),(R Z480 u14 14)⟩,⟨Z1202,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1202,Z1202⟩,⟨(R Z2046 u111 111),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u86 86) u90 90),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u64 Z2849 64),(zp false [20,23] [40] 1 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 3 4 (by decide)),(zp false [5,6,39] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R Z749 u16 16),(R (zp true [21,37] [16] 1 0 (by decide)) u86 86),(zp false [24,27,39] [] 0 0 (by decide)),(R Z749 u16 16)⟩,⟨Z1398,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1398,Z1398⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z194,(zb 26 0 (by decide)),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z194⟩,⟨Z997,(R (zp true [28,38] [16] 1 0 (by decide)) u93 93),Z997,Z997⟩,⟨(R u64 Z1632 64),(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z352,(zb 51 1 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z352⟩,⟨(R Z1116 u30 30),(zp true [7,11,22] [] 0 0 (by decide)),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1887,(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),Z1887,Z1887⟩,⟨Z2671,(zp true [38,41,59] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),bk43.1.1.1.2.1.2⟩,⟨Z1218,(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),Z1218,Z1218⟩,⟨Z2062,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u86 86) u96 96),Z2062,Z2062⟩,⟨(R Z2891 u128 128),(zp false [24,39] [40] 1 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 8 0 (by decide)),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.2.2⟩,⟨(R u78 Z816 78),(zp true [22,26] [16] 1 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1419,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z1419,Z1419⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u90 90) u96 96),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z260,(zb 31 4 (by decide)),(zp false [6,20,23] [] 0 0 (by decide)),Z260⟩,⟨Z1020,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Z1020,Z1020⟩,⟨Z1768,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1768,Z1768⟩,⟨bk49.1.2.1.2.2.2,(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z383,(m.conC 2 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z383⟩,⟨Z1164,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z1164,Z1164⟩,⟨Z1959,(zp true [19,26,47] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,23] [40] 1 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z585,(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(zp false [18,23,27] [] 0 0 (by decide)),Z585⟩,⟨(R Z1252 u96 96),(zp true [7,38,59] [] 0 0 (by decide)),(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨Z2083,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z2083,Z2083⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u118 118),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z152,(zb 17 0 (by decide)),(zp false [5,18,27] [] 0 0 (by decide)),Z152⟩,⟨Z906,(R (R (zp true [25,28] [32] 0 1 (by decide)) u90 90) u93 93),Z906,Z906⟩,⟨Z1447,(zp true [11,35,41] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨Z305,(zb 37 1 (by decide)),(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),Z305⟩,⟨Z1037,(zp true [37,41] [16] 1 0 (by decide)),Z1037,Z1037⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.2.2.2,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z405,(zp true [7,14] [32] 0 1 (by decide)),(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),Z405⟩,⟨Z1183,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1183,Z1183⟩,⟨Z2003,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u86 86) u90 90),Z2003,Z2003⟩,⟨(R u127 Z2821 127),(R (zp false [9,53] [40] 1 0 (by decide)) u118 118),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z608,(zp true [14,55] [32] 0 1 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),Z608⟩,⟨(R Z1304 u90 90),(zp true [11,14,47] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2099,(R (zp true [22,25,59] [] 0 0 (by decide)) u90 90),Z2099,Z2099⟩,⟨(R u122 Z3082 122),(zp false [3,17,23] [] 0 0 (by decide)),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 0 1 (by decide)),(zp false [3,27,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R u94 (R u78 Z703 78) 94),(R (R (zp true [21,25] [32] 0 1 (by decide)) u86 86) u90 90),(R (zp false [23,24,53] [] 0 0 (by decide)) u118 118),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1383,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z1383,Z1383⟩,⟨bk43.2.1.1.1.1,(zp true [22,37,41] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨Z182,(zb 22 4 (by decide)),(R (zp false [5,24,53] [] 0 0 (by decide)) u118 118),Z182⟩,⟨Z983,(zp true [26,38] [16] 1 0 (by decide)),Z983,Z983⟩,⟨Z1578,(zp true [14,19,59] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),(zp true [26,37,41] [] 0 0 (by decide)),(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z335,(m.conC 4 (by decide)),(zp false [9,23,39] [] 0 0 (by decide)),Z335⟩,⟨(R (R Z1093 u86 86) u93 93),(zp true [41,59] [32] 0 1 (by decide)),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1873,(zp true [14,38,47] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2653,(zp true [35,41,59] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨(R u78 Z486 78),(zp true [11,14] [16] 1 0 (by decide)),(R (zp false [17,18,53] [] 0 0 (by decide)) u118 118),(R u78 Z486 78)⟩,⟨Z1206,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z1206,Z1206⟩,⟨Z2050,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u86 86) u96 96),Z2050,Z2050⟩,⟨(R u64 Z2854 64),(zp false [20,51] [40] 1 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 5 2 (by decide)),(zp false [5,9,20] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z764,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),(zp false [24,30,33] [] 0 0 (by decide)),Z764⟩,⟨Z1407,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),Z1407,Z1407⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u93 93) u96 96),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 26 4 (by decide)),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.1.2⟩,⟨Z1002,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),Z1002,Z1002⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z357,(zb 53 0 (by decide)),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z357⟩,⟨Z1149,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z1149,Z1149⟩,⟨bk45.1.1.2.2.1,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2675,(zp true [41,47,55] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,38] [16] 1 0 (by decide)),(R (zp false [17,24,53] [] 0 0 (by decide)) u118 118),bk107.1.1.1.1.1⟩,⟨Z1222,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z1222,Z1222⟩,⟨Z2066,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u86 86) u96 96),Z2066,Z2066⟩,⟨(R u122 bk113.2.2.2.1.2.1 122),(zp false [27,39] [40] 0 0 (by decide)),(R u122 bk113.2.2.2.1.2.1 122),(R u122 bk113.2.2.2.1.2.1 122)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 11 0 (by decide)),(zp false [5,17,20] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z830,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),Z830,Z830⟩,⟨Z1423,(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),Z1423,Z1423⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 33 1 (by decide)),(zp false [6,23,27] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1025,(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),Z1025,Z1025⟩,⟨Z1775,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1775,Z1775⟩,⟨bk49.1.2.2.1.2.1,(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z391,(m.conC 8 (by decide)),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z391⟩,⟨Z1169,(zp true [7,14,41] [] 0 0 (by decide)),Z1169,Z1169⟩,⟨Z1967,(R (zp true [19,28,55] [] 0 0 (by decide)) u93 93),Z1967,Z1967⟩,⟨(R Z2756 u62 62),(zp false [5,39] [40] 1 0 (by decide)),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z589,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(zp false [18,24,27] [] 0 0 (by decide)),Z589⟩,⟨Z1257,(zp true [7,47,55] [] 0 0 (by decide)),Z1257,Z1257⟩,⟨Z2087,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z2087,Z2087⟩,⟨bk107.2.2.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨Z161,(zb 17 4 (by decide)),(zp false [5,20,23] [] 0 0 (by decide)),Z161⟩,⟨(R (R Z930 u86 86) u90 90),(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R (R Z1460 u90 90) u96 96),(zp true [11,37,41] [] 0 0 (by decide)),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z310,(zb 38 1 (by decide)),(zp false [9,17,20] [] 0 0 (by decide)),Z310⟩,⟨Z1041,(zp true [37,59] [16] 1 0 (by decide)),Z1041,Z1041⟩,⟨Z1837,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1837,Z1837⟩,⟨bk113.2.1.2.1.2.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z429,(zp true [7,26] [16] 1 0 (by decide)),(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z429⟩,⟨Z1187,(R (zp true [7,21,47] [] 0 0 (by decide)) u86 86),Z1187,Z1187⟩,⟨Z2020,(R (zp true [21,22,37] [] 0 0 (by decide)) u86 86),Z2020,Z2020⟩,⟨(R u127 Z2828 127),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z614,(R (zp true [19,21] [32] 0 1 (by decide)) u86 86),(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),Z614⟩,⟨Z1310,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z1310,Z1310⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [22,26,55] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z3098,(zp false [3,18,23] [] 0 0 (by decide)),Z3098,Z3098⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
